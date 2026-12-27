import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s13055 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 6494019608349008805910) (lf 286739) (lf 286739)) (lf 499757) (lf 3260711) (lf 8412535047308448284716)) (node (node (lf 3288473613) (lf 7010555475006696325162) (lf 3288473613) (lf 3288473613)) (lf 13624688778) (lf 3359091) (lf 125351037141050)) (node (lf 2885984291) (lf 59930162520133) (lf 105559156588555) (lf 6493884492663606050824)) (node (lf 3154468903) (lf 1728691) (lf 5637767192) (lf 7305766411889671651336))) (node (node (node (lf 872488965) (lf 7305658335394219212826) (lf 872488965) (lf 872488965)) (lf 1441187618913386528) (lf 3522871) (lf 1035922479140929580)) (node (node (lf 47832447000599) (lf 882809986475393086) (lf 47832447000599) (lf 47832447000599)) (lf 12544308436063486623764) (lf 3416479) (lf 963875879145603136)) (node (lf 15369347237) (lf 127008828350631) (lf 5637767179) (lf 6272568599774962565128)) (node (lf 11215908654132681310224) (lf 16712130743) (lf 94563637493800) (lf 7010429357724455305228))) (node (node (node (lf 581639) (lf 747687705076613156) (lf 581639) (lf 581639)) (lf 46734412161093) (lf 3260743) (lf 864791189650931766)) (node (lf 48930482233365) (lf 48934106603593) (lf 5100470283) (lf 126450682986568)) (node (lf 22542605918217) (lf 66527500738601) (lf 136347495235608) (lf 747672307484590088)) (node (lf 12416491669) (lf 208914994790460) (lf 105557948629032) (lf 828753600296828940))) (node (node (node (lf 1155211) (lf 792724799788285990) (lf 1155211) (lf 1155211)) (lf 126457193447558) (lf 3359067) (lf 105557948629050)) (node (lf 1279055281669701644) (lf 6376087631) (lf 94567328858156) (lf 1117018059967332428)) (node (lf 26941055131685) (lf 1958119) (lf 125351036928024) (lf 7305658325498614562824)) (node (lf 9076626847213796245654) (lf 3293455) (lf 125351037075496) (lf 855785094202769428)))) (node (node (node (node (lf 1335429) (lf 855766398881218582) (lf 1335429) (lf 1335429)) (lf 4362592311) (lf 3244331) (lf 1026915279751823404)) (node (node (lf 1204243) (lf 93465468403754) (lf 1204243) (lf 1204243)) (lf 1495254455082844172) (lf 3252619) (lf 1117019159478976570)) (node (lf 11476967587) (lf 107598678076773038304280612) (lf 1035933476740448320) (lf 5534689829625983565832)) (node (lf 11879702695) (lf 958549) (lf 117653516222488) (lf 7305793433487435923464))) (node (node (node (lf 10000343173) (lf 882790196339834906) (lf 10000343173) (lf 10000343173)) (lf 12953518256) (lf 3506491) (lf 1026915279752085548)) (node (node (lf 118209782210711) (lf 104460584730686) (lf 118209782210711) (lf 118209782210711)) (lf 52232775721031) (lf 3539325) (lf 1116998268757901376)) (node (lf 30239321546787) (lf 1108016365720846502) (lf 125351037190155) (lf 7453160220494521352200)) (node (lf 12953460909) (lf 1117028512710705334) (lf 1116987273641295912) (lf 6493929530858903093260))) (node (node (node (lf 1630343) (lf 7010555471708161441828) (lf 1630343) (lf 1630343)) (lf 15302435010) (lf 3293515) (lf 9150449851752004452406)) (node (lf 10330573015638421438472) (lf 48934106505241) (lf 136347495104519) (lf 1117010363385823304)) (node (lf 57727112241161) (lf 16040681643) (lf 94563637493784) (lf 6125057697579801018376)) (node (lf 11946721428) (lf 3318163) (lf 1026926274868150312) (lf 7010555458514021908492))) (node (node (node (lf 1155085) (lf 891813892429758502) (lf 1155085) (lf 1155085)) (lf 57729259987013) (lf 3539291) (lf 105559156588602)) (node (lf 4228112411) (lf 6913040483) (lf 100064886997046) (lf 125351037190228)) (node (lf 90673421238059478307651596) (lf 974965) (lf 105558217064472) (lf 6494019600652427411464)) (node (lf 136902151184567) (lf 3227927) (lf 126450682986536) (lf 891794095985967124)))) (node (node (node (node (lf 1597575) (lf 855768595756744730) (lf 1597575) (lf 1597575)) (lf 105565935550638) (lf 3457325) (lf 9150449846254446313516)) (node (node (lf 10403094675) (lf 882809992917844030) (lf 10403094675) (lf 10403094675)) (lf 6375989319) (lf 3449251) (lf 105559156654144)) (node (lf 12013854883) (lf 125909249589412) (lf 9060384840) (lf 7305577260705321746440)) (node (lf 12819226795) (lf 8121147447) (lf 125351037190168) (lf 882780300735184904))) (node (node (node (lf 11074117765) (lf 792724797103849504) (lf 11074117765) (lf 11074117765)) (lf 13624713411) (lf 3408193) (lf 100060658876470)) (node (node (lf 963870386419851398) (lf 107759119564868) (lf 963870386419851398) (lf 963870386419851398)) (lf 103367511432038939215151126) (lf 3441023) (lf 9150620994035402981440)) (node (lf 127005875298467) (lf 9076870067985174806694) (lf 1117019160754192486) (lf 6051225685288554807304)) (node (lf 3959840803) (lf 1693419988264583256) (lf 100060658843688) (lf 7305604284502109274124))) (node (node (node (lf 79791760605869319544422404) (lf 101166076461092) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 125357547602052) (lf 3375445) (lf 1026920777310076982)) (node (lf 86871821664394) (lf 66526426865689) (lf 9328607272) (lf 1117018059967332424)) (node (lf 57727649128457) (lf 15973564586) (lf 864791188308672536) (lf 7453223270889304653832)) (node (lf 11437512784544503578662) (lf 3383707) (lf 5637734440) (lf 76972793987084))) (node (node (node (lf 9463480452) (lf 101166210678822) (lf 9463480452) (lf 9463480452)) (lf 57729259986953) (lf 3514795) (lf 5100863546)) (node (lf 6375858207) (lf 1892579) (lf 105562444922938) (lf 9150621013826612281444)) (node (lf 97318390243469) (lf 811059) (lf 1116998268757737496) (lf 792708307113869320)) (node (lf 11584834534455804051498) (lf 3522841) (lf 136347495645224) (lf 7010456384819777716246)))) (node (node (node (node (lf 1335443) (lf 7010501423015074758682) (lf 1335443) (lf 1335443)) (lf 105015575691422) (lf 3309873) (lf 1026915279751938092)) (node (node (lf 1220629) (lf 107764488273988) (lf 1220629) (lf 1220629)) (lf 14430134467) (lf 3187075) (lf 105558754033728)) (node (lf 55528357437477) (lf 61029942616103) (lf 9328869448) (lf 5682272789415183171592)) (node (lf 35737416622121) (lf 7986798647) (lf 1117019159478976536) (lf 909801897828368392))) (node (node (node (lf 13221798021) (lf 6494001601647080685604) (lf 13221798021) (lf 13221798021)) (lf 14161600707) (lf 3547567) (lf 1035927976698921014)) (node (lf 18143619768329) (lf 135254360342678) (lf 4832034823) (lf 136347495530568)) (node (lf 1035927981061849222) (lf 66527500755017) (lf 4832165912) (lf 7010456377123196321800)) (node (lf 12282388643) (lf 16712122552) (lf 105557411708968) (lf 76971719786508))) (node (node (node (lf 106507) (lf 7010528451209908797478) (lf 106507) (lf 106507)) (lf 98530627489893313900199942) (lf 3539285) (lf 1026920777310109750)) (node (lf 2214764557) (lf 52232909840411) (lf 126453166161960) (lf 136347495596108)) (node (lf 10994466657705893576714) (lf 7315693613) (lf 4832313368) (lf 6272640657369000624136)) (node (lf 105015777091735) (lf 3326217) (lf 126450682888232) (lf 693635712381304852))) (node (node (node (lf 1302663) (lf 855775194974240806) (lf 1302663) (lf 1302663)) (lf 57730333745161) (lf 3285391) (lf 136347495497786)) (node (lf 104464276209814) (lf 1859747) (lf 136348770959418) (lf 5682227753418909384712)) (node (lf 95119165653132) (lf 2023635) (lf 6040387608) (lf 891813890416492552)) (node (lf 4094124077) (lf 3391773) (lf 819749694074175532) (lf 6272631657866327261206))))) (node (node (node (node (node (lf 1106053) (lf 792716003695263766) (lf 1106053) (lf 1106053)) (lf 1564735) (lf 3309863) (lf 864785690750566444)) (node (node (lf 2214731785) (lf 792726998811541546) (lf 2214731785) (lf 2214731785)) (lf 42336231399437) (lf 3391859) (lf 136347495596090)) (node (lf 2886000675) (lf 59930430971973) (lf 105562445135936) (lf 7010393326728413020168)) (node (lf 4228243499) (lf 135255098540210) (lf 6040420376) (lf 7453340364479616499720))) (node (node (node (lf 2483101701) (lf 7453232287984164061210) (lf 2483101701) (lf 2483101701)) (lf 106115691389105) (lf 3359035) (lf 1116987273641558060)) (node (node (lf 84023517438318590189256710) (lf 891817185730150462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12544308434414017740820) (lf 3441021) (lf 105559156752448)) (node (lf 15369281669) (lf 131407143297191) (lf 6040420363) (lf 6493929528659879837704)) (node (lf 106114751783085) (lf 16577781975) (lf 963864884028997672) (lf 666609716570521612))) (node (node (node (lf 1122439) (lf 7010528450110397169700) (lf 1122439) (lf 1122439)) (lf 55530505183301) (lf 3342663) (lf 7896071254737473241142)) (node (lf 48929945329673) (lf 66526426882133) (lf 5637341195) (lf 136347495596104)) (node (lf 57727112241189) (lf 57731139051561) (lf 94561892663320) (lf 792708304429383688)) (node (lf 12349489316) (lf 210014640652382) (lf 105558217064488) (lf 7010528436916257636364))) (node (node (node (lf 1269899) (lf 792724800862027814) (lf 1269899) (lf 1269899)) (lf 126458200121478) (lf 3391835) (lf 105558217064506)) (node (lf 2214846487) (lf 6376087583) (lf 1116987274916986924) (lf 1117019159478976588)) (node (lf 26941055131661) (lf 1958063) (lf 126450682773528) (lf 747672310840082440)) (node (lf 9076653868811560468630) (lf 3326223) (lf 136347495530536) (lf 7305793440084505690132)))) (node (node (node (node (lf 1597573) (lf 882787996242837526) (lf 1597573) (lf 1597573)) (lf 4228341815) (lf 3309867) (lf 1116987273641410604)) (node (node (lf 1543675923) (lf 855785096081817648) (lf 1543675923) (lf 1543675923)) (lf 5302214727) (lf 3375481) (lf 105558217130048)) (node (lf 12013838499) (lf 107598678076773038304034852) (lf 5100863495) (lf 5682263782215928414216)) (node (lf 12819243183) (lf 991351) (lf 6040485912) (lf 7453367386077380771848))) (node (node (node (lf 11074084997) (lf 84669375381530) (lf 11074084997) (lf 11074084997)) (lf 4765294659) (lf 3522875) (lf 9150611975841031946284)) (node (node (lf 819742003734659206) (lf 891820484265033796) (lf 819742003734659206) (lf 819742003734659206)) (lf 52232775720983) (lf 3359103) (lf 1026926274868363328)) (node (lf 56628540153895) (lf 1071983720075411622) (lf 136348770959450) (lf 675614716802023432)) (node (lf 105564995961004) (lf 2039929) (lf 100059450884136) (lf 6051225687487578062860))) (node (node (node (lf 40134926082057) (lf 792723700276658212) (lf 40134926082057) (lf 40134926082057)) (lf 13222035588) (lf 3342667) (lf 100060658991158)) (node (lf 6107389979) (lf 66526426882073) (lf 136348770959384) (lf 125351037190216)) (node (lf 26940786647049) (lf 15235375275) (lf 1026915279751708696) (lf 6272631650169745866760)) (node (lf 12349374612) (lf 3350935) (lf 1035933474257109032) (lf 792710506137124876))) (node (node (node (lf 3020038157) (lf 909828290939273254) (lf 3020038157) (lf 3020038157)) (lf 40136939708425) (lf 3244383) (lf 1026926274868150330)) (node (lf 6375596059) (lf 15504023779) (lf 1026920779927552054) (lf 1117018059967332436)) (node (lf 90673421238057828838834188) (lf 974947) (lf 105558753935384) (lf 7453250292487068925960)) (node (lf 16711688377) (lf 3277079) (lf 136347495596072) (lf 81370840498196)))) (node (node (node (node (lf 1204363) (lf 891797393312579610) (lf 1204363) (lf 1204363)) (lf 105565935550622) (lf 3522861) (lf 94563100852268)) (node (node (lf 12013707411) (lf 104465953390654) (lf 12013707411) (lf 12013707411)) (lf 7449862223) (lf 3473785) (lf 1026926274868215872)) (node (lf 15235080355) (lf 15369535652) (lf 5637734411) (lf 7453151213295266594824)) (node (lf 12819226791) (lf 974951) (lf 126450683035672) (lf 891787498916200456))) (node (node (node (lf 13221601413) (lf 101166210138144) (lf 13221601413) (lf 13221601413)) (lf 14161584323) (lf 3440961) (lf 100061195747382)) (node (node (lf 18143619768341) (lf 108857960104006) (lf 18143619768341) (lf 18143619768341)) (lf 118211661586583) (lf 3539327) (lf 5637767240)) (node (lf 127005875364007) (lf 66527500755045) (lf 94560953106456) (lf 6125012661583527231496)) (node (lf 1499315) (lf 1693419988130267224) (lf 100061598367784) (lf 693631314334793740))) (node (node (node (lf 9195012228) (lf 855774095059959844) (lf 9195012228) (lf 9195012228)) (lf 15302434948) (lf 3391829) (lf 1035927976699035702)) (node (lf 2214813717) (lf 66526426767385) (lf 105562444922920) (lf 1117019159478976584)) (node (lf 10920940892388331929636) (lf 15168258218) (lf 100060390408216) (lf 738665111585325064)) (node (lf 11437512784544503578646) (lf 3178761) (lf 117653516124200) (lf 675621310113693716))) (node (node (node (lf 81605370723245044590002182) (lf 7305766428382346068006) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 57730333745221) (lf 3391845) (lf 5637734458)) (node (lf 10671579287) (lf 15504007363) (lf 9328869434) (lf 76973665943564)) (node (lf 792728653582860428) (lf 679987) (lf 5100863512) (lf 792708308187611144)) (node (lf 11584834534455804051482) (lf 3195163) (lf 1035953265466703912) (lf 693636812295585814)))) (node (node (node (node (lf 1597587) (lf 6272640667264605274138) (lf 1597587) (lf 1597587)) (lf 1581121) (lf 3359031) (lf 1116987273641525292)) (node (node (lf 5704458261) (lf 108863999901766) (lf 5704458261) (lf 5704458261)) (lf 14430134419) (lf 3219847) (lf 105559156686912)) (node (lf 11611185315) (lf 57731273252903) (lf 126453166161992) (lf 675614713043927048)) (node (lf 35737416605737) (lf 7986667575) (lf 864785690750451752) (lf 74773099642888))) (node (node (node (lf 73735) (lf 828753601907441700) (lf 73735) (lf 73735)) (lf 15235342531) (lf 3162439) (lf 1116992771199549494)) (node (lf 48930482233367) (lf 1108003719927611542) (lf 9060286488) (lf 117653516222536)) (node (lf 1035927981531652230) (lf 66527500754985) (lf 5100601368) (lf 7453178234893030866952)) (node (lf 12282388627) (lf 2039992) (lf 4832313384) (lf 7010501415318493364236))) (node (node (node (lf 221195) (lf 7453250308979743342630) (lf 221195) (lf 221195)) (lf 98531217785703672605851654) (lf 3359063) (lf 1116992771199696950)) (node (lf 1279055281669750804) (lf 1558295504352788506) (lf 136348770959400) (lf 1117010363385823308)) (node (lf 11611234467) (lf 7315497005) (lf 5100748824) (lf 6494001586253917896712)) (node (lf 101717107859607) (lf 3162383) (lf 136347495497768) (lf 855765297221861396))) (node (node (node (lf 1433759) (lf 855775195645329446) (lf 1433759) (lf 1433759)) (lf 1663051) (lf 3309935) (lf 5637767226)) (node (lf 4362346527) (lf 1876069) (lf 105562176553024) (lf 630578716770140168)) (node (lf 96768634421388) (lf 2023603) (lf 125351037042712) (lf 101164197281800)) (node (lf 499771) (lf 3490077) (lf 7084369473998944649260) (lf 6493992586751244533782))))) (node (node (node (node (node (lf 1138821) (lf 855785094336987158) (lf 1138821) (lf 1138821)) (lf 35738356244535) (lf 3457321) (lf 94562832302124)) (node (node (lf 3288473609) (lf 792726999885283370) (lf 3288473609) (lf 3288473609)) (lf 59928551661581) (lf 3424627) (lf 125351037190202)) (node (lf 3422904355) (lf 57731139018789) (lf 1026926274868150283) (lf 7453115184498247565320)) (node (lf 7449468971) (lf 991349) (lf 125351037075480) (lf 855758701897170952))) (node (node (node (lf 4630585349) (lf 747682206847385626) (lf 4630585349) (lf 4630585349)) (lf 12953567416) (lf 3391803) (lf 1026915279752036396)) (node (node (lf 84023517546408279781031942) (lf 891817186803892286) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12544308436063486509076) (lf 3473789) (lf 1026926274868314176)) (node (lf 1026915284114751620) (lf 135805189808295) (lf 6040485899) (lf 7010438362724686807048)) (node (lf 11879702701) (lf 16577781943) (lf 94564040146984) (lf 6051207673089068548108))) (node (node (node (lf 1237127) (lf 765702102512386084) (lf 1237127) (lf 1237127)) (lf 55531042054213) (lf 3195211) (lf 8412580088802280210486)) (node (lf 48930482233353) (lf 48934106603545) (lf 117656804573208) (lf 1026938369496236104)) (node (lf 26940786663433) (lf 66527500509225) (lf 94562832187416) (lf 855758700152094728)) (node (lf 12349489300) (lf 210014640652350) (lf 105558753935400) (lf 765688908372852748))) (node (node (node (lf 1400971) (lf 855785095410728998) (lf 1400971) (lf 1400971)) (lf 1035945575395639430) (lf 3473755) (lf 105558753935418)) (node (lf 6375612447) (lf 12913148743045081579550) (lf 100064886734902) (lf 117653784674388)) (node (lf 24741897609229) (lf 1958065) (lf 136347495383064) (lf 747672311242735624)) (node (lf 12953526455) (lf 3162391) (lf 6040485928) (lf 882786896731209748)))) (node (node (node (node (lf 1138823) (lf 82470352125974) (lf 1138823) (lf 1138823)) (lf 106115691372703) (lf 3326251) (lf 864785691287486508)) (node (node (lf 1812127763) (lf 101166881767472) (lf 1812127763) (lf 1812127763)) (lf 6375989323) (lf 3408249) (lf 105558754000960)) (node (lf 15235063971) (lf 15369781444) (lf 5100863499) (lf 666607513789169672)) (node (lf 16040468655) (lf 8121147495) (lf 136347495596056) (lf 882780299661443080))) (node (node (node (lf 13221568645) (lf 747687700647411744) (lf 13221568645) (lf 13221568645)) (lf 5033746499) (lf 3350935) (lf 9150620983040286703660)) (node (node (lf 963857191810515078) (lf 891820485338775620) (lf 963857191810515078) (lf 963857191810515078)) (lf 48934106488855) (lf 3383707) (lf 8486529200181396406336)) (node (lf 88858040197222780681601030) (lf 1108012517094375590) (lf 1035953267949748324) (lf 675614717204676616)) (node (lf 1466419) (lf 13872496543863466164312) (lf 864791188308672552) (lf 6125012663782550487052))) (node (node (node (lf 79790579942186610048679940) (lf 792723701350400036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125357547602052) (lf 3457357) (lf 100061195862070)) (node (lf 85232590957989897410068490) (lf 66526426865737) (lf 94567328481320) (lf 136347495645256)) (node (lf 57727649128485) (lf 15973761226) (lf 1116987273641295896) (lf 6493992579054663139336)) (node (lf 1499191) (lf 3514795) (lf 1116998268757737512) (lf 792710507210866700))) (node (node (node (lf 5167751181) (lf 101166210547750) (lf 5167751181) (lf 5167751181)) (lf 57730333745223) (lf 3318163) (lf 1035933474257109050)) (node (lf 4228112407) (lf 1876195) (lf 1035927979182309430) (lf 1035953265466703962)) (node (lf 90673421238059478307602444) (lf 974899) (lf 963875879145439256) (lf 765686709752250376)) (node (lf 136352328261814) (lf 3293463) (lf 1117010363385823272) (lf 6051225692985136201750)))) (node (node (node (node (lf 1335435) (lf 84668301180954) (lf 1335435) (lf 1335435)) (lf 105565935485086) (lf 3178801) (lf 94563637723180)) (node (node (lf 14161191059) (lf 104465953521726) (lf 14161191059) (lf 14161191059)) (lf 5839167571) (lf 3506553) (lf 1035933474257174592)) (node (lf 8338730055520019054755) (lf 1892455) (lf 117656804573256) (lf 666607517547266056)) (node (lf 16040452263) (lf 974935) (lf 136347495645208) (lf 891787499318853640))) (node (node (node (lf 11074183301) (lf 107759119400992) (lf 11074183301) (lf 11074183301)) (lf 15235326147) (lf 3506497) (lf 963870381587251254)) (node (node (lf 13745439023113) (lf 108858631192646) (lf 13745439023113) (lf 13745439023113)) (lf 135254360342726) (lf 94567328481304) (lf 6040420424)) (node (lf 819750800901554310) (lf 57731273498697) (lf 3892641816) (lf 6272586614173472079880)) (node (lf 1466531) (lf 2040054) (lf 1026920777309929512) (lf 855760899175350284))) (node (node (node (lf 1122438) (lf 855774096133701668) (lf 1122438) (lf 1122438)) (lf 1630279) (lf 3424597) (lf 1116992771199664182)) (node (lf 2214813709) (lf 12691900403601495359512) (lf 9328721960) (lf 6040485964)) (node (lf 1400875) (lf 130857051963562) (lf 1026920777309929496) (lf 738665111987978248)) (node (lf 11437512784544503480342) (lf 3227913) (lf 6040387624) (lf 675621313871790100))) (node (node (node (lf 1302667) (lf 7453340380972290916390) (lf 1302667) (lf 1302667)) (lf 48933166948361) (lf 3424613) (lf 117653516124218)) (node (lf 12819095707) (lf 15504007331) (lf 125353654517818) (lf 5460866824533992112136)) (node (lf 96768634470564) (lf 13651122103079349665842) (lf 5637734424) (lf 855785093397463048)) (node (lf 11584834534455803985946) (lf 3277083) (lf 1117018059967332392) (lf 855766396733489174)))) (node (node (node (node (lf 1597603) (lf 828753601236353050) (lf 1597603) (lf 1597603)) (lf 1441187619047702576) (lf 3408183) (lf 94563637755948)) (node (node (lf 10000416900) (lf 12348883032) (lf 10000416900) (lf 10000416900)) (lf 48933972254741) (lf 3375485) (lf 1035933474257207360)) (node (lf 15369281699) (lf 61029808365607) (lf 136348502523976) (lf 6051207670890045292552)) (node (lf 35737416572945) (lf 16712130791) (lf 94562832187432) (lf 74773770731528))) (node (node (node (lf 188423) (lf 747687704002871332) (lf 188423) (lf 188423)) (lf 14161633475) (lf 3211591) (lf 864791188845625398)) (node (lf 48929945346057) (lf 135254360244374) (lf 4832034827) (lf 6040485960)) (node (lf 8486322024707295297670) (lf 57731273269289) (lf 125351036780568) (lf 693629115714191368)) (node (lf 12416606373) (lf 958573) (lf 5100748840) (lf 738667310608580620))) (node (node (node (lf 352267) (lf 765703202426667046) (lf 352267) (lf 352267)) (lf 98531217821735768159698950) (lf 3277145) (lf 100061598613558)) (node (lf 1279055281669750796) (lf 12765570287405265141786) (lf 819749699509993516) (lf 125351037190220)) (node (lf 783720904639398026) (lf 1957999) (lf 5637619736) (lf 828753600028393480)) (node (lf 9076653869361651925158) (lf 3211535) (lf 5637767208) (lf 81369766297620))) (node (node (node (lf 95668115947654) (lf 91266445148198) (lf 95668115947654) (lf 95668115947654)) (lf 99739700883462732043010058) (lf 3342703) (lf 125351037075514)) (node (lf 4362346521) (lf 59930430972003) (lf 105558217064459) (lf 6051162634893771505672)) (node (lf 3288719399) (lf 1859795) (lf 126450682888216) (lf 101164197412872)) (node (lf 4362575917) (lf 3522845) (lf 819749695013699628) (lf 738672808166719510))))) (node (node (node (node (node (lf 1204357) (lf 7305766419586253045782) (lf 1204357) (lf 1204357)) (lf 4362592315) (lf 3195179) (lf 94563100737580)) (node (node (lf 3288604689) (lf 855785095679164458) (lf 3288604689) (lf 3288604689)) (lf 12249124496039062568972) (lf 3506547) (lf 1117018059967332410)) (node (lf 11208532131) (lf 107598678076773038304280644) (lf 1026926277485690944) (lf 630578720930889736)) (node (lf 11879702699) (lf 958565) (lf 136347495530520) (lf 855758702299824136))) (node (node (node (lf 9463472261) (lf 855768597904474138) (lf 9463472261) (lf 9463472261)) (lf 12953567408) (lf 3440955) (lf 1116987273641623596)) (node (node (lf 118209782145171) (lf 104460584681534) (lf 118209782145171) (lf 118209782145171)) (lf 1761367) (lf 3506557) (lf 1035933474257272896)) (node (lf 1368103) (lf 1108016365720846534) (lf 125351037141003) (lf 7231799291609604079624)) (node (lf 12953460911) (lf 16577650871) (lf 1026915279751708712) (lf 6272568601973985820684))) (node (node (node (lf 1368199) (lf 765702103586127908) (lf 1368199) (lf 1368199)) (lf 55531042086981) (lf 3260747) (lf 8486367065097252634678)) (node (lf 10330573015638421454856) (lf 66526426882121) (lf 125351036649483) (lf 1035945568885194824)) (node (lf 57727649128487) (lf 13282128667113555558440) (lf 94563100622872) (lf 74772696530952)) (node (lf 101167016476820) (lf 210014640521278) (lf 105559156588584) (lf 765688909446594572))) (node (node (node (lf 1663115) (lf 882806693175001126) (lf 1663115) (lf 1663115)) (lf 48933166964805) (lf 3490139) (lf 963875879145439290)) (node (lf 2080595991) (lf 1859683) (lf 100064618414134) (lf 1117010363385823316)) (node (lf 26941055082509) (lf 1949872) (lf 105557948629016) (lf 747672311913824264)) (node (lf 16711622839) (lf 3211543) (lf 125351037141032) (lf 882786897804951572)))) (node (node (node (node (lf 1204359) (lf 792718200034033690) (lf 1204359) (lf 1204359)) (lf 864796144030826654) (lf 3391789) (lf 864785691555921964)) (node (node (lf 10134659219) (lf 96764003287088) (lf 10134659219) (lf 10134659219)) (lf 7449731147) (lf 3424633) (lf 963875879145504832)) (node (lf 11476983971) (lf 15369781412) (lf 5637734407) (lf 7231790284410349322248)) (node (lf 11745452199) (lf 8121147479) (lf 1117010363385823256) (lf 882780300064096264))) (node (node (node (lf 10000375941) (lf 792723697592205344) (lf 10000375941) (lf 10000375941)) (lf 13356277955) (lf 3375425) (lf 100060390441014)) (node (node (lf 963870385950048390) (lf 107758448476228) (lf 963870385950048390) (lf 963870385950048390)) (lf 52232641372183) (lf 3408255) (lf 9150611986836148224064)) (node (lf 88859811084653856798556166) (lf 1108016365720617126) (lf 1117018061242564708) (lf 693629111553441800)) (node (lf 3959873587) (lf 1693419988264583272) (lf 100060390408232) (lf 7010456379322219577356))) (node (node (node (lf 79791760533807327459983364) (lf 855785095276511268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125357547602052) (lf 3490125) (lf 963870381587365942)) (node (lf 10403070090) (lf 48933972287513) (lf 100064886702120) (lf 1035953265466703944)) (node (lf 57727112224777) (lf 15973761194) (lf 100059450884120) (lf 828752500516749320)) (node (lf 11437260579116744491030) (lf 3547567) (lf 5100863528) (lf 855785093665898508))) (node (node (node (lf 94567463469188) (lf 101166210596902) (lf 94567463469188) (lf 94567463469188)) (lf 48933166964745) (lf 3342687) (lf 1116998268757737530)) (node (lf 6375596055) (lf 15369789635) (lf 1116992772475125814) (lf 1117019159478976602)) (node (lf 97318390292645) (lf 811091) (lf 1026926274868150296) (lf 828759097586614280)) (node (lf 34638576050203) (lf 3424537) (lf 125351037190184) (lf 6125012669280108625942)))) (node (node (node (node (lf 1597579) (lf 6272631660065350516762) (lf 1597579) (lf 1597579)) (lf 864796144030826654) (lf 3244337) (lf 963864884029227052)) (node (node (lf 10403111059) (lf 891820490707484740) (lf 10403111059) (lf 10403111059)) (lf 6107603027) (lf 3539321) (lf 1116998268757803072)) (node (lf 1351717) (lf 57731273482279) (lf 9060433992) (lf 666607517949919240)) (node (lf 1450033) (lf 974903) (lf 1117018059967332376) (lf 891787499989942280))) (node (node (node (lf 13221666949) (lf 6980042784) (lf 13221666949) (lf 13221666949)) (lf 13624729795) (lf 3522881) (lf 1026920777309962294)) (node (node (lf 48929945346069) (lf 108858631241798) (lf 48929945346069) (lf 48929945346069)) (lf 118211594469526) (lf 9328607256) (lf 125351037075528)) (node (lf 1035923583015338118) (lf 57731273498665) (lf 105557411561496) (lf 6493947543058389352456)) (node (lf 1466515) (lf 16712122552) (lf 1116992771199516712) (lf 891789696731185164))) (node (node (node (lf 1138699) (lf 90166933520420) (lf 1138699) (lf 1138699)) (lf 56630687899719) (lf 3490133) (lf 100061598548022)) (node (lf 1812111373) (lf 52232909905947) (lf 125353654517800) (lf 125351037141068)) (node (lf 90067113590792198824411146) (lf 7315693645) (lf 105557411708952) (lf 738665112659066888)) (node (lf 105015777091751) (lf 3260681) (lf 125351037042728) (lf 7010456383720266088468))) (node (node (node (lf 1433739) (lf 855775194571587622) (lf 1433739) (lf 1433739)) (lf 57729259970569) (lf 3342697) (lf 125351037042746)) (node (lf 12819095703) (lf 1859779) (lf 126453166161978) (lf 5534653800828964536328)) (node (lf 96768634470540) (lf 2023651) (lf 117653516124184) (lf 882806691161735176)) (node (lf 4362575931) (lf 3375389) (lf 1117019159478976552) (lf 82469277925398)))) (node (node (node (node (lf 7158066364012550996100) (lf 7010510430214329516058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1441187619047702560) (lf 3424567) (lf 94564040409132)) (node (node (lf 1237015) (lf 7305793463174249873470) (lf 1237015) (lf 1237015)) (lf 12544308436063486623812) (lf 3391869) (lf 1116998268757835840)) (node (lf 11611185285) (lf 56631493189671) (lf 136348770959432) (lf 6124994647185017716744)) (node (lf 11215841098488869093392) (lf 16712130775) (lf 94563100622888) (lf 74773770780680))) (node (node (node (lf 319495) (lf 747687704405524516) (lf 319495) (lf 319495)) (lf 1613893) (lf 3227975) (lf 864791189114060854)) (node (lf 18143619751945) (lf 1108003719927611542) (lf 9328721944) (lf 125351037141064)) (node (lf 26940786663461) (lf 66527500738633) (lf 126450682626072) (lf 738665108095631368)) (node (lf 12416606357) (lf 892989) (lf 125351036928040) (lf 738667311682322444))) (node (node (node (lf 614411) (lf 828759099599880230) (lf 614411) (lf 614411)) (lf 117661100425350) (lf 3342681) (lf 1026920777310224438)) (node (lf 1279055281267048460) (lf 6376087639) (lf 94567328809004) (lf 1035953265466703948)) (node (lf 1417261) (lf 1648378493358686254) (lf 117653516009496) (lf 7010510420318724866056)) (node (lf 9076653869361651925142) (lf 3244303) (lf 6040420392) (lf 828753600833699860))) (node (node (node (lf 1140957193) (lf 91266445197350) (lf 1140957193) (lf 1140957193)) (lf 12175256455500754599946) (lf 3482023) (lf 136347495530554)) (node (lf 4362346513) (lf 57731139264581) (lf 105558753935371) (lf 6272523563778688778248)) (node (lf 7449485359) (lf 1859763) (lf 136347495497752) (lf 7231979435594699227144)) (node (lf 532541) (lf 3227943) (lf 819749695282135084) (lf 828753600967917590))))))
set_option maxRecDepth 524288 in
private def p13055 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17762f385dd048617421f4c107026d09fe145822d04ba0fa413f494981ea03424a3c393078905be0c3816f128b04240ae4943803602720eac04503a911fe01c847e86ab0a041aa445f873e0ed21ecc2d508be0f620eac049056d073e0e7836d03a9062e0c581aa832301940c8807c928310c410f4073807a01ca48ac039003d040608081651229230e17983a507050f1e10588bd11860f1a49fc18b043124f60ff866492770ba4184493387160ec2129c1f712650926124800b04a508c6118824a92730ed41bb830e926f115c2524935861a0ddc1da436f88a60f0c183836f053d24ce10381f4926304840e4492f82420c3a496c3a7057d08ce1be830f061a00e4119824a92570bb41a6449588ae1254242492987161212493c191042906960d2807c920b242c10f43f792020fda413c9050759202624784848fe70a5c16d40f1845e235a019c03300e103a607480e7101103a607487f101de209a074c0ed01d203c43f9480981d603a4404492585e20d32079c0f30155247617c891c924708d412549218366070a389c8e7043912a6176830c894f05e40d544a1813a024c0e1449f85e20d4a248c22b04b111fe11a824e88fb0bb41a94471800e014a204c471081111ee1e08437043d08d611a8233070511e60e0871288e30ffc096442581ce10920abc05d02ad10661468418809b00ec026405180760142027c03b009d056602e8158819b016c066425b8082096a12cc04104b10976020825c814b00f405240a3807a028a13ec05f04f90a961c482a485470e2415142a187120a8213fc05f04fd0ebe1c283ae87670e141d9429f87120a7a185c38706150c1e1c3830686130e1c18444618922118220fc491083d0fbe24883ee8873128424f440f8942103a1fcc4a107f110de21c8436885710e421544138872104a1fec43907f90fc621c83f088cf11c4233445788e2115a227c471089d0fee23883fa889b11fc226442d885a11f223bc42d08ed11be216846e88bf10b422f446d88da11ea22ec47908b90f0625483c0894b129c1e0449f893e0f0224ec49d0781128e25283c0890f128c1e04375890e0dd2096c03f02592426023890891c701944714135808e04d209ec047027904e60238138826f011c09b413b808e04ea0aec06502b911ce03284728157011405540b1808a02c2057c045015d02b602280ac819f018c06742638092098a48fc39d076908de11b88d68e271c4c06b8704923b0bdc00f491b805e01c2132c04904c9112e216844a8b5b006c12845ab8b5616b202ac04300a9244620083d289370fcc21e4445870a084a096c18102590fa621e849b088901ce03983e9014518d6023891087c70f8c03944838942120c1ba45ab840e16aa20bc2090c690f561ea8416881711b42054919811e101a110c90b044123f608388fc82af07bc0ab4421808e108248bc18b0429245602e8156922723e40a98405092524460c4807c91f30e1447c490f83fa066c110490d83ee081c10e442581de03b447b81f3095e05c6250842480df01840b8806e9217123c2194909831204d2483c3af120b0f0424684a1093d101623f840487630e1414b82d107610f361e684568843062421048f987160eba231c4a108c512b61c883af03a2051c10e44238912108c25688f8891f124424743e187c201ca229c4a108a523be10e88ef0845240e1998410891306bc10581f2805700ac0294415800a014a203c04501ee10521eec15900e60f7420343ff89120ffa1eac48907a924062568422919300a402943db87b6067a240c3750782232424048ff89560f1a463c38511ee12ae1e088c90955110e24d8406825f00fc09743cb888601cc1e583e287bf0f7c039443f891210fa097c103025d106611682af04b90fa61f4848907bd0f261e484188933018446343e589320f9247ec193008e075c09a43f588f20fd2013c02700a510ee018807180c201c21f9c49b07e5100624c843a87bb126c1ee43eb87d611e420048fb80c201be018806e88070f24201441583b202aa096c10302590f6e039841509320f6a463c02f00dd10860838134879f011c0c98107026d00b6016805281a3018c06842138716231a108c21300f60842089c3cf08410446088811307050ec6150845707620f361e6849491f310bc10f40db8196036a1e8c48b07a212ac47bc38b078d23d60d981c491e70e84478c1e7077110d621a821e8217042c00f48ef87a210ba476c42f07a212ac475c397078d23a610f81d311cf10bc20dc4ad083512161c283b088c312141ba44558922115222dc461095a0fda228c451095a116a472c1a700f9238e0c8815c91c30e5c10481d091bf001c00d824a91bb00dc1294261846e0a0212fc04904c20e8c12f48db88f20faa23ac387061604361e084750922128a085c10b021a0e0a46cc04904c1235e024825e91ab0ddc1be82b8857b023c04e428180ce0a0215bc2bd06f20ada468c2b9056e0e8c46848d380ce08c414048d1809208bc13040538086014a467c29905360e0446581c2919b0f0410e849f094210c2465c123023a007a464c4ad093911ce087815c88230e141d78309091a0f0e250847285bb0f04208847f09490a3e17082dd051e0f0a463c3af118b0f14461c48b118312b425548bf870a0e3c16583b0917b0e141c883b0917706bc10288b983ee07c21d6c3850759) (ReplayFast.packedGroup 6 0x1e4a4afc3a512aa0e0a45cc1210695025604a88b892bb081c317495786b605b22dcc22f12ad16ae2dc85aa82a7066c0a9495b874e1eca4acc35306c605724abc1b5036e007a4aac1b90376007a2dcc209041616e2462c38b118924be44488a703de20aa470c689040e1ac245cc66f04161922446c24b05de0c3a42fc77d111a0514438476f874e0a6c0dd83828dcf072c0e481b303d91996090817a882f081c20b463b840e22e22c7c6650416190204ac209040e18ea049c093012a0e0a164c2c910be05243b7456d85da24ba2b5c1af02562382164c14702a21d72160c2c90b1e0b3c160856c85931a8434682c90ad518564aa82c312aa0b442b6458f8ace0b1434745498dce163c16782c50d910b4e16982cd05a21512169c61505a615222c4c2cd05a616224aac68d058e1a824a9c3a306511b9e373858d05921b0a2c7c57f0582163a4a7c247129d25460f681c28ee71dcc1e2494f848a1ae2179c3a307060a7e179829e926f00e4126801d02490f461c583d0876724dc1d9493d84120872489c3ef0865243e22a82a4918b231424249038532232a47bc299070523b61c986c6917f0bac18848b78336087225dc011097514ae1c2852a903320641e248b586ba0d9a459c19b122522c601b824c89c70e14271443587f610d2457c8ed043d12061ac843885ff0bfc240436f848e0dba455c2e9071a240a413c43307de032222cc389104d038603480e087e311641f880c8912f03f448745f3871a17ca0b5c2dd02d5113e03684a5089e0a1a40ac209043d204e0cb81748fcb0dbc11145f386660eba184c10d06110ce61a283390be51f8e1d183308f7303f43bb451d8022147227dc01109f51dde10487768443088424247b7872e08241e242b185be0ac23d9c29b07050ec604d83b087a30f44242479b840e1a1a3bbc9051179144621c848d11f113e624683ac89df004428843c7872e0f1a20cc4f909dd036e0fd80da84ef00fc3bb40eb8f3609da066c0eb01990ac614a82b082af060c0ab40f38082106204bc09701e511ce0c78472879b0f3445f4107820e04d23d8c40f02d11e7e19b811906b224ea0c4c18902751e5608381388f130bb41874779870207823b3c1fb1279131626287b910291cbe1d383a504c91c2e12382450b9d104601482bc860f0424092429f85ea007a0eac357060d01e61ab84108023011403c801103aa09bc138880c83ab0114021872b04ce1e5439340d1852e0a7a039c0e3010e01ca008c0790022034405a81d50ecd131606c80d30f65075615781d481a300440688079016e0ab40ea40d1808601e43ca872e80f301e4007804900221de4068870a83ab07542624779800601c23bbc05902fa02041f1470f8e1e1de413a88968e1f09bc133877680230044007800304961c3c04e87888e230e3c242470f801e000c04e804900861c3c38882750fc51c3e13782670e1d1e2602480430e2a1fa413587e484db09b4139878884ef09dc4558279115909de13a82768f3709ac138826f11611d9e3b3826b04de1e5445747678f361d9a097c181025d1e6e02488b304f222da3cbc3d111f11e56008800304951e463cb82670f211d9e02180490f2a1e6c136879e8e5f1e34134879c84ef09dc45a434b85d60c3a15dc37d06ee0aea197c34b0ecd0cae197837706551c2e385881301ae1eda385c0d901a61ec237dc20711ed1bd637d870d0dea035438546fb929e1bec06b872e929f036406986f883d30e840f483b692830a5414f4849827e05043b84819843a1dce21b84b2869704fc3b9432786920d2c19343e18456099c12c40cd85b20332052c0e7011a029201ec03d01de0f8240bc159081a10b41af47ab8f560d7a408c9050765115622a8432901f03f44a0445b88b60372404c3a707051fc6175830c84630c3c186803904610a26251844d051116b600385ac8fdb0d640fe8119033605b224fc06700ca127a265c4cb09bd0ee61dc806700ca0ddc1a9439b81360e6a3edc30f06fe070a3e4c39d076d1eee03b84e1802a04d226fc05300ce0014032801508fa0d4c1bf812503850dd61ba8457053d13761ae83c4892b0d841b34223891a0eca029c1eb00a6088c26584dd0722125426f44b5878210ac2444495892a0b4425a4495892a12d404d82a1052e1382265c06100ca06a40bb42238446057c26547ab88da0f82109c3850416084a398c73109ae0ccc26c473186760d04296452b9012121a27cc16502c21f22277c7bb02c62122271c487091e24a2265c067000a019400a87da88a30a5c150439b852a0b141504053815613e402980cb0a550ac61cd80a1058a026c15884510541088e00980050139014e033800500ca0054271815f00a611f40924053929e138c26d8061000a019403184cb00a613bc3d588190fda205c3988163044602e440744ef80ce019408c847d0a5d138e27784e304160184002806500c6132c0bb82230fe2014c40880b90e71253e10584ee895712ac1e247db88fa0d4c092837f03911ebe03080630f431e843d747b58722253a3d0c7a10fb6035c3da47af8f5e20424a7c1d3090a2536089849691d307dc1c881af040a23a249bc3cd05410e7e1cf83b88157004c03a80aa904f24dc14f47d7870a209a3d7c7d701b21eba3d0c0d301aa1e823dcc0d70f71252e0c7810f026d0c1613b814f060a175a2f3c18907d1)) (q (ReplayFast.packedGroup 6 0x211a12dc1bd0459096615388d681070c841928382809f020c062804e849b07dc3d1423585e20d24194422d846a24520c2c185102d08ae0e188f5042f00d404e42158f361aba107c20f0c8a082c335420f8412081c31b40778c8e082403b41ef8bf217ec1058602818702f406180c50fa507a60f4816502c21ea20f4c7a502c61fea0b9c39d02af0d844b7415182a2214443881410ef905460a8814902861d3a0a8c83b029e1d720a6c189021e1eca079c2c910bd03b62a7855081d30cbc07980ed01d20cbc07980ed0e9904f6104895c81e70cbc0a6814f02861d6a074c1470e9103361ca88ec81570d5c3094077840e18e203ac78902de11f2035c3851199015e14a82c30541010614b809b0541000648880650f66000201dc4c50ee1000639880650f66000400b88d8801b02d43f0400180020334479800d09a2003407983b9099e134c03b8075040a083c01d81c10f5d00ee03b80f300ea083c00684d3099e08140308065094e01ac0b9400d81e6003403a807709c2052409e821700ce0194031803b1036216c42c82d909e6140c10284e8807703cc006807500ee13840a4813d0156018c10b80e90076019c03080570082208c41087ad0fde207c146827100fe0abc0c183cb04b10106079807700ea085c0a4800d09c2019c020887510e60b641388518827b01dc03a821700ca018c42e887900822092079c1e9099503b60a48151029e20e206ac07700ea0852066c4db00ca244429783370f6614c2000c9110001020626a80810dfa0584380408182c605943a6406b80c2019420c4001882a01ac000808111e614c2040c06b0002127c18d8081066e23cc26d408180ee01d400a852f09ea07a410a8507040e04dc3af406b8002127c035831b0102019c0328350810313b41cb807700ea0184031835d0432132c28484f704121dcc38180d50e7101ae03b8015027a01d403280630eb21ccc10c875f099601060f784f104121392000c07700ea000402083a504310106178832d0002135c1db84d88003127c020806700c2015c00b800500ca018c26c84eb0156146c07480810e321bdc390872d0e520b64148822d000209f4141824d0e4d00060c181ef0892111c225840b07ea0f8c066806b0002055a040c4eb0f9202ac28d831500c2019403180810e0e1cf43b681ef030603b421e844302021d5406b81c10e2d03b60338799045a0a2c00b800504b609a4127878e81030c540338017000a01940318291055e020439d876b03de060c076825d0456093c3c540ed80c6019c39d80650ed60184382843d0886040423c875081030c54030806301e610f41f980ed01021be40f7808d019903b6079844111b60abc03280630e6a0234052820b0935020618a80f3087e0a44076804100ae018c0c1827f07be020439b87bb06ca0caa28dc31500ce018c3c187390e4a1e1c13fc2af05b209fa275c39d11e1136629784db0686147a24dc06500c61cd4390876d01e6126c06644d58dfe1d2c0b38768893f127c26a44d780ee01d40eb821889ab136428d84d7066e0cd426a44d7877201dc00a84d7026e1d8409581e709d5146e297833709b5136626c852d0686146a488c06500ce11f23b9c2070ee62582482c91104b123be1c8888285130d5c14441e3874a078a45dc2f1069d220609d818906cd204e0fb8205117608740aa881290c707dc4664841806e1b9a401c1b503851ff6440801e8fcb082c1c8833b0eae253447c47dd84820d5c19f87e48eaf04ac482432f8fba0cbc3ab47dd8fba05140a0884c8fbb21040a588628fb3082c0d781f08f670bc43d9466d86c22492323c66d0416191a3d1c8bb040a23ba0eac24303a91dc63d187d901aa1f72270c4e100f91c8e0e0822881731c8c06280b910051c8e3b887228e3b1c7406287fc8ee302ec3b8471d8ea602ec38e4975811a028a010c021009d063e036854c826b06bc0f9410f821e063c09a447188e202ba4b9c1b303ca00d40e24195811e02ba09dc195027502c607b80b092e3167c4b8891f0b3e188419e861292e3188c1a2861287670a5416183b287e30fc4152481583fe205215cc38106f60ae24b7c2f1065125b60f288f492b707ec21c44cd83ca2482088c111027105ce032806102e613321f0c29107c10966145822d04b12556176834e8ffb02e43fe4905835e074247bc10d03a912b60d7820503a102ce0d48366811702cc04540e3870a12b2045c0e3011512061c384808347068c03e488d806e237c04e4883920a0eba3c9c0eb0f1a1e4c3ce40a7814e0782440c95512b52116446831285470a5c151454f840e153a142c2850f9d210e1d388f68f97215c3ce814110f91f160d988c28f670d841a743a387461eca3e1c1230f11106620c88810f86059c42147bd8f7a220c3e5816510951ef63de816102ce1f123dec7bd02c621122fcc209040e17e24b5c20703e525a603b81aa831b0cac4a98236830f061c0c6834e92cf0bb41a5836102de0d3a495c231125525960c3815c8fab222c3e78167109d1cae03d81aa82131e24176823102111c5639587dd0e2a02e43ea408b8116028a3fbc1a902f51cae3a3872b017e1fda3a3c0b3016a1d1a4b1c1e103ba03dc05649039012256c48148b783fa22da16bc17109060b5c0f94193832604da4b0c1f7040e087a084c2ed12560d4c0848958901306cc404479384d2) (ReplayFast.packedGroup 6 0x156419f856081df0d6c0b640e38336243206fc08f03c1023614c82f28117015c32a86d10cf21b0c36681fb035e0e1c1cb80cb052e1224213842908c2119c17487f305921b4a039c0570da201cc34b867903ee0e1c32a849d0d9901ce1ab86b880af022c02b808d090e126c03986bd03f60e1424e83570d6501ce0fd82d1058601cc0d7820b07220e1420e848d095e074c0e888f90be60f141a0835d026a02cc2158435078101ce0fd817100e61222046c08b011a24a4246817103f61f6424480cb035e122c20d8391041607441e388c505261ed4077847b03f60e1435e849f052a040c172846f08190236494848d08a619dc046867281a70804240408d8ab2026c15282470ce1022e328838b0c5e120c1504073819615e202bc05700e60eb4227808d035e022c069861501be0d5c34540df870a0754199845b0d29034e06f80ff01f606bc1c880d306ae0d64286850b025e1224213842b02e2123c20f84b30862038c25687b70df608740be829307b504be06586b481bf06bc1c8821f08160fdc3b988e908320e0c218833306820a4c1558425019605c417287d908d60ffc097408b835e0e4435f869305861b141e880fb01a61adc1ad847b0912109c214842b02e2123c20f83fb096610c404588f901c612b43db86fb043a037c18c8347052611dc13b43d1835e0e44205877311d20e0c18c835d013e049c22486ce811b0eb433b8661011a034e1c28439119a12bc0cb88b50f6d02361ab867080e70eb4328864b06ae07541a085ae80af12d41c883ad089e24a41e888c5091a122c24b829302e2114c20d8437097606bc24487d903a6074402d808d030213143bb890d0f7215d403980d300ad1316065869089770eb433087b90ab112d6328862f07160a8615084a786ae192a24fc1f90901127606584b4831b043c0c6449b8d7e0b442bd44878ce60b442ac44838c9a0b442a9447b81961b2a22dc3970872107425781d103a60f14093809f06ba112222cc1f70ab1113e09e863d027a082c33042fd85fa24921ddc33b0d9d0b6e22d82da875b07fc0fd866086f30cbc0e440038006113a085c00302150646001819082c7000c0b1429f80060a7a179c00305e50a0e0018282845b000c116425b8006096a1bac00312bd068e00181a2834b000c0d2433180062392181c00311950c0600188ce80fb000c03e401f8006007a17fc1ff0402183217ec237066102ae1ac80aa816307640584295871e0a540d7830105fe0bf4181837486030e3c14a87d7075a123422983630602250203fc07f09f1059e1688166859309ec336422386820ccc2ec416780fe088a0a4c6c3129e1b4209fc0031239011e123868c8023023c0564003800600440f583bb002101061ab84868023147425d8011008e139c27782d1117a123422984ef0022010428b4047897604fc00181e5008d04fe27782d100221454388848d08a611ea05cc8650eea052444a4045813a0722021c2c90172031405d871d027e1c7a007c0810f7a02f40b3400388b212ec0228043001e000c04e83790e29116627d80fd09750de60228043018602de38d80b70e19052e0a5813f0ebd0bfe17f845880930d5c17488f6808f0124023804506f224b223ec14b0ec50cf623e833d0de20d0c369433d867a0cdc368447d8bb617d419a85f688f7026c02b4479906a20a406987e688eb0e1c1c486ea8513091c144444f90861ff211ec23d0f890be610481ff08f505661ab84748207040c0c0815882b70be40ad834e801b00343ba444b870a241a224c8d512a503de07b82250e55111e15482ab100d10fe1bd837f065110f621e86e106b618aa21ec35906ae188a21ac35906ae25c21c1c383043d01a603480de88470814389856a8833081421143c98c8a0d5c31f40db886a036a1c6c38d06760eba0cfc2070815022e10281af07221074218848d01c607440e9821f043a022c043817d07da0f240cf441581761c22205c21f121623e215dc8d905750fde10488ae87eb026c49943eb840e127447f890106da0fc209ac13503e20f7c1f5812e86df082c475407f86ae0dba010c07f00410f8615483e086eb0e241ba43f3816e1d1a1f8c1f712d507a60f4854886730cfc19c410b806a042a1efc0e712e9064607a819086f30de43bc439987321d5a1eec09b07e10f3604f82be822b04c408a43cb81fa25820eac3850a2104361c3833505d20d5c08681d485bb026c1e6805685970b343ee416d840201b416e816c858f0e1c1c486be83d307a4163858883d307a416582d10d7507a62ba82c30aed017602e83dc82cf059c0f487a68773079c49043b783d60e760e1837b076d0e5606581fb01fa081406d83f702690e0e47381d086c706bc241434985ce0dac26e834e865b01242dc432b86560cb42f0416780d207a43fc816710010cbe004801901390cb62ee832b0482175a195c70b0bb90c960db80ae8637105c32142d986b60d5c31442c985920b643a1814110610b660a5813f0e810b26417873f028a20b2157c019000e0492150c1fb0a550a3641f81490ea90a2e33687b304c20c9a141c36300f909fe4b984cc84fb03f4408416383660bac481834a82c3058c3e687bf02c21f1a09bc07b026d09c6100835b089d05ae100835b00da05aa134c35d12a909760fe848081db03b4104820b0aad058e0b1888502ca21320b1c16702c6))) (q (q (ReplayFast.packedGroup 6 0xd6c2f04029802602c411381b7036a0dfc1bd80450dce00a43d9810f046902c600983f6809b0a340a781430ec900a61088499015e027419781ed005204e40588095109e21943ba880502820132058c13903da084416480b1109e21943e78775028208943ea816512ca221a058c1ef01620752113c01312a108962d085a30a660b742d442198bc601b42d4421785e20bf2106c439083a15aa0aec15d128a0ce2102c11900a507e609c879510050126123804883d723243e5414983fe07ec33740bf817e05220f4c26301d5024e049801e8303060c0c0887683cb0dac02941bf8ac21a041d8868480e70eac19f8072834306840df41e1832e22d20e5c3570781070e1e487d90cd60d5c33141a186ae0d6421a81a10a8e181c10285fe837f1214246852b09020d5c21a81a104fa151a0dec06d0de506a616c86dc83430d5c1ac860e817b07dc21c83c1086210ac40940bb817a031405d8724817b1d1405e87f482fb06840be413f803a04fa011c1bd0352008a0dec89f0efe09bc45041a984ea099c3c041a781fa156a0d1c1a30416082433141a38c62081c31f41a183f207f4337418d8ae207dc2b2417d8c1607dc308413f85ee011209dc31b0416105c3334123916a12aa07bc12306ae0d6430e40ab81561adc1ad8618817f02fc07b86ea824718941ad86d6823b163c10382090c6503de12082450dc102fe12182450db102d61bc88928163083c199809480cf07a44494053870e0c22022c9590699008e3c2826b1145004e02a8012801b00344024013808a08a402980450046089410683a7036609fc4b684cd04560c0c15e801303c2179c17581a30169014e0228229017e02c409180230352137c029813f008a071409180230352137c04e801b111a0c0403383770619014e02281a90046137c180822506f60dfc49f82bf00a60c3205fc1a9004601141128217017e24fa058c023008a06a411281a7038602c405fc0f7057102d60d9821680cf06a419888d9057d014e20c832c808b014c02280b5004602fc091812106ca237c03340bf861e0d2c05f40538046014c022817d037a0474091813b017e0c320bec311117e02fa022c0b5008a05f40d4893682fb07940f5808b008a02d40e0802303ca108403780eb03520d9415288d90892025c01d4045816a01140e481b506fe06a41b28965069d011612481bf016a07ac0f2817d0352011446c825f051505f6075808a82c301b44ab40eb8f2603ac136840c82af035c3e840b5844e02d401184a90466237c20388d0807700ec37a827504f211e205ac0b50382079402981eb02c2055a0b7c2f101190586124822701660d84141843b067a03d40b0808a82af02d40118227055e0a94203815682c300ec23c82750de9055e1b3836111b20ada09fc11d02770bac046408585e20212046c3a3011a007a05ac13b016a07241bf830e816b008c09d8227123202d209dc023027607240db8227080e0ae209dc13b044d0206083816104f20202083c2d3020d04ee19c8919004606fc21f804506ce0a0446a8958820f189c167854c817f0df41bb82ef11b20ad205ac2bb061d02c62668218810b0d84336818d0f6501362a083d10b6d00e638783748047015410d8039099a0edc3c481e90162041c1b383610276098c19e80e90f3a215c43e888f004605f402680bf016a10fc1d987930109041e01c83b70f1213340d4833912120f52058c3b703d21e2426682c30386072c1bd808b0942055c3c9800b04c900e6083845b04520d9c391822703d207940de8361016223f413183a90e2a00e42548793067a14e43ce842910f900e601c8922820f06a40d3813f03ca07ac1b2810703d225144aa81a0827f0d940d4816f12aa0d3c1bf821680cf019c0328307027e24aa05fc0bf0f390ac615885d480cf0d3c1a88067027d116e0f58228887f246c3fb43d583d20686045836504921e4c131843f034105161ea88490ea6051442543d590c211f441e43b3837e00dc022824e8343235c13187f1008902162e985d10766176a026c085028a06841ea804c817f1fac05ac0b5017d10a60a2888e884b12840e54419806e00e40e5440d81d61e42029c1e500a5102e464802b03950f4605085ec86eb0dd444c42bd8386071401a82bc86eb1dec135889a85870f440e5429f91860a7c1ba407f858601fa1ffc06500c205e2023c243008d034634c80d10d3508161c883af0916106c0fb81af040a074c05d88ee87f700ac46486e687ef0eac0f687da84fb07fc13e40bf901a065423887eb0f3a02fc41b42bb85d60aea19ec22306790f6e1c28474845706cc11543d1806e12821e3c1ff03f6155a1ddc1ff03f6198a0f7c20f06b207ba100c1fb04021822110c1fb03fe19aa070c485044212340cb83f901c205ea1c1c1fb09390de640280bd0ee90d1e07e82f886670ccc03b42e585ca0ccc1a085ca808b007400d800b024a011215fc0f7057d085e0e181c5055e085a19cc1b506f10bce179817486270cfc02b430381260272150c0010605042608482a1024204241508313061e21141bf80371261042608482a085e710ec0bb42bb85de0aea172c6ad06761722164c1ff03f6080430142a5803a002c09242a1825e088e19c822306720eec2eb41578f660d840ab80b308e50a6601b81c8852b002c4a14277875a10e20b6c13302ad04be1d2828a8207) (ReplayFast.packedGroup 6 0x80c10880990d8a0cdc059844500221b2205dc6750ba6024c36380990d8a0cdc05980130d1e081c44a40998166004c34785d301261b1c05d809903f2193c09582090422219205dc0130d1e174c04986c70c2e07f40cd80bb0c9e108c33a40bb8176004c34785d301261b1c45b843311e6123c06140bb80260302059c0130d1e024c06685d30046079c364857702120ebc24b843701661e2409088970c2d02ce04980cd00261a3c01181e70d9204241d7848b11821b1c05980bb128d02ce04986c7019a008c0f386c902120ebc24683c30ba61b143cf861706ba02ca061c38d0d91030605d868e81270d8404288f30d9202bc08480c080af079c17883a511ea056c02b83b9006a024a060c3a500261a3c2e982eb11721e241948617022e049c45940af8ba61b24362834111f212341e18493080a02bc05986168177081c33a40b381661a3c47c8497086e19d405bc90d032e0d9a057c34102321e7c3638013074a085c347812702a5027e00981ec812f042404f407786e203ec1a4404d8712128a021c7150186010c1f980c10e35010e06184150e1900b602181448047004c0f6891f005a092401181c10056004c01680af089e0844026809708761e82026c3ad01ee02dc2bd857d066e0452011c02d00aa01341318249002608440118077023a04ec1078257048a0cd445640af84c60382026c0ef009a174429c85af0562174a026c013089e02ec19c8139123605e40aa802d119203a40cb829504ca23740ca8013042202bc02682c1088e03fa08ac57b0aea15f4024857281ff193c1268674817702ec016824881ef174429c85af0ba60cac05082c5101502ee05d80ef802603dc0f640bb805a004c16380ab01de00b4009819511920a541328339027203a40c5844f015e013422380bb0aed03be29c85af068e1702026c04d115102be00981e90422113c45388a110a60c143c2402d802607b40778939038200b4009803311be084405780cf016e03b43d040f783920dec1da40ef802624d40f640e18422008c0768077023a04ec12b809b059e1fa205bc7150582030c07e80b681bf21a4148886e81a3042422240ad924e245c0bb40a7833603ba04cc121124100461d0801080d70e9c035407b867a0e943d980990cd900460d9807b11ea004408d8920813308dc193407b836602640e382af12c60f3c1f481df00f602b204cc32f002300440c980df12c500460ef81dd026e0042035c1bb014d01261c3804880d30194030817680af08f44924047810a0cf2022c359040900a617d804500520cfc1a085ce8053004c022802907760752014c8f903461234229838b00521a2c08a8699048a0342022c3570026011419f834101fe02140ff82e4808b004c1ab8027022e22ac47c848d07860c2c1238243008e143c0ff851300ae1932013c0270f12011436b80270f1201141c5858507621b72033c27b02aa0d4a014c3bf0916125c4608437078a078410e402781c201a40228789004e04240098122804f0eac01480130f120114110820f00d6065c0bd8175004e043c074806680d30d6c1d580e1008a004c3c48135021203dc3738099077e23e4094848d092e081c0cf83f9086e03f410e8591032e032c034817a81ef03dc31483f50a9504d61d5804500261e240f6820f0422109437382c3005e0a14448412384420752070c0130f1201141c586a50ade0ec43554045802603841dd80e1008a042400983c702ce1d9a03fc38f00fd045634c82cd0d1503860228073022a0114009810901c21a6433d819f01fa1602070c38b06b206cc0848123026a072404c88f9091a114c1c580e105a20b342b940e188a2038407e8582826b0424303819f01fa151a091c69b076215a208ac04506ae01ce08481d4808b004c02283bb002601143b382cb075901160a78123008a0d0400988f903aa123424b8171086e0454104821f068223e424b8437091a05c43c480731026069a08ac135034618c410e819702ea055408a8656829f004c091863f008a0d043c488f903aa12340b886630386084c3f2815506ba22ec34e4123808a0d5c1a081d481f7055431d404581f6011419f85ce808b075407d85b10722004c2e183af0f12011424b8437091a05c440985bc81f70d5c07d833f002603fe2e085af07220e1421c84310412048c49e40fb86ae075202bc38505f2082446680fb01fe015c463817f05261eaa058c2f50161036e0fd80da828707dc1f5414187120a22094c38b037d027e0f2844a80e70efc04f8072808b04a402241158196094a058c1b90229015e1c2838b095500a601480b100ad04d61ab83590bfd04a61ab83590b3d015e0098056813f0d5c1ac86070bfe1f643f281550f661882039c38b0402112c039809f0c020d6c32c409f841604a2033c3850b7e16d424e85ee80af019c04f82c900ae075204fc09f00af0d1402b409f83de0e2c16481a111f2125c21b8073013e04a647c848b083612340b884450f2e0a4c1c587e5035e1f640e8815502521ecc0c2835b0dbd027e1e488b70c0101ce33e835b0c11019e2d5838b05920e1403381410956138c1e081130856050c04f80730b69027e1ae82a7035e07440e981270632027c09a844905a217a20a1c3130b7d050621a804480cf0e2c47c844b091a011424083570b3d00a60148013042207b404a80668247065c09140458b4e)) (q (ReplayFast.packedGroup 6 0x6aa007c00711b2235c0d9800f10121dbc15981e30c6a033c07c400f91b2235c0d9832103c602a40d2400780ae236446b81d703b2001c1b28448800f004c06a805711b2235c0d98031000e003c07a802d0076010c00c89488077004c056402d801e064400980d5000e015c46c81e70162007c04886e6801f015c018805500b6004c02b803102f607640eb805503ce00ec1978075005a080c471800f00ba04242d4405d805a003c08385a904fa166a003c0570062001c00481d903ae01540f3805d02f6238c0bd802700a200b400785a880bb015402dc1c10075001e0038948808702341758124806301540eb81d900e200c401780e90086028a02bc8d911ae01ac11540518b1a0e24028815f00ae004c2b88207031a028c26480330b2a165c2c380cb00fe0d5c0a1842b10c60b8417181f303ea06640ce81b100b9014600985710146015c2a680e30862066c103818d0b0e0d6c02d859700a2256c044836902aa09a440c405b802615c405180570a9a038c12e843080b307f4022404d8066016429480130a0207fc291804d0a49016602d805f00b201e404181ff013a149c14b82db01fa131a04ec1ff00b60164026807f07fa037407e84c28107004c02d805f00b2141404e83570fe6091c041846480f301e402d805903fe029423483fd01ba03f426040a580b6017c3f98520813b004c27f404d80be01641ab8247009a020e226828680ff0e1c0e54079802613f2035c29b0376020c035404585d20cdc0224077821e06240ba407581d2028a033c06300c220ac3e8806701ae1faa033c89d054e019c40680651112076c0ec818100c624bc03087d1039a070443e885703d61024080406780c21f44032888900c620ac44e81cd014a0f9c22180670fd601d40eb88a7125e060c08081c110ad01d6031882b014a0fb42018065111221f409681c103d5019e031882b00c2055a02bc05700260f1a02bc025006615842ad8057021a247c2b140578066158403380570abe15942ad807f0ab9019e2b280330205015e02b80330ac1015e2b2807911f212341e184b7005206cc2ad802706ae034c08b85431276046c08f816f0ac5013e0fb820c804b027405784bf004a15fc03380750afa013c1b0805680eb1164051833705d201d403b805280cf086c05180750a8a019c0fe83590afa0ba419b805280eb045c012857f05f60e1c05180750772154c2ac80bd00ef0d5c2b9402585f601e447c80770916125c08b88c1086e028c03a8055075612f425c8559011607dc0cf890d0df600940cb8199033a0a4c072817507c610b41af8315129603a203cc341014501de47c848b118212340b8838b0ab2081c03b80790ae502be0098566814702bc48f80a3006614f42a08029021207541ab853a815f14fc04780330a7a028c086853a8147004c29b81f70a6900460f3801080cf0d84033408f8a72174400985c10136175404785af072a16ea047c8f3011d008e0f3845f0045023e2ed808f022e009a047c0a30116028c03785db0716004c2e085cf0212023c03c848d091605c446085bb040e01da051c5db0b9e0e142b682ed006a167204ec03300dd023e08488f880df19dc009869300de1b44045838b02120ebc012849706ba10dc05b406f923e004c349820711e619440fb85d70d9e15ac2118113032e12cc45a894680cf0bc40378366806b00d40b5806704e1022645b81fd0f6210c203ac57b02321512037c1870355013e1b08173029a0d9a019c7c3009e0bb4186803311a6092c332813e80a3063c2c3404f80ea0bb4118403792ce125201ac23f0951009610380d0804320cc05d802510ce00843ef80b310da0a7413a8574804b00843ef803301b21f02010c035004a1ffc01b886710da10443ae8275004100d60378869004a1ffc047803710ce21b405983d708ba0a5446b825f054e0acc208875d04ea0b5443880010212042c01484a902a2175a012c06f10d200dc43380b3006a006c048881d009e23243ae802500a20f4c1f2825907bd013e01b886710da09cc4384035806e219c436803504ea030a010c0b30042028a01ac86f10da0aac01b8867016620cc464875d004a013c04e8035004d01be48d87c104aa02243ff80df00dd0226436803710ce099c05984110eba00841e9840107c221ba037c86d006e219c13380b3055a124422088db07be207404880ce806f00dc43480af00dd00de01b822f011209443ed82a110e102be06180330f8221b405980c1055221ba044c0890147246c3e04089845e023c3ff8091103a039c044886d0166096405188db07ae23243ae80af004101be469886a80a31d740598051004203cc0a8806f0f81013e1ec804e818723243ae40c184de241401040b3906602cc05dc0550eb902ce062886c815f09e443840998d120264059842f118210c420786e3015e17dc00986b1040e07dc08c819b06b601b4378895b02d20da40aa8269078902ce2fb80130d62038c04cc0990c5902be2fb80130d6207dc04c862d01c6066c218840f02c21b8a04cc0990026238204cc689002602640af86b10dde02bc065819705e60554129859902e2203a057c90d085e2304218846302e2081c0fb80cb04a60fc41b9836d020a206414781848133004c0ff86b08127004c04c80bb042203041ae80af0126004c05d8211013202cc00840c18ba6024c36380130176) (q (ReplayFast.packedGroup 6 0x247c3ca8008801700ac00640098042051c44a4005873a000e009800f0ada000c1ed8011003e010c004800b094a115c00f803905460012008c001001e15b4002804307b6002c21c843107060064017400f802200fc019800307b6003c00a80310052091c022804b04e10056005803f00660f6c21c84310022000c00a802500330f2c02640158782104c21c843101c6013c3f6400f807600b400a800e8023004400c801b03fa007402380330282000a005c00b006600f2005c0050026002c02880268017014c14b800b039a08441cb820b035e0ef41df805706de0f1416f835d008205543ec8427083e11840e882e7024e0c741a6804904c200dc3f1800306ae00d2020c20b072e0f141ae836f05be06bc1a78351069225541be837704c20b5c2308003083a01040e983cd0069015e1cb820b035e12bc258817106c6107c3ec82e703a205543d983530092098418b831f1149014e028803a8017002c028c3570ada000a027c02500da009a025c27b0cda0122003c04b000d01061c380408073026c026400b800200e2001c0030015013600180508093000c04c404780060862021c003029100fe001817c807b000c21e403b80061b6201cc0030cb500d600186da8063000c34f402f80061922016c0030c4d00a60018610804f000c33f40258006182a00fc0030d05007600185e28037000c2d4401980061732008c0030bd5002e00580050436014407e8687042a004406d400b80261aba001c0010066002c00d80130756011c001801901fa155200dc0130006191200cc003071619140ff820f1105005e1a18006801309140034005800a000400980170be2027c00440178026000400380330036005c32f86ab0b221ba407e804b059e026c06489131029005e00d8019002e00742c585830092247c2c9401d8036004c0038033009600740078245059e092402a878c803b001c00d804b0002007432e80fd048a0b3c1ee401d81fa005c104821f086e001c00e82cf00fe1b5200ec0170412087c21983ef000e006c02580c9018e026c050845f0dc9006e0098001000e00cc2f785c70bca16cc05180fd048a0b3c04d890f102900660098001000e00cc00b83430cbe1aac2c886e9041203f4167809b0096209c10f4005800a009c08b8019070a005c03981d50052021400d85ef0b4a177c1768034803700a419d80330dd9001600c803300090066000856d0052197c0098002802f07fc0fd80130cd1004604d86ea800b06a416c83590c3d000e0e68029000619ac0e685c90fca0214356400380060eac19e81cd0109000e0088209039a00a41c883af088a1e5c2458497083610dc00b817f0526082440a80e5010e0d7c216846d0006001401f81ce8023082400c8197002222d42224019839a0824014839100220ebc24b8437002f088410e4011862a088a004c051000e0004205804b012a08443ba4007802e00443e48011002e0e7c04980250002004c00386950ca6002436040178046004200ac119014d002607e839b08aa2052003c08f000e004c00080170c7a19841cc841d0d16004c019806f070e0d5c13b40078436023c18a8001006601bc1748337002e08440038117001204ac31781f7094e014a004c0010f2a21ea003c21b000200541088017011e0cdc003812b0012072400c814d10f5006648d817a800f086c0008211011e0cdc0038854802f000422740158066023c037801500b200042fe83870156013c3024015802600cc037860d011e0bfc0224011800200cc045400f80661a94007800b0d51003e01986a5001e1a9c2e2833708be1a8400886a30c82220416f812b10fd003e48f86a900661a94005c00100510026095831506f60e0408883370026113c43d40078232045c2fe80130c7a001c0d6837f027a18bc0fb800902aa07c4215807f0c9500261c98175032e20641ae834e800f004c31e81190bfa045c18a813d0c5e07dc03b8117039223240a580130c7a0e1c25388cc800b013401e4003809a0f8a000c005022e000c00988f3000e0484037800100121a5c35c80bf03fe0562004c003004a002435a83f50d6500260018025000a001c090806f0002004c08b816706ae1a340ff80968003001c0028121023e046c479833d000206cc0b7807a800f23cc002811700060094047801311f6002434b80fd000d0026001801305fe001408b803300de02ac04b40078d2e1ae430d81bd014d001609783b90006004c019806f067a009c34b80990d721b0c0ff80488007001c0f3801307f6001400180ea800f0014001803900562482002c0330491000e0028003045e1cbc0d980130012001c06a822d0532007a003c003045e06cc3978005000e00240ef81e70016096c488847e801708bc009884104950026078822f0ede236417585ac800f000c00380f105662022003c003045e2364175872f11e606cc00988b108fe1b9a002c003002a002411788d911ae058c1274003800a08ec11c800b0036005c00e81b300060a7c13140058366235c46c8007000a04cc0f182b305e22022002c8d700ae236402a8007001e00640f381b3000a01f405481e311aa0c8c0ae8354800b0054032800500c2000403380810066049200cc1e70366004c034807d0152078c0988321011a047c0bd802f0dcd003e009805700aa003c031806112d2016c1ff400f80262364397800f02da) (ReplayFast.packedGroup 2 0x2008c0014001800a004c00080550b5603b40038033041e005c3be4005802600041088001000a0024210802b001602e4051400b80060014000802b073e002c0ca80b48013000c002839f0012002c0ca80550169002e0e283250015002605180031116)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13055 : (runProg 6 (evenMask 217) (s13055,get4 s13055 0) p13055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h76 h84 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u111 := (R u112 (R u110 (R u104 Z2482 104) 110) 112)
  have u108 := (R u112 (R u110 (R u104 Z2491 104) 110) 112)
  have u80 := (R u112 (R u110 (R u104 Z2495 104) 110) 112)
  have good : Claims4 f s13055 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z7227,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u62 (R u14 Z1520 14) 62),Z3503,Z5216⟩,⟨⟨(R u7 Z337 7),Z7634,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1919 u102 102) u103 103) u109 109),Z3833,(R (R Z5545 u93 93) u106 106)⟩,⟨(R u1 Z817 1),Z2566,(R Z4439 u109 109),Z6720⟩,⟨(R u7 Z1141 7),(R u121 Z2963 121),(R (R (R Z4849 u76 76) u102 102) u106 106),Z6849⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7325,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1632 u28 28) u64 64),Z3579,(R Z5263 u102 102)⟩,⟨⟨Z503,(R Z7772 u108 108),Z503,Z503⟩,(R Z2159 u46 46),Z3875,(R Z5608 u106 106)⟩,⟨(R u90 Z908 90),Z2655,(R (R Z4515 u102 102) u106 106),Z6752⟩,⟨(R Z1207 u56 56),(R u121 Z3048 121),(R (R Z5063 u84 84) u106 106),Z6892⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7499 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1723,Z3647,(R Z5433 u106 106)⟩,⟨Z559,Z2244,(R (R Z4007 u76 76) u102 102),(R (R Z5667 u100 100) u106 106)⟩,⟨Z973,Z2681,(R (R Z4766 u76 76) u84 84),(R Z6780 u80 80)⟩,⟨(R u90 Z1328 90),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z5115 u84 84) u100 100),(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7584 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1814 u100 100) u103 103),Z3733,(R (R Z5509 u93 93) u100 100)⟩,⟨(R (R u14 Z678 14) u46 46),(R u63 Z2415 63),(R Z4224 u109 109),(R Z5741 u102 102)⟩,⟨Z1077,(R u120 (R u117 Z2852 117) 120),(R (R Z4820 u76 76) u93 93),Z6811⟩,⟨Z1391,Z3388,(R (R Z5142 u84 84) u102 102),(R Z7128 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7262 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u63 Z1560 63),Z3521,(R Z5229 u93 93)⟩,⟨⟨Z387,(R (R Z7683 u108 108) u116 116),Z387,Z387⟩,(R (R Z1950 u40 40) u46 46),Z3854,(R Z5579 u93 93)⟩,⟨(R u65 Z843 65),Z2582,Z4452,Z6731⟩,⟨(R u71 Z1161 71),(R u62 (R u57 Z2971 57) 62),(R (R Z4859 u76 76) u106 106),Z6856⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7375 u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),Z3595,(R Z5286 u109 109)⟩,⟨⟨Z538,(R (R Z7794 u111 111) u116 116),Z538,Z538⟩,Z2194,Z3879,(R Z5615 u106 106)⟩,⟨Z919,(R Z2661 u116 116),(R Z4627 u109 109),Z6758⟩,⟨(R u120 Z1223 120),(R Z3069 u127 127),(R Z5071 u84 84),Z6906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7513,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1759 u100 100) u102 102) u106 106),Z3668,Z5441⟩,⟨(R Z572 u28 28),Z2251,(R Z4041 u76 76),(R Z5678 u100 100)⟩,⟨Z980,(R u117 Z2761 117),(R (R Z4774 u76 76) u106 106),Z6793⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z3326,(R Z5121 u84 84),Z6983⟩⟩,⟨⟨⟨Z247,(R Z7590 u28 28),Z247,Z247⟩,Z1821,Z3741,(R (R Z5513 u93 93) u109 109)⟩,⟨(R u7 Z719 7),(R u57 Z2509 57),(R Z4340 u109 109),(R (R Z5762 u106 106) u109 109)⟩,⟨Z1100,(R u57 Z2933 57),(R (R Z4827 u76 76) u102 102),Z6818⟩,⟨Z1427,Z3425,(R (R Z5152 u84 84) u106 106),(R Z7154 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7298 u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1601 u93 93) u127 127),Z3531,Z5245⟩,⟨⟨(R u65 Z418 65),(R Z7733 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1995 7),Z3861,(R (R Z5590 u100 100) u109 109)⟩,⟨(R u65 Z851 65),(R (R Z2610 u116 116) u122 122),(R (R Z4474 u100 100) u106 106),Z6741⟩,⟨(R u71 Z1169 71),(R u57 Z3022 57),(R (R Z4877 u76 76) u109 109),(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7412 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1692 65),Z3615,(R (R Z5420 u93 93) u102 102)⟩,⟨⟨(R Z544 u76 76),(R (R Z7813 u108 108) u116 116),(R Z544 u76 76),(R Z544 u76 76)⟩,Z2212,Z3883,Z5645⟩,⟨Z958,Z2665,Z4704,Z6765⟩,⟨(R u57 Z1253 57),(R (R Z3094 u28 28) u64 64),(R (R Z5091 u84 84) u102 102),Z6925⟩⟩,⟨⟨⟨Z165,(R (R Z7529 u28 28) u116 116),Z165,Z165⟩,(R (R Z1763 u102 102) u106 106),Z3707,(R Z5448 u100 100)⟩,⟨(R (R Z651 u93 93) u109 109),Z2258,(R (R Z4136 u84 84) u93 93),(R Z5696 u100 100)⟩,⟨Z989,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4800 u76 76),Z6800⟩,⟨(R Z1363 u28 28),Z3341,(R (R (R Z5128 u84 84) u100 100) u106 106),(R (R Z7032 u108 108) u116 116)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z7595 u28 28) u116 116),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,Z1828,Z3763,(R (R (R Z5521 u93 93) u100 100) u102 102)⟩,⟨(R u7 Z725 7),(R u121 (R u117 Z2544 117) 121),(R Z4372 u93 93),Z5855⟩,⟨Z1114,(R u57 Z2946 57),(R Z4836 u76 76),(R Z6835 u108 108)⟩,⟨(R Z1469 u61 61),Z3439,(R (R Z5170 u84 84) u109 109),Z7179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7311,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1605 u93 93) u127 127),Z3550,(R Z5252 u100 100)⟩,⟨⟨Z440,(R (R Z7744 u28 28) u108 108),Z440,Z440⟩,(R u121 Z2123 121),Z3866,(R (R Z5598 u102 102) u106 106)⟩,⟨Z877,Z2620,(R (R Z4484 u100 100) u109 109),Z6748⟩,⟨Z1187,(R u57 Z3033 57),(R Z4896 u76 76),(R Z6871 u111 111)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7490,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u65 Z1700 65),Z3620,(R Z5426 u93 93)⟩,⟨Z551,(R (R Z2238 u108 108) u111 111),(R (R Z4001 u76 76) u100 100),(R (R Z5661 u100 100) u102 102)⟩,⟨(R Z967 u84 84),Z2674,(R (R (R Z4756 u76 76) u84 84) u100 100),Z6770⟩,⟨(R u121 Z1276 121),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z5102 u84 84) u93 93),(R (R Z6942 u80 80) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7569,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1787,Z3715,(R Z5458 u102 102)⟩,⟨(R u14 Z663 14),Z2310,(R Z4172 u84 84),(R (R Z5715 u102 102) u106 106)⟩,⟨(R Z1046 u53 53),(R u62 Z2790 62),(R (R (R Z4814 u76 76) u93 93) u100 100),Z6806⟩,⟨Z1373,Z3359,(R (R Z5133 u84 84) u100 100),(R Z7064 u108 108)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7602 u111 111),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1838,Z3823,(R (R Z5530 u93 93) u100 100)⟩,⟨(R (R Z754 u80 80) u111 111),(R u121 (R u117 Z2551 117) 121),(R Z4416 u93 93),Z6715⟩,⟨(R (R Z1127 u94 94) u118 118),(R u121 Z2956 121),(R (R (R Z4841 u76 76) u100 100) u109 109),(R Z6841 u28 28)⟩,⟨(R u62 Z1509 62),Z3452,(R Z5208 u93 93),Z7203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7244 u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1553,Z3505,(R Z5222 u93 93)⟩,⟨⟨(R u7 Z339 7),(R Z7639 u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1931,Z3835,(R (R Z5549 u93 93) u106 106)⟩,⟨(R u1 Z823 1),Z2572,(R Z4440 u109 109),Z6722⟩,⟨(R u7 Z1143 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4851 u76 76) u102 102) u109 109),Z6850⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7326,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1637,Z3589,(R Z5266 u102 102)⟩,⟨⟨Z515,(R Z7778 u108 108),Z515,Z515⟩,(R Z2161 u46 46),Z3876,(R (R Z5609 u106 106) u109 109)⟩,⟨(R u90 Z910 90),Z2658,(R (R Z4523 u102 102) u109 109),Z6753⟩,⟨Z1210,(R u121 Z3058 121),(R Z5064 u84 84),(R Z6897 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7503,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1724,Z3651,Z5434⟩,⟨Z561,Z2245,(R (R Z4011 u76 76) u106 106),(R (R Z5670 u100 100) u106 106)⟩,⟨Z974,Z2682,(R (R Z4770 u76 76) u93 93),(R Z6782 u80 80)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5116 u84 84) u102 102),Z6973⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7586 u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1816 u100 100) u103 103),Z3735,(R (R Z5510 u93 93) u102 102)⟩,⟨(R u7 Z710 7),(R u63 Z2417 63),Z4248,(R Z5745 u102 102)⟩,⟨Z1079,(R u120 (R u117 Z2855 117) 120),(R (R Z4821 u76 76) u93 93),(R Z6814 u108 108)⟩,⟨Z1393,Z3390,(R (R Z5146 u84 84) u102 102),Z7145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7268 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u63 Z1566 63),Z3524,(R Z5233 u93 93)⟩,⟨⟨(R u1 Z389 1),(R Z7688 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1990 7),Z3858,(R (R Z5587 u100 100) u102 102)⟩,⟨(R u65 Z845 65),Z2586,(R (R Z4469 u100 100) u102 102),Z6732⟩,⟨(R u71 Z1163 71),(R u63 (R u57 Z3019 57) 63),(R (R (R Z4860 u76 76) u106 106) u109 109),Z6857⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7393 u108 108) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z1663 1),Z3596,Z5301⟩,⟨⟨(R Z540 u76 76),(R Z7799 u108 108),(R Z540 u76 76),(R Z540 u76 76)⟩,Z2196,Z3880,(R Z5626 u109 109)⟩,⟨Z926,(R Z2662 u116 116),(R Z4644 u109 109),(R Z6760 u108 108)⟩,⟨(R (R Z1229 u72 72) u84 84),Z3071,(R (R Z5088 u84 84) u93 93),Z6918⟩⟩,⟨⟨⟨Z161,(R Z7518 u108 108),Z161,Z161⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3670,(R (R Z5443 u100 100) u102 102)⟩,⟨(R u14 Z609 14),Z2252,(R Z4044 u76 76),(R (R Z5681 u100 100) u109 109)⟩,⟨Z982,(R u117 Z2764 117),(R Z4778 u76 76),Z6794⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z3328,(R Z5122 u84 84),(R Z6988 u108 108)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z7591 u28 28),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1822,Z3753,(R Z5515 u93 93)⟩,⟨(R u7 Z720 7),(R u121 Z2535 121),Z4348,(R Z5777 u106 106)⟩,⟨Z1101,(R u57 Z2939 57),(R (R Z4828 u76 76) u106 106),Z6823⟩,⟨(R u90 Z1433 90),Z3427,(R (R Z5155 u84 84) u106 106),(R (R Z7168 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7300 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1602 u93 93) u127 127),Z3534,(R (R Z5247 u100 100) u102 102)⟩,⟨⟨(R u65 Z421 65),(R (R Z7737 u28 28) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1997 7),Z3862,(R Z5592 u100 100)⟩,⟨(R u65 Z853 65),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4475 u100 100) u106 106),Z6742⟩,⟨(R u71 Z1172 71),(R u63 (R u57 Z3029 57) 63),(R (R Z4878 u76 76) u109 109),(R Z6865 u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7413 u28 28) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1694 65),Z3616,(R (R Z5421 u93 93) u106 106)⟩,⟨⟨Z547,(R (R Z7827 u108 108) u111 111),Z547,Z547⟩,Z2230,Z3886,(R (R (R Z5653 u100 100) u102 102) u106 106)⟩,⟨Z961,Z2668,(R (R Z4751 u76 76) u84 84),Z6766⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z3097 u28 28) u64 64),(R (R Z5094 u84 84) u109 109),(R Z6928 u108 108)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z7535 u108 108),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,(R (R (R Z1764 u100 100) u102 102) u106 106),Z3708,(R Z5449 u100 100)⟩,⟨(R u14 Z653 14),Z2262,(R Z4140 u84 84),(R Z5700 u100 100)⟩,⟨(R Z992 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4801 u76 76) u100 100),(R Z6802 u108 108)⟩,⟨(R Z1364 u28 28),Z3351,(R (R Z5129 u84 84) u100 100),(R Z7038 u80 80)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z7598,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1832,Z3776,(R (R (R Z5522 u93 93) u100 100) u106 106)⟩,⟨(R u71 Z742 71),(R u121 Z2547 121),(R (R Z4392 u93 93) u109 109),(R Z6041 u80 80)⟩,⟨(R Z1123 u94 94),(R u57 Z2947 57),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z6837 u116 116)⟩,⟨(R Z1470 u61 61),Z3443,(R Z5178 u84 84),(R Z7185 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7320,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1606,Z3572,(R Z5256 u100 100)⟩,⟨⟨(R u14 Z453 14),(R (R Z7750 u28 28) u108 108),(R u14 Z453 14),(R u14 Z453 14)⟩,(R u121 Z2125 121),Z3868,(R (R Z5600 u102 102) u109 109)⟩,⟨(R u90 Z895 90),Z2623,(R Z4496 u100 100),(R Z6749 u80 80)⟩,⟨Z1193,(R u57 Z3034 57),(R Z5060 u84 84),(R (R Z6878 u108 108) u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z1701 65),Z3642,(R Z5429 u93 93)⟩,⟨Z553,(R Z2239 u108 108),(R (R Z4002 u76 76) u100 100),(R (R Z5663 u100 100) u106 106)⟩,⟨(R Z968 u84 84),Z2675,(R (R (R Z4757 u76 76) u84 84) u102 102),Z6773⟩,⟨(R u121 Z1277 121),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R Z5103 u84 84) u93 93) u100 100),Z6950⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7572,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1788,Z3716,(R Z5462 u102 102)⟩,⟨(R (R u14 Z675 14) u46 46),(R (R Z2320 u46 46) u61 61),(R Z4184 u84 84),(R Z5723 u102 102)⟩,⟨(R u117 Z1056 117),(R u62 Z2792 62),(R (R (R Z4815 u76 76) u93 93) u102 102),Z6807⟩,⟨Z1375,Z3382,(R (R Z5136 u84 84) u100 100),(R Z7073 u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7603 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1871,Z3824,(R (R (R Z5532 u93 93) u102 102) u106 106)⟩,⟨(R u14 Z761 14),Z2560,(R Z4422 u100 100),(R Z6716 u80 80)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u121 Z2957 121),(R (R Z4843 u76 76) u100 100),(R (R Z6844 u28 28) u108 108)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z3456,Z5209,Z7204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7248 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1554,Z3512,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u7 Z340 7),(R Z7641 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1943,Z3837,(R (R Z5560 u93 93) u109 109)⟩,⟨(R u1 Z828 1),Z2576,Z4447,Z6725⟩,⟨(R u7 Z1145 7),(R u62 (R u57 Z2966 57) 62),(R (R Z4853 u76 76) u102 102),(R Z6852 u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7329 u111 111),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),Z3591,(R Z5271 u106 106)⟩,⟨⟨Z519,(R Z7780 u116 116),Z519,Z519⟩,(R Z2162 u46 46),Z3877,(R Z5611 u106 106)⟩,⟨(R Z913 u84 84),Z2659,(R (R Z4559 u106 106) u109 109),Z6755⟩,⟨(R u120 Z1212 120),(R u121 Z3059 121),(R (R Z5065 u84 84) u109 109),Z6903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7508 u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1726,Z3663,Z5437⟩,⟨Z564,Z2246,(R Z4014 u76 76),(R Z5674 u100 100)⟩,⟨Z976,Z2686,(R (R Z4772 u76 76) u100 100),(R Z6784 u80 80)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5117 u84 84) u106 106),(R Z6978 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7588 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1817 u103 103),Z3738,(R (R Z5511 u93 93) u106 106)⟩,⟨(R u7 Z714 7),(R Z2423 u48 48),(R Z4316 u93 93),(R (R Z5753 u106 106) u109 109)⟩,⟨Z1082,(R u120 (R u104 Z2914 104) 120),(R (R Z4824 u76 76) u93 93),(R Z6815 u111 111)⟩,⟨(R u90 Z1421 90),Z3422,(R (R (R Z5149 u84 84) u106 106) u109 109),(R Z7148 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7288 u108 108) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1585,Z3525,(R Z5235 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z7695 u28 28) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1992 7),Z3859,(R (R Z5588 u100 100) u106 106)⟩,⟨(R u65 Z847 65),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4471 u100 100) u102 102),(R Z6733 u80 80)⟩,⟨(R u71 Z1165 71),(R u57 Z3020 57),(R (R Z4866 u76 76) u106 106),(R Z6859 u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7398 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z1672 1),Z3613,Z5305⟩,⟨⟨(R Z541 u76 76),(R Z7801 u116 116),(R Z541 u76 76),(R Z541 u76 76)⟩,Z2198,Z3881,Z5638⟩,⟨Z938,(R Z2663 u116 116),Z4676,(R Z6761 u111 111)⟩,⟨Z1235,(R Z3092 u64 64),(R Z5089 u84 84),Z6919⟩⟩,⟨⟨⟨Z162,(R Z7520 u116 116),Z162,Z162⟩,(R (R Z1761 u100 100) u102 102),Z3675,(R (R Z5444 u100 100) u106 106)⟩,⟨Z625,Z2256,(R Z4124 u84 84),(R (R Z5685 u100 100) u109 109)⟩,⟨Z983,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4782 u76 76),Z6795⟩,⟨Z1341,Z3337,(R Z5125 u84 84),(R Z6990 u116 116)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z7593 u28 28) u108 108),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1826,Z3756,(R Z5516 u93 93)⟩,⟨(R u7 Z722 7),(R u121 (R u117 Z2538 117) 121),Z4352,(R Z5823 u109 109)⟩,⟨Z1102,(R u57 Z2941 57),(R Z4829 u76 76),(R Z6826 u111 111)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3428,(R Z5163 u84 84),Z7174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7303 u80 80) u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1603 u93 93) u127 127),Z3545,(R (R Z5248 u100 100) u106 106)⟩,⟨⟨(R u65 Z422 65),(R (R Z7739 u28 28) u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z2086 57),Z3863,(R Z5593 u100 100)⟩,⟨Z859,Z2613,(R Z4478 u100 100),(R Z6744 u108 108)⟩,⟨(R u71 Z1174 71),(R u63 (R u57 Z3030 57) 63),(R (R Z4881 u76 76) u109 109),(R Z6866 u111 111)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7466 u80 80) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z1695 65),Z3618,(R Z5422 u93 93)⟩,⟨⟨Z548,(R (R Z7828 u108 108) u116 116),Z548,Z548⟩,(R (R Z2236 u108 108) u111 111),(R Z3984 u76 76),(R (R (R Z5655 u100 100) u102 102) u109 109)⟩,⟨(R Z964 u84 84),Z2669,(R (R (R Z4754 u76 76) u84 84) u93 93),Z6767⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z5096 u84 84),(R Z6937 u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z7537 u116 116),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,Z1765,Z3710,(R Z5452 u100 100)⟩,⟨(R u14 Z654 14),(R Z2267 u48 48),(R (R Z4144 u84 84) u100 100),(R (R (R Z5709 u102 102) u106 106) u109 109)⟩,⟨Z1023,(R (R u117 Z2771 117) u125 125),(R Z4807 u76 76),(R Z6803 u111 111)⟩,⟨(R Z1366 u28 28),Z3353,(R (R (R Z5130 u84 84) u100 100) u109 109),(R Z7049 u108 108)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z7599,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1833,Z3778,(R (R Z5523 u93 93) u100 100)⟩,⟨(R u71 Z745 71),(R u121 Z2548 121),(R Z4400 u93 93),Z6713⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R u57 Z2948 57) u61 61),(R (R (R Z4839 u76 76) u100 100) u106 106),(R Z6839 u28 28)⟩,⟨(R Z1471 u61 61),Z3446,(R Z5181 u84 84),(R Z7193 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7322 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1628 u28 28) u64 64),Z3574,(R (R Z5258 u102 102) u106 106)⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,Z2151,Z3873,(R Z5603 u102 102)⟩,⟨(R u90 Z899 90),Z2626,(R Z4506 u100 100),Z6750⟩,⟨Z1199,(R u121 Z3046 121),(R (R Z5061 u84 84) u100 100),(R (R Z6879 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7497 u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z1703 65),Z3644,(R Z5431 u100 100)⟩,⟨Z555,(R (R Z2240 u108 108) u111 111),(R (R Z4003 u76 76) u100 100),(R (R (R Z5664 u100 100) u106 106) u109 109)⟩,⟨Z969,Z2676,(R (R Z4762 u76 76) u84 84),(R Z6776 u111 111)⟩,⟨(R u90 Z1316 90),(R u62 Z3188 62),(R (R (R Z5104 u84 84) u93 93) u102 102),(R Z6955 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7575 u111 111),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1791,Z3729,(R (R Z5465 u106 106) u109 109)⟩,⟨(R (R u14 Z676 14) u46 46),(R Z2321 u61 61),Z4196,(R (R Z5726 u102 102) u109 109)⟩,⟨(R Z1070 u93 93),Z2825,(R (R (R Z4816 u76 76) u93 93) u106 106),(R Z6808 u28 28)⟩,⟨Z1389,Z3384,(R (R (R Z5138 u84 84) u102 102) u106 106),(R (R Z7078 u80 80) u108 108)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z7628 u108 108) u116 116),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,Z1893,Z3825,(R (R Z5536 u93 93) u102 102)⟩,⟨(R u14 Z770 14),Z2561,(R Z4427 u102 102),Z6717⟩,⟨(R u7 Z1135 7),(R u121 Z2961 121),(R (R Z4844 u76 76) u100 100),(R (R Z6846 u28 28) u116 116)⟩,⟨(R u62 Z1515 62),Z3458,(R Z5210 u100 100),(R Z7211 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7258,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u63 Z1557 63),Z3519,(R (R Z5224 u93 93) u102 102)⟩,⟨⟨(R u7 Z342 7),(R Z7643 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1949 u46 46),Z3840,(R Z5575 u93 93)⟩,⟨(R u65 Z840 65),Z2581,Z4448,(R Z6728 u111 111)⟩,⟨(R u71 Z1158 71),(R u62 (R u57 Z2970 57) 62),(R (R Z4857 u76 76) u102 102),(R Z6853 u111 111)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7367 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3593,(R Z5275 u106 106)⟩,⟨⟨Z535,(R (R Z7792 u108 108) u116 116),Z535,Z535⟩,Z2189,Z3878,(R Z5612 u106 106)⟩,⟨Z917,(R Z2660 u116 116),(R Z4567 u106 106),Z6756⟩,⟨(R u120 Z1217 120),(R u121 Z3060 121),(R Z5067 u84 84),Z6905⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7510 u116 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1729,Z3666,Z5438⟩,⟨(R Z571 u28 28),Z2250,(R Z4027 u76 76),(R Z5675 u100 100)⟩,⟨Z977,(R Z2689 u56 56),(R (R Z4773 u76 76) u102 102),(R (R Z6789 u80 80) u108 108)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5119 u84 84) u109 109),(R Z6980 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7589 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1820,Z3739,(R Z5512 u93 93)⟩,⟨(R u7 Z716 7),Z2507,(R Z4322 u100 100),(R Z5759 u106 106)⟩,⟨Z1088,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z4826 u76 76) u100 100),(R Z6816 u116 116)⟩,⟨(R u90 Z1424 90),Z3424,(R (R Z5151 u84 84) u106 106),(R Z7150 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7296 u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1600 u93 93),Z3528,(R Z5236 u102 102)⟩,⟨⟨(R u65 Z415 65),(R (R Z7728 u108 108) u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1993 7),Z3860,(R Z5589 u100 100)⟩,⟨(R u65 Z849 65),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4473 u100 100) u106 106),Z6740⟩,⟨(R u71 Z1167 71),(R u57 Z3021 57),(R Z4874 u76 76),(R Z6860 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7400 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1689 65),Z3614,(R (R Z5419 u93 93) u100 100)⟩,⟨⟨(R Z543 u76 76),(R (R Z7812 u108 108) u111 111),(R Z543 u76 76),(R Z543 u76 76)⟩,Z2207,Z3882,Z5641⟩,⟨Z940,(R Z2664 u116 116),Z4688,(R Z6764 u80 80)⟩,⟨(R u57 Z1248 57),(R (R Z3093 u28 28) u64 64),(R (R Z5090 u84 84) u100 100),Z6923⟩⟩,⟨⟨⟨Z163,(R Z7522 u28 28),Z163,Z163⟩,(R (R Z1762 u100 100) u106 106),Z3677,(R Z5445 u100 100)⟩,⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z2257,(R Z4132 u84 84),(R Z5693 u100 100)⟩,⟨Z986,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4799 u76 76) u93 93),(R Z6796 u28 28)⟩,⟨(R Z1362 u28 28),Z3339,(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z6992 u28 28)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z7594 u28 28) u111 111),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1827,Z3757,(R Z5519 u93 93)⟩,⟨(R u7 Z723 7),(R u121 Z2541 121),Z4364,(R Z5830 u109 109)⟩,⟨Z1103,(R u57 Z2945 57),(R Z4832 u76 76),(R Z6829 u28 28)⟩,⟨Z1461,Z3434,(R (R Z5166 u84 84) u109 109),Z7175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7308,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1604 u127 127),Z3547,(R Z5249 u100 100)⟩,⟨⟨(R u65 Z424 65),(R Z7741 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z2089 57),Z3864,(R Z5596 u100 100)⟩,⟨Z864,Z2617,(R (R Z4482 u100 100) u109 109),(R Z6745 u111 111)⟩,⟨Z1182,(R u63 (R u57 Z3031 57) 63),(R Z4892 u76 76),(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7484 u80 80) u108 108) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z1698 65),Z3619,(R Z5425 u93 93)⟩,⟨⟨Z550,(R (R Z7830 u111 111) u116 116),Z550,Z550⟩,(R (R Z2237 u108 108) u111 111),(R (R Z3996 u76 76) u93 93),(R (R Z5657 u100 100) u102 102)⟩,⟨(R Z966 u84 84),Z2670,(R (R Z4755 u76 76) u84 84),Z6768⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5100 u84 84),(R Z6939 u80 80)⟩⟩,⟨⟨⟨Z194,(R (R Z7562 u108 108) u116 116),Z194,Z194⟩,Z1773,Z3713,(R (R Z5456 u102 102) u109 109)⟩,⟨(R u14 Z657 14),Z2308,(R Z4168 u84 84),(R (R Z5711 u102 102) u106 106)⟩,⟨Z1044,(R u62 Z2789 62),(R (R Z4813 u76 76) u93 93),(R Z6804 u116 116)⟩,⟨Z1372,Z3355,(R (R Z5132 u84 84) u100 100),Z7059⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z7601 u108 108),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1834,Z3800,(R (R Z5526 u93 93) u100 100)⟩,⟨(R u71 Z748 71),(R u121 (R u117 Z2550 117) 121),(R Z4404 u93 93),Z6714⟩,⟨(R (R Z1126 u94 94) u118 118),(R u121 Z2955 121),(R (R Z4840 u76 76) u100 100),(R Z6840 u28 28)⟩,⟨(R u62 Z1504 62),Z3451,(R Z5185 u84 84),(R (R Z7198 u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7323,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1629 u28 28) u64 64),Z3575,(R (R Z5260 u102 102) u109 109)⟩,⟨⟨Z493,Z7769,Z493,Z493⟩,(R Z2157 u46 46),Z3874,(R Z5606 u102 102)⟩,⟨(R u90 Z907 90),Z2629,(R Z4508 u100 100),Z6751⟩,⟨(R Z1205 u56 56),(R u121 Z3047 121),(R (R Z5062 u84 84) u102 102),(R (R Z6881 u111 111) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7498 u111 111),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1712,Z3645,(R Z5432 u102 102)⟩,⟨Z557,(R Z2241 u111 111),(R (R Z4004 u76 76) u100 100),(R (R Z5666 u100 100) u106 106)⟩,⟨Z971,Z2680,(R (R Z4763 u76 76) u84 84),(R Z6779 u80 80)⟩,⟨(R u90 Z1317 90),(R u62 Z3192 62),(R (R Z5109 u84 84) u93 93),(R Z6957 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7578 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1813 u100 100) u103 103),Z3732,(R Z5482 u109 109)⟩,⟨(R (R u14 Z677 14) u46 46),(R u63 Z2413 63),(R Z4216 u106 106),(R Z5738 u102 102)⟩,⟨Z1076,(R (R Z2848 u53 53) u56 56),(R (R Z4817 u76 76) u93 93),Z6809⟩,⟨Z1390,Z3385,(R (R (R Z5140 u84 84) u102 102) u109 109),(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7630 u111 111) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1897 u53 53),Z3830,(R (R Z5540 u93 93) u102 102)⟩,⟨(R u14 Z772 14),Z2563,(R Z4431 u106 106),Z6719⟩,⟨(R u7 Z1139 7),(R u121 Z2962 121),(R (R Z4847 u76 76) u100 100),Z6848⟩,⟨(R u62 (R u14 Z1516 14) 62),Z3501,(R Z5211 u102 102),(R Z7217 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13055 ok13055)
