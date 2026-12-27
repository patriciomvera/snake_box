import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s41595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 999900284157935664) (lf 90117)) (node (lf 123708011454621) (lf 900822189115768890) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 9150539918246993887276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338135) (lf 7305676339897124077576) (lf 6510338135) (lf 6510338135))) (node (node (lf 1138699) (lf 3522875) (lf 8781623065464292442182) (lf 1138699)) (node (lf 10920940888539839889416) (lf 1026940568519524363) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128106595147973) (lf 7822320309438543102010) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474425509) (lf 855777397084340236) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 3288670225) (lf 9150449837458353291292) (lf 3288670225) (lf 3288670225)) (node (lf 5839151171) (lf 8486466154184659615816) (lf 5839151171) (lf 5839151171)) (node (lf 136355080093896) (lf 8560081966206000955414) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 8043492070650799079562) (lf 1116978478555529244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414163272303001626) (lf 963880277192015912) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 12691792317210438565960) (lf 5682227753418909384712) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16712130791) (lf 1044939577892864032) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335429) (lf 3326231) (lf 8560262124484747264048) (lf 1335429)) (node (lf 11476983971) (lf 954868679756480523) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 7084387493895012302902) (lf 125907571875973) (lf 125907571875973)) (node (lf 1008928926708973726) (lf 882809989696618504) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 11611021453) (lf 3260743) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 1117019159478976523) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486230763019452426) (lf 9150548933142830039098) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 108203214782563847118569510) (lf 1044939576550686732) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1243039678052057092) (lf 3449251) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466515) (lf 8486466129995403804700) (lf 1466515) (lf 1466515)) (node (lf 119311307530437) (lf 8265123246295321624660) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449927727) (lf 8781623039076013375510) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127663780156267462668) (lf 117656804573224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1117010363385823272) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 101164196724744) (lf 136903762026697) (lf 136903762026697)) (node (lf 141303956185273) (lf 7305703376888051138596) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 972886383511928902) (lf 2483101701)) (node (lf 125905692565637) (lf 954873081225707592) (lf 125905692565637) (lf 125905692565637)) (node (lf 118210990497987) (lf 8043681236124437119030) (lf 118210990497987) (lf 118210990497987)) (node (lf 141302345490649) (lf 693631310173995020) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1187975) (lf 3490133) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 7379472334386467536924) (lf 97318390243469) (lf 97318390243469)) (node (lf 14765605004) (lf 8486403099391829803072) (lf 14765605004) (lf 14765605004)) (node (lf 135805189808295) (lf 101166881308692) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396180759362191382) (lf 954857684640038952) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610110882003) (lf 8486529212276024311894) (lf 122610110882003) (lf 122610110882003)) (node (lf 1657385143260479536) (lf 882806692369694746) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 6375596055) (lf 954857688062918700) (lf 6375596055) (lf 6375596055)) (node (lf 175926223011872) (lf 8264961094718503436332) (lf 175926223011872) (lf 175926223011872)) (node (lf 12765570287405265141786) (lf 7969669054559328321544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 25636552798) (lf 104465954029606) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 319495) (lf 3391789) (lf 972886383914582086) (lf 319495)) (node (lf 819750800901554310) (lf 1035944471588290644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286983) (lf 8486484158687564480566) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 855766401967898636) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3244383) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 7084387479601361141788) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 8121032805) (lf 855768601662275606) (lf 8121032805) (lf 8121032805))) (node (node (lf 118759605141640) (lf 819740903148535836) (lf 118759605141640) (lf 118759605141640)) (node (lf 9076653869361651925158) (lf 900822184887795752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 972852294155173896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 7453250305681208459296) (lf 1728691) (lf 1728691))) (node (node (lf 10625612834976808796176) (lf 900819985864507399) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1153027620231119008) (lf 8265006130714777223212) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321693) (lf 6125057697579801018376) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 8191327237512327004198) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 891817191635730480) (lf 155655)) (node (lf 123708011454609) (lf 963872583899070522) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868501719538221060) (lf 8486466138791496826924) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376087583) (lf 7305703361494888349704) (lf 6376087583) (lf 6376087583))) (node (node (lf 614411) (lf 3440961) (lf 8781695125257353756746) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1117012563684425818) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147913) (lf 8412616119798322495546) (lf 128106595147913) (lf 128106595147913)) (node (lf 1044961022799544484) (lf 855780695619272716) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5570207763) (lf 3441009) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 8265042150715703230492) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 8486484168583169130568) (lf 14295916739) (lf 14295916739)) (node (lf 16040681643) (lf 999900282413105174) (lf 16040681643) (lf 16040681643))) (node (node (lf 1286173) (lf 94567328481320) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 1035937872303685672) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441764553) (lf 6493884492663606050824) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577781943) (lf 8191237162221244547104) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3277083) (lf 107764891713604) (lf 1335431)) (node (lf 15235113123) (lf 963875882702389312) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 8412553067204515938358) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 7305793433487435923464) (lf 1843297) (lf 1843297))) (node (node (lf 11611119757) (lf 3162443) (lf 11611119757) (lf 11611119757)) (node (lf 59926403964965) (lf 837755296490520604) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695947) (lf 9150566947541339553850) (lf 1695947) (lf 1695947)) (node (lf 135805726957799) (lf 8781623033578455236620) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 8486484144393913319452) (lf 12550824099) (lf 12550824099)) (node (lf 120960574963908) (lf 8412724220483030745172) (lf 120960574963908) (lf 120960574963908)) (node (lf 16040911023) (lf 7305631313796454940698) (lf 16040911023) (lf 16040911023))) (node (node (lf 121506840682637) (lf 123151745089547) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405471) (lf 1117012562409111592) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272265) (lf 909801896485748744) (lf 15101272265) (lf 15101272265)) (node (lf 1153058410315055288) (lf 999900283352629284) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 999910180299456586) (lf 4630618117)) (node (lf 30239321546787) (lf 1008916274136809479) (lf 30239321546787) (lf 30239321546787)) (node (lf 127008023060679) (lf 9150485880549023481910) (lf 127008023060679) (lf 127008023060679)) (node (lf 1153045214564942040) (lf 765688905285664780) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1302667) (lf 3178841) (lf 1302667) (lf 1302667)) (node (lf 95119165653132) (lf 8412490002516081475612) (lf 95119165653132) (lf 95119165653132)) (node (lf 647243) (lf 8265096213702441074752) (lf 647243) (lf 647243)) (node (lf 9076843046387410583718) (lf 108863999754260) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12416376969) (lf 85770966892555) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 1026915279751708712) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653084887) (lf 8486511200076538052698) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 1071957876719599642) (lf 974947) (lf 974947))) (node (node (lf 14966595743) (lf 981879282806915083) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 7084387488397454164012) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245001371) (lf 828747002958528520) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 972878685722574886) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1368199) (lf 3178801) (lf 999917877283504216) (lf 1368199)) (node (lf 8486322024707295297670) (lf 981902375571374166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 9150593966940080570422) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473609) (lf 3375457) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8043618171436002656284) (lf 12819226791) (lf 12819226791)) (node (lf 6510207049) (lf 8486529200181396406336) (lf 6510207049) (lf 6510207049)) (node (lf 57731139051561) (lf 855771900197208086) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 85231410240267290920763402) (lf 900805696441352220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 1026922976333217832) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 792723702222815268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958549) (lf 8191147090228696973344) (lf 958549) (lf 958549))) (node (node (lf 10625756967207516209168) (lf 963870384875814966) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 7822320301741961707564) (lf 5033730115) (lf 5033730115)) (node (lf 1810651) (lf 8560027915313891016712) (lf 1810651) (lf 1810651)) (node (lf 3178761) (lf 8781650069469870669862) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 7305793455477668479024) (lf 548875)) (node (lf 2885984291) (lf 1026922976333217803) (lf 2885984291) (lf 2885984291)) (node (lf 125907571876035) (lf 8486484153190006341676) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195735) (lf 8560081958509419560968) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1663115) (lf 3547567) (lf 8781695136252470034526) (lf 1663115)) (node (lf 11745468587) (lf 1035951066443415563) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 8043735281518988918842) (lf 128107668906121) (lf 128107668906121)) (node (lf 61029942616135) (lf 104465953816588) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 7896161312436369653788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 9150593976835685220424) (lf 14430134419) (lf 14430134419)) (node (lf 15973564586) (lf 1044939577221775382) (lf 15973564586) (lf 15973564586))) (node (node (lf 51129505521691) (lf 102258474024971) (lf 51129505521691) (lf 51129505521691)) (node (lf 104466155454634) (lf 1008922871206674472) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904298930391) (lf 8190984947447971807240) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164312) (lf 8781695102167609573408) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3473693) (lf 122058542874718) (lf 1597579)) (node (lf 10773096719422698307588) (lf 1008911876090232843) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 47834058006599) (lf 7896071254737473241142) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510338137) (lf 7969885227341442498568) (lf 6510338137) (lf 6510338137))) (node (node (lf 647185) (lf 3178833) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 963856087935942684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 8486529196882861523002) (lf 14698537163) (lf 14698537163)) (node (lf 135805324288167) (lf 104463939616788) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1507506) (lf 9150593952646429409308) (lf 1507506) (lf 1507506)) (node (lf 52232775720983) (lf 9150611997831264501844) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449976881) (lf 6494019610548032061466) (lf 7449976881) (lf 7449976881))) (node (node (lf 120956816408716) (lf 126452897726504) (lf 120956816408716) (lf 120956816408716)) (node (lf 864796144299327662) (lf 1035953265466703912) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1794139) (lf 1071931485487005704) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 7305676356389798494246) (lf 893021) (lf 893021)))) (node (node (node (lf 11074084997) (lf 3408169) (lf 1071975470918910040) (lf 11074084997)) (node (lf 30239724199971) (lf 1035937874518523976) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 8486457137089800208438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564909216) (lf 882782497342128140) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1433735) (lf 3342681) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 7084369465202851627036) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8043744292016778559552) (lf 5302214727) (lf 5302214727)) (node (lf 7047274597) (lf 108864402407444) (lf 7047274597) (lf 7047274597))) (node (node (lf 14563942537) (lf 117656804573195) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841255) (lf 900819985864507432) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 9150621008329054142554) (lf 122609976631495) (lf 122609976631495)) (node (lf 811059) (lf 7453376403172240179226) (lf 811059) (lf 811059))) (node (node (lf 12819095703) (lf 1026915282369413164) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 8043618180232095678508) (lf 141300197744817) (lf 141300197744817)) (node (lf 999920078253801626) (lf 6125039683181291503624) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195139) (lf 891817190964641830) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061023700435124228) (lf 3408183) (lf 1071984267414585448) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 1026938371845161046) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 7379562422871689527354) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 855771899526119436) (lf 1876069) (lf 1876069))) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (node (lf 26941189365801) (lf 9150422815860589019164) (lf 26941189365801) (lf 26941189365801)) (node (lf 598033) (lf 8043735289215570313288) (lf 598033) (lf 598033)) (node (lf 136904835916005) (lf 828753600967917590) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 120407194837147) (lf 981870486713761803) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184567) (lf 954868679756480552) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 104465416757296) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 891813892027105312) (lf 8121147479) (lf 8121147479))) (node (node (lf 12953329823) (lf 1026920777309929479) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 8412616112101741101100) (lf 13356277955) (lf 13356277955)) (node (lf 15101304989) (lf 855775197792616456) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 1044936280029069354) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 8191246178216592326704) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1116994971498381370) (lf 11208532131) (lf 11208532131)) (node (lf 14295834821) (lf 9150593961442522431532) (lf 14295834821) (lf 14295834821)) (node (lf 122610245099727) (lf 909828288926007304) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550791339) (lf 1117018060974129252) (lf 12550791339) (lf 12550791339)) (node (lf 8560262138234951729288) (lf 9150539925943575281722) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61029808136231) (lf 891817189219811340) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959873587) (lf 8486457122796149047324) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 8265105231896812109908) (lf 48933972369477) (lf 48933972369477)) (node (lf 892973) (lf 7969885235038023893014) (lf 892973) (lf 892973))) (node (node (lf 33537319477269) (lf 109960223064104) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362575931) (lf 981902372551442472) (lf 4362575931) (lf 4362575931)) (node (lf 16711885015) (lf 720650709317615624) (lf 16711885015) (lf 16711885015)) (node (lf 141303956299993) (lf 8560036937906308562980) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 909834889216999492) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1035933476472012864) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 8486367065097252634678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288929) (lf 8191327221019652587528) (lf 6510288929) (lf 6510288929))) (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (node (lf 90673421238059478307602444) (lf 1116978477548240924) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832722061) (lf 7896107289032050409536) (lf 14832722061) (lf 14832722061)) (node (lf 127008828350631) (lf 891802890870751252) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14429642899) (lf 3539325) (lf 14429642899) (lf 14429642899)) (node (lf 30239992635415) (lf 819749693805658152) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317907479) (lf 9150566962934502342742) (lf 65427317907479) (lf 65427317907479)) (node (lf 893033) (lf 828759098794573850) (lf 893033) (lf 893033))) (node (node (lf 2214846487) (lf 819749693805658123) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 7379517379178834346028) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765570287955625001034) (lf 6493929528659879837704) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105565) (lf 7969786164642314584102) (lf 2105565) (lf 2105565)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 891820491110137924) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1117002668079775816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 8486466144289054965814) (lf 4899528773) (lf 4899528773)) (node (lf 6778806339) (lf 999876089398591500) (lf 6778806339) (lf 6778806339))) (node (node (lf 1695919) (lf 3473755) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 8043600157037493141532) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 9150548936441364922432) (lf 7449731143) (lf 7449731143)) (node (lf 7047274569) (lf 909835981346619412) (lf 7047274569) (lf 7047274569))) (node (node (lf 118757994446984) (lf 85770966990876) (lf 118757994446984) (lf 118757994446984)) (node (lf 135802505322663) (lf 1026920777309929512) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 9150621013826612281444) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 828753601639006240) (lf 2023635) (lf 2023635))) (node (node (lf 35736342749213) (lf 1116987273641295883) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695649) (lf 7379562415175108132908) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321755) (lf 7305631303900850290696) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 7453376409769309945894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083120300038) (lf 3391803) (lf 8191327254005001420868) (lf 9740205152083120300038)) (node (lf 57727649128485) (lf 1117010364392734806) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047028745) (lf 8265006138411358617658) (lf 7047028745) (lf 7047028745)) (node (lf 107598678076773038304280612) (lf 8560027917512914272268) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605737) (lf 8043645193033766928412) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 9150539933640156676168) (lf 5839167571) (lf 5839167571)) (node (lf 1117020816129425608) (lf 855780696290361366) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 120407194820755) (lf 1008892087766876188) (lf 120407194820755) (lf 120407194820755)) (node (lf 2039993) (lf 1026926274868150312) (lf 2039993) (lf 2039993)) (node (lf 53332287332425) (lf 122058139672670) (lf 53332287332425) (lf 53332287332425)) (node (lf 974903) (lf 1071957877122252832) (lf 974903) (lf 974903))) (node (node (lf 12953329821) (lf 1116992772206690358) (lf 12953329821) (lf 12953329821)) (node (lf 13624729795) (lf 8043735273822407524396) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 8560199070791429079082) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 1044936280431722544) (lf 155653)) (node (lf 12953329809) (lf 900822184887795723) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 8043744281021662281772) (lf 1613893) (lf 1613893)) (node (lf 53332690001951) (lf 828759097586614280) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 106507) (lf 3350935) (lf 8560289158177139441734) (lf 106507)) (node (lf 10920940892388331929608) (lf 1035947767908483083) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 110514274869385) (lf 7896107285733515526202) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474179749) (lf 7305676342096147333132) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (node (lf 4362477585) (lf 7822320292945868685340) (lf 4362477585) (lf 4362477585)) (node (lf 5839151123) (lf 9150548940839411433544) (lf 5839151123) (lf 5839151123)) (node (lf 136355080077512) (lf 8781442895090918227990) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 8043618172539944263818) (lf 1116978477548142603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414163272302936090) (lf 981894675969933352) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 12691900403601495457864) (lf 5903588682303826657288) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16712130775) (lf 1071961175657136160) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597573) (lf 3162395) (lf 8781623053369664536624) (lf 1597573)) (node (lf 12013854883) (lf 954868683447631936) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 7379535399074901999670) (lf 15369674949) (lf 15369674949)) (node (lf 1008928926708908190) (lf 891817188951375880) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 95118293049477) (lf 3293511) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350187) (lf 1117019160754192486) (lf 33538393350187) (lf 33538393350187)) (node (lf 1486237360290619402) (lf 8265123232001670463546) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 131407277777123) (lf 7453376395475658784780) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1243039678521843716) (lf 3473785) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12550856883) (lf 9150548916650155622428) (lf 12550856883) (lf 12550856883)) (node (lf 990910679573217476) (lf 8412697198885266473044) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 909391) (lf 8781695096670051434518) (lf 909391) (lf 909391))) (node (node (lf 88521223397517) (lf 117653515862027) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 1008926169741606952) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 104462731608072) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 8560081973902582349860) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 999907981276201030) (lf 4630585349)) (node (lf 15369281669) (lf 963880277192015879) (lf 15369281669) (lf 15369281669)) (node (lf 127007083520195) (lf 8265042165009354391606) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025179297) (lf 720652908340871180) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1302673) (lf 3359063) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 7895981168451274506268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120959836651660) (lf 9150485886046581620800) (lf 120959836651660) (lf 120959836651660)) (node (lf 9076870068535266394310) (lf 104465416192020) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805764233) (lf 3473791) (lf 10805764233) (lf 10805764233)) (node (lf 11437512780695877238806) (lf 963864884028997672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 9150611998930776129622) (lf 119311441748167) (lf 119311441748167)) (node (lf 974965) (lf 891813891624452122) (lf 974965) (lf 974965))) (node (node (lf 10805829787) (lf 954857684640038923) (lf 10805829787) (lf 10805829787)) (node (lf 1441187618913386528) (lf 8412535047308448284716) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 121510733373595) (lf 8559964864919107715080) (lf 121510733373595) (lf 121510733373595)) (node (lf 25636487262) (lf 882806693175001126) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 581639) (lf 3457325) (lf 999907981678854214) (lf 581639)) (node (lf 1035923583015338118) (lf 1035944469373550603) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 9150566945342316298294) (lf 7047028807) (lf 7047028807)) (node (lf 15369789635) (lf 7305586270103599759372) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473613) (lf 3277151) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 7379535384781250838556) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 8412724209487914467392) (lf 14966972615) (lf 14966972615)) (node (lf 7047258185) (lf 7305604289999667413014) (lf 7047258185) (lf 7047258185))) (node (node (lf 1269787) (lf 819740897712504843) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 954865381221548072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 76973665845260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135255098540210) (lf 828759099197227040) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10625756950164884652048) (lf 900819990092513334) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1153027619828400288) (lf 8412580083304722071596) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241820701) (lf 6493992579054663139336) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 8560262118987189125158) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 909831590145245232) (lf 548871)) (node (lf 8265006124671624773776) (lf 981886979388424203) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940559313576148996) (lf 9150548925446248644652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376054863) (lf 7453277314084833198088) (lf 6376054863) (lf 6376054863))) (node (node (lf 1155211) (lf 3473729) (lf 8560289168072744091736) (lf 1155211)) (node (lf 10994466657705893576714) (lf 1026943869403299936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107668906181) (lf 8486403096093294919738) (lf 128107668906181) (lf 128107668906181)) (node (lf 125909249589412) (lf 7305703363693911605260) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 8412616103305648078876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 9150566955237920948296) (lf 14295916691) (lf 14295916691)) (node (lf 15235375275) (lf 1044936278686892054) (lf 15235375275) (lf 15235375275))) (node (node (lf 18143888236565) (lf 100064618266664) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1117002666804314152) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043093) (lf 828739306377019400) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577650871) (lf 8560181050895361425440) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3326235) (lf 108864403341382) (lf 1597575)) (node (lf 8338730055520019054755) (lf 981890280943468608) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 9150422830154240180278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690051161) (lf 7969876220142187741192) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 6346382602072256233604) (lf 3195211) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 864776894657396764) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 8412724206189379584058) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 8781695091172493295628) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 9150566931048665137180) (lf 12550824083) (lf 12550824083)) (node (lf 120960776315076) (lf 8486511196778003169364) (lf 120960776315076) (lf 120960776315076)) (node (lf 131407076245678) (lf 8781370839695903424538) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 87971467575436) (lf 125353386082344) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911309487) (lf 1026943867054456872) (lf 105015911309487) (lf 105015911309487)) (node (lf 16711950553) (lf 972852292208459784) (lf 16711950553) (lf 16711950553)) (node (lf 1121531562716496056) (lf 1044936279626416164) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 1044946176573243466) (lf 2483200005)) (node (lf 30239724216359) (lf 1008916276754251848) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 8043735279319965663286) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764448) (lf 792710503452540940) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1433739) (lf 3211609) (lf 1433739) (lf 1433739)) (node (lf 96768634421388) (lf 8486276978811053899804) (lf 96768634421388) (lf 96768634421388)) (node (lf 647239) (lf 8412670166292385923136) (lf 647239) (lf 647239)) (node (lf 9076870068535266164902) (lf 122058139484180) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14563860617) (lf 9060024331) (lf 14563860617) (lf 14563860617)) (node (lf 135802505339063) (lf 1035922479140667432) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 9150593986731289870426) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 972881983452151834) (lf 974931) (lf 974931))) (node (node (lf 10671579287) (lf 1008900883591462956) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 7379535393577343860780) (lf 106115691389089) (lf 106115691389089)) (node (lf 120410684874907) (lf 7231817306008113594376) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303889002688) (lf 999900283486847014) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 1630343) (lf 3244337) (lf 1044953873557291096) (lf 1630343)) (node (lf 26940786663461) (lf 981902372551442443) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286981) (lf 8486529194683838267446) (lf 5973286981) (lf 5973286981)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331))) (node (node (lf 139273) (lf 3408225) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 8264979100320919928860) (lf 16040452263) (lf 16040452263)) (node (lf 647241) (lf 9150611986836148224064) (lf 647241) (lf 647241)) (node (lf 8121032777) (lf 7305631311597431685142) (lf 8121032777) (lf 8121032777))) (node (node (lf 85232590831888008332066826) (lf 954848891969896476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515703) (lf 1035930175722176552) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 101166210785318) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8560081971703559094304) (lf 2023543) (lf 2023543))) (node (node (lf 10805829789) (lf 981884783385329718) (lf 10805829789) (lf 10805829789)) (node (lf 6644342851) (lf 7896107278036934131756) (lf 6644342851) (lf 6644342851)) (node (lf 14832853149) (lf 6272640657369000624136) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 7305703380186586021930) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 7969876242132420296752) (lf 286739)) (node (lf 2886000675) (lf 1035930175722176523) (lf 2886000675) (lf 2886000675)) (node (lf 14295802051) (lf 9150566939844758159404) (lf 14295802051) (lf 14295802051)) (node (lf 123710025195727) (lf 104465953783816) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 1117015861950873696) (lf 102815948431523) (lf 102815948431523)) (node (lf 1044953874296258756) (lf 8265096210403906191418) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61029942616103) (lf 891813890684928012) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12013756563) (lf 3391859) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 8043735265026314502172) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 8486529204579442917448) (lf 14698569923) (lf 14698569923)) (node (lf 15168258218) (lf 1071961174986047510) (lf 15168258218) (lf 15168258218))) (node (node (lf 15944730714125) (lf 102263909990440) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454618) (lf 1026937269984591912) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272279) (lf 8559919828922833928200) (lf 15101272279) (lf 15101272279)) (node (lf 1693419988264583272) (lf 6494001601647080685604) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1335443) (lf 3490077) (lf 127556101013608) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1026926277217255488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 8043645207327418089526) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018337) (lf 8191246156226359771144) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 253963) (lf 3211601) (lf 253963) (lf 253963)) (node (lf 90673421184014633310388236) (lf 981870486713860124) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504387) (lf 9150611983537613340730) (lf 14698504387) (lf 14698504387)) (node (lf 128108608413863) (lf 101165807435796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10256777044239291965446) (lf 3441021) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1458340) (lf 8486529180390187106332) (lf 1458340) (lf 1458340)) (node (lf 48934106488855) (lf 9150621005030519259220) (lf 48934106488855) (lf 48934106488855)) (node (lf 909417) (lf 855777398023864346) (lf 909417) (lf 909417))) (node (node (lf 120957017759884) (lf 126450682626059) (lf 120957017759884) (lf 120957017759884)) (node (lf 864796144299327646) (lf 1117018059967332392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52233044189211) (lf 5903633718300100444168) (lf 52233044189211) (lf 52233044189211)) (node (lf 892989) (lf 828759099599880230) (lf 892989) (lf 892989)))) (node (node (node (lf 13221568645) (lf 3424553) (lf 1044957171689521246) (lf 13221568645)) (node (lf 56628540137507) (lf 1035937872303685643) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 9150539923744552026166) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1153045214430691488) (lf 891789696731086860) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 1695879) (lf 3359067) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 7379517370382741323804) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8265105220901695832128) (lf 6375989323) (lf 6375989323)) (node (lf 66527500755045) (lf 118760007204884) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14564139169) (lf 123154362793995) (lf 14564139169) (lf 14564139169)) (node (lf 105015642841239) (lf 954863182198259752) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631447) (lf 8486529217773582450784) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 8781650062872800903194) (lf 679987) (lf 679987))) (node (node (lf 14966579351) (lf 1035922479140667403) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 8264979109117012951084) (lf 141300197744801) (lf 141300197744801)) (node (lf 990912328639266970) (lf 6493974564656153624584) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3219847) (lf 1044939578295517222) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 3424567) (lf 7969885260326791331908) (lf 9740205138888510980100)) (node (lf 57727649128487) (lf 1035945571099918422) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 7822284280641524072506) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930162520133) (lf 7305631306099873546252) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 9731940489) (lf 3375461) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622121) (lf 7379562406379015110684) (lf 35737416622121) (lf 35737416622121)) (node (lf 794641) (lf 8265096218100487585864) (lf 794641) (lf 794641)) (node (lf 128108608659657) (lf 7305658333195195957270) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 102814874558611) (lf 981870490002604060) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 963875879145439272) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 999895882152001584) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147447) (lf 972878685319921696) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813471) (lf 1026920777309929483) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 8486403088396713525292) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 7231871349203642138632) (lf 1810645) (lf 1810645)) (node (lf 3326217) (lf 909831589742592042) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 8560181059691454447664) (lf 1106053)) (node (lf 11476967587) (lf 900825487650652224) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 8486529189186280128556) (lf 15369576645) (lf 15369576645)) (node (lf 122610245099679) (lf 972878683709308936) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9731940485) (lf 3162439) (lf 9731940485) (lf 9731940485)) (node (lf 12550758563) (lf 1117018059967332363) (lf 12550758563) (lf 12550758563)) (node (lf 1044953874296258696) (lf 8043744288718243676218) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 108203214782563847118798918) (lf 909831587729326092) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46731190509573) (lf 3375481) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499315) (lf 9150539909450900865052) (lf 1499315) (lf 1499315)) (node (lf 48933972254741) (lf 8412679184486756958292) (lf 48933972254741) (lf 48933972254741)) (node (lf 7315693613) (lf 8560181045397803286550) (lf 7315693613) (lf 7315693613))) (node (node (lf 51129505521685) (lf 109960491499560) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124077) (lf 1008923970718318632) (lf 4094124077) (lf 4094124077)) (node (lf 123709622493385) (lf 738665108095533064) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775456473) (lf 8560054952304818077732) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1089541) (lf 3244321) (lf 972885284000301124) (lf 1089541)) (node (lf 15369281699) (lf 1035933474257109003) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 9150449851752004452406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944728738600517664) (lf 8560262102494514708488) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 647215) (lf 3375445) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 6715389547731715719196) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832672909) (lf 8043681241621995257920) (lf 14832672909) (lf 14832672909)) (node (lf 135805726941383) (lf 792724797103849492) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14429708439) (lf 3359103) (lf 14429708439) (lf 14429708439)) (node (lf 1396146124410372118) (lf 837764092583575592) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 65426780905495) (lf 8412724221582542372950) (lf 65426780905495) (lf 65426780905495)) (node (lf 7315726385) (lf 7305703371390492999706) (lf 7315726385) (lf 7315726385))) (node (node (lf 6375612447) (lf 837764092583575563) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 12765570287955625000986) (lf 828744803935240200) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2097372) (lf 8191147093527231856678) (lf 2097372) (lf 2097372)))) (node (node (node (lf 1105927) (lf 3244331) (lf 972885284402954308) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 963886877550231636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 9150548930943806783542) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913024067) (lf 1044912086343385100) (lf 6913024067) (lf 6913024067))) (node (node (lf 7600842271574581133446) (lf 3490139) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 8264961085922410414108) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 8265123235300205346880) (lf 7449862223) (lf 7449862223)) (node (lf 7047274537) (lf 972886377069330452) (lf 7047274537) (lf 7047274537))) (node (node (lf 118759605141654) (lf 85764591550475) (lf 118759605141654) (lf 118759605141654)) (node (lf 135802505322647) (lf 1035927976698888232) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 675614718748180488) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 7305658338692754096160) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293663) (lf 1116987274916986924) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 7822284272944942678060) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241869909) (lf 7453205256490795139080) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 7969885243834116915238) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907717) (lf 3440955) (lf 8560262135479863541828) (lf 9731907717)) (node (lf 57727112224777) (lf 1117010363385823243) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 8412580091001303466042) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678058756990325784612) (lf 828753600296828940) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 11879456905) (lf 3539301) (lf 11879456905) (lf 11879456905)) (node (lf 3288703017) (lf 8265006121918684200988) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 8043744296414825070664) (lf 6107603027) (lf 6107603027)) (node (lf 136355080093924) (lf 7231916392896497319958) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 120409073901723) (lf 1026906483658555403) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 1035933474257109032) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 122058542325854) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 891817190561988640) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813469) (lf 1116992771199516683) (lf 15100813469) (lf 15100813469)) (node (lf 14161600707) (lf 8265096202707324796972) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 8191102041038283653128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 104465954111536) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 1071957878195994672) (lf 286725)) (node (lf 15100813457) (lf 954865384644313146) (lf 15100813457) (lf 15100813457)) (node (lf 55531042021443) (lf 8265105209906579554348) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376087639) (lf 855780695350837256) (lf 6376087639) (lf 6376087639))) (node (node (lf 221195) (lf 3375425) (lf 8781650087062056714310) (lf 221195)) (node (lf 10920940892388331913224) (lf 1117012563415990362) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107668906183) (lf 8043681238323460374586) (lf 128107668906183) (lf 128107668906183)) (node (lf 127558718603460) (lf 7453250294686092181516) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 7896107269240841109532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430150867) (lf 8265123239698251857992) (lf 14430150867) (lf 14430150867)) (node (lf 16040878283) (lf 104465953898518) (lf 16040878283) (lf 16040878283))) (node (node (lf 8043618171440365453450) (lf 94567060045864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11584825526706189451290) (lf 1008916274136809512) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900407449987481672) (lf 6051162634893771505672) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16712130743) (lf 7305793446681575456800) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1138823) (lf 3195163) (lf 8560289146082511536176) (lf 1138823)) (node (lf 15235080355) (lf 963875882433953856) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 8043618185729653817398) (lf 14295801989) (lf 14295801989)) (node (lf 1008928926440472734) (lf 972881982244192264) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 10537246853) (lf 3342663) (lf 10537246853) (lf 10537246853)) (node (lf 26941055131661) (lf 774704900767809564) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500754599946) (lf 8412697184591615311930) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608643271) (lf 8781559983183671934988) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 8265123215508996046876) (lf 12282388643) (lf 12282388643)) (node (lf 120960776315090) (lf 8486484175180238897236) (lf 120960776315090) (lf 120960776315090)) (node (lf 909359) (lf 6272613645666841002010) (lf 909359) (lf 909359))) (node (node (lf 121506840682651) (lf 119852807553035) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405495) (lf 1026940568519524392) (lf 106115691405495) (lf 106115691405495)) (node (lf 16711885013) (lf 882780298318872584) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315186392) (lf 104465954013220) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1044943977549987910) (lf 1409392645)) (node (lf 1026915284114751620) (lf 963880280480464968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118211393167559) (lf 8412616117599299239990) (lf 118211393167559) (lf 118211393167559)) (node (lf 141302345490593) (lf 738667307118788620) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (node (lf 96768634470564) (lf 8043555121041219354652) (lf 96768634470564) (lf 96768634470564)) (node (lf 14765555852) (lf 7896161332227578953792) (lf 14765555852) (lf 14765555852)) (node (lf 9076870068535266394278) (lf 891809487940616212) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12416458903) (lf 3506559) (lf 12416458903) (lf 12416458903)) (node (lf 101717107957927) (lf 981879282806915112) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 9150621006130030886998) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 999900282681540634) (lf 958547) (lf 958547))) (node (node (lf 10805829783) (lf 963864887317676076) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 8486322023603420708908) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245066955) (lf 5903651732698609958920) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018081) (lf 891813892429758502) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122439) (lf 3506477) (lf 1044943977952641094) (lf 1122439)) (node (lf 1035927981061849222) (lf 1117009264881107028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528713) (lf 8412724203990356328502) (lf 4899528713) (lf 4899528713)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603))) (node (node (lf 139277) (lf 3318163) (lf 139277) (lf 139277)) (node (lf 12819226795) (lf 7822257242551085383708) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 8486511185782886891584) (lf 16040714439) (lf 16040714439)) (node (lf 7047258153) (lf 6493974572352735019030) (lf 7047258153) (lf 7047258153))) (node (node (lf 50031738724379) (lf 837755296490422283) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 981886979388424232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 891789699885613068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991349) (lf 7305703374689027883040) (lf 991349) (lf 991349))) (node (node (lf 10625756967207516225564) (lf 900819985864507403) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 8486367059599694495788) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 828752500516749320) (lf 15101305051) (lf 15101305051)) (node (lf 3547567) (lf 8781623047872106397734) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 972881984928546864) (lf 155659)) (node (lf 1335331) (lf 1008908580172857402) (lf 1335331) (lf 1335331)) (node (lf 11953940565910847266820) (lf 8265123224305089069100) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6376054815) (lf 7969786148149640167432) (lf 6376054815) (lf 6376054815))) (node (node (lf 1269899) (lf 3506497) (lf 8781650096957661364312) (lf 1269899)) (node (lf 10994520702000933650442) (lf 1026943867054456843) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119310502109321) (lf 9150485882748046737466) (lf 119310502109321) (lf 119310502109321)) (node (lf 127558718357668) (lf 8560081960708442816524) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 8486403079600620503068) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698602707) (lf 8412724213885960978504) (lf 14698602707) (lf 14698602707)) (node (lf 15973761226) (lf 1071957876451164182) (lf 15973761226) (lf 15973761226))) (node (node (lf 18143888236557) (lf 100059182333963) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 963886874261880872) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 7231754255613330292744) (lf 14564384981) (lf 14564384981)) (node (lf 1117028512710705334) (lf 8560262115688654241824) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1204363) (lf 3375389) (lf 111063426596938) (lf 1204363)) (node (lf 1351717) (lf 981890277923356683) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 6510338141) (lf 8560172030501967134728) (lf 6510338141) (lf 6510338141))) (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 33538393350157) (lf 900805692213231644) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 8486511182484352008250) (lf 1663171) (lf 1663171)) (node (lf 131407277777063) (lf 792716001010696212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10256632915856606773254) (lf 3375485) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416606373) (lf 8412724189696705167388) (lf 12416606373) (lf 12416606373)) (node (lf 1761367) (lf 9150593983432754987092) (lf 1761367) (lf 1761367)) (node (lf 7449976937) (lf 828753601236353050) (lf 7449976937) (lf 7449976937))) (node (node (lf 120957017759898) (lf 125351036780555) (lf 120957017759898) (lf 120957017759898)) (node (lf 105015911309471) (lf 1035951066443415592) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711885001) (lf 999873890375335944) (lf 16711885001) (lf 16711885001)) (node (lf 1153058409375531192) (lf 7969885242734605287460) (lf 1153058409375531192) (lf 1153058409375531192)))) (node (node (node (lf 4630683653) (lf 3260711) (lf 999917876880851032) (lf 4630683653)) (node (lf 56628003282983) (lf 1008916274136809483) (lf 56628003282983) (lf 56628003282983)) (node (lf 7896134315035445444742) (lf 8265096208204882935862) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9445746397716005191840) (lf 101164465160204) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1695883) (lf 3227993) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 9150359765465805717532) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 8486457142587358347328) (lf 778319) (lf 778319)) (node (lf 9076870067985174806694) (lf 127555697704980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14564139159) (lf 105562176487435) (lf 14564139159) (lf 14564139159)) (node (lf 101717107859607) (lf 1116987273641295912) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 8486529214475047567450) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 1044939577490210842) (lf 974899) (lf 974899))) (node (node (lf 12819095707) (lf 1008900880973791243) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 7822257251347178405932) (lf 141300197744825) (lf 141300197744825)) (node (lf 999920078253867210) (lf 7305604282303086018568) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 1044936279760633894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3309873) (lf 1071975471321563224) (lf 1122313)) (node (lf 22542605918217) (lf 1008923973335646294) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028805) (lf 9150611981338590085174) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 8191048000041778364428) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 3440993) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 8412553052910864777244) (lf 16040583343) (lf 16040583343)) (node (lf 794703) (lf 9150620994035402981440) (lf 794703) (lf 794703)) (node (lf 8121032745) (lf 7305649325995941199894) (lf 8121032745) (lf 8121032745))) (node (node (lf 85232590957989897410068490) (lf 963856091224653852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 1116994970222805032) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 1044926380867649574) (lf 53332287348821) (lf 53332287348821)) (node (lf 991351) (lf 8781442900588476366880) (lf 991351) (lf 991351))) (node (node (lf 106113677910173) (lf 1008906381149601846) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 8043681230626878980140) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 8560081977201117233194) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 8560172052492199690288) (lf 548883)) (node (lf 3422871587) (lf 1116994971229945914) (lf 3422871587) (lf 3422871587)) (node (lf 15369543875) (lf 8412724198492798189612) (lf 15369543875) (lf 15369543875)) (node (lf 123710025195679) (lf 882806691161735176) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 1117015860944044043) (lf 11611234467) (lf 11611234467)) (node (lf 972888033719779464) (lf 8412670162993851039802) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273252903) (lf 999900281742016524) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161240211) (lf 3424627) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 8265096193911231774748) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 9150611991234194735176) (lf 14698569875) (lf 14698569875)) (node (lf 130857051963562) (lf 7305793441184017317910) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 33537051025429) (lf 105562176487464) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466155389082) (lf 1035944469373550632) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762043081) (lf 675614712372822024) (lf 136903762043081) (lf 136903762043081)) (node (lf 1693419988264583256) (lf 828753601907441700) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1597587) (lf 3522845) (lf 130854635896942) (lf 1597587)) (node (lf 10773348921001831055364) (lf 1026926274868150283) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687883331) (lf 8265006136212335362102) (lf 56630687883331) (lf 56630687883331)) (node (lf 6510338081) (lf 8560181037701221892104) (lf 6510338081) (lf 6510338081))) (node (node (lf 385035) (lf 3244369) (lf 385035) (lf 385035)) (node (lf 90673421238059478307651596) (lf 1008892084880736284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832722117) (lf 9150620990736868098106) (lf 14832722117) (lf 14832722117)) (node (lf 131407143526599) (lf 104464342319124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84023517546408279781031942) (lf 3473789) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1507492) (lf 9150611967044938924060) (lf 1507492) (lf 1507492)) (node (lf 47834326425623) (lf 8412697199984778100822) (lf 47834326425623) (lf 47834326425623)) (node (lf 7449944113) (lf 8191120065332397817882) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302559) (lf 136348502523944) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 1117019159478976552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909905947) (lf 6051207670890045292552) (lf 52232909905947) (lf 52232909905947)) (node (lf 761917) (lf 855780697364103206) (lf 761917) (lf 761917)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 1071978769453793374) (lf 11074117765)) (node (lf 56628540203047) (lf 1035937874786959432) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 8265105215404137693238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 909804095509004300) (lf 1859683) (lf 1859683))) (node (node (lf 1433759) (lf 3391835) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 7822239228152575868956) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 8412679173491640680512) (lf 7449731147) (lf 7449731147)) (node (lf 57731273498665) (lf 127556100358164) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14564139145) (lf 126452897726475) (lf 14564139145) (lf 14564139145)) (node (lf 100617327796375) (lf 981884780365135912) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 9150612004428334268512) (lf 118211661586583) (lf 118211661586583)) (node (lf 13651122103079349665842) (lf 7305649331493499338784) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14966841503) (lf 1116987273641295879) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 8412553061706957799468) (lf 106115288670369) (lf 106115288670369)) (node (lf 999919527894007962) (lf 828750301493461000) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 1071961176059789350) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605864921497911300) (lf 3522871) (lf 8191246189211708604484) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 1035945568885194763) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047159881) (lf 7896071256936496496698) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 8781370831999322030092) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715085) (lf 3391845) (lf 10805715085) (lf 10805715085)) (node (lf 3288719401) (lf 7822284264148849655836) (lf 3288719401) (lf 3288719401)) (node (lf 1513262256589701136) (lf 8412670170690432434248) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 136904835915977) (lf 7453250300183650320406) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 120407060603027) (lf 1008892087498440732) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581241) (lf 981890277923356712) (lf 1581241) (lf 1581241)) (node (lf 66526963769431) (lf 1044931878425788464) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 999900283084193824) (lf 974951) (lf 974951))) (node (node (lf 123708011454623) (lf 1026920779927552054) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 9150485875051465343020) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 7453376411968333201450) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 8781541988576371720240) (lf 1138821)) (node (lf 12013838499) (lf 900825487919087680) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 9150611975841031946284) (lf 13490495621) (lf 13490495621)) (node (lf 1008928926708973774) (lf 999900281473581064) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 95118293082253) (lf 3211591) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1117018061242564708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874296242312) (lf 8265105217603160948794) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 108203214782563847118798886) (lf 972881982512627724) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1243008891726479364) (lf 3408249) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1532083) (lf 8043744272225569259548) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632900) (lf 8486466160781729382484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 8781541974282720559126) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663781805736280084) (lf 116557292929064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 1026938369496236072) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930389) (lf 747672307484491784) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775325369) (lf 828759099465662500) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 872488965) (lf 3277089) (lf 999906881764573252) (lf 872488965)) (node (lf 11611185285) (lf 1116998269764829248) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 7822320307239519846454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212121) (lf 8560289124092278980616) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 81605370723245044590002182) (lf 3391829) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 6862963500321660567580) (lf 97318390292621) (lf 97318390292621)) (node (lf 14765605060) (lf 8265042170506912530496) (lf 14765605060) (lf 14765605060)) (node (lf 135805726941351) (lf 101166210138132) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14429905047) (lf 3383707) (lf 14429905047) (lf 14429905047)) (node (lf 1396180759362289702) (lf 864785690750451752) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 103367511432038939215151174) (lf 8486511197877514797142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 892977) (lf 8191147086930162090010) (lf 892977) (lf 892977))) (node (node (lf 2080595991) (lf 864785690750451723) (lf 2080595991) (lf 2080595991)) (node (lf 35738221944865) (lf 7896026213243641315372) (lf 35738221944865) (lf 35738221944865)) (node (lf 12765570287955624935450) (lf 7231799291609604079624) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 210014640652382) (lf 8560081975002093977638) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 73735) (lf 3309867) (lf 1044942878441013316) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1008922873824018516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 8265123229802647207990) (lf 57729259987013) (lf 57729259987013)) (node (lf 6913024035) (lf 1071933684510261260) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187857) (lf 3539291) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8412535038512355262492) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 66527500754985) (lf 1044943972181000212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 118759605059720) (lf 85771235426332) (lf 118759605059720) (lf 118759605059720)) (node (lf 135801968320663) (lf 1116992771199516712) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 891787500862357512) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859795) (lf 8781397864592202580000) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293661) (lf 837769590141796363) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194036617376) (lf 7896071249239915102252) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6241869853) (lf 8191075019440519381000) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 8191246172719034187814) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13490069641) (lf 3473723) (lf 8191327255104513048646) (lf 13490069641)) (node (lf 57727649128457) (lf 1008926172358901850) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 8486367067296275890234) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 107598678076773038304034852) (lf 7305658327697637818380) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 11879587985) (lf 3359079) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 8412580074508629049372) (lf 4362477613) (lf 4362477613)) (node (lf 5704933443) (lf 8265105225299742343240) (lf 5704933443) (lf 5704933443)) (node (lf 128108541542600) (lf 7305703369191469744150) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 120409073868947) (lf 1035913685262712860) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 1116998268757737512) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 630578715964833800) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798647) (lf 972881983854805024) (lf 7986798647) (lf 7986798647))) (node (node (lf 106113677893777) (lf 1116992772475125814) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 8412670155297269645356) (lf 15235342531) (lf 15235342531)) (node (lf 6510338139) (lf 8560036922513145774088) (lf 6510338139) (lf 6510338139)) (node (lf 3293453) (lf 891813893100847152) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3260687) (lf 882809992380973104) (lf 548869)) (node (lf 15101075617) (lf 954865381221548043) (lf 15101075617) (lf 15101075617)) (node (lf 55531042054213) (lf 8412679162496524402732) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087631) (lf 7231916385199915925512) (lf 6376087631) (lf 6376087631))) (node (node (lf 352267) (lf 3408193) (lf 8781695123058330501190) (lf 352267)) (node (lf 1400875) (lf 1117012562409111563) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 8265042167208377647162) (lf 119310502125705) (lf 119310502125705)) (node (lf 127558718603428) (lf 8560054939110678544396) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 3422724115) (lf 3408241) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 8043681221830785957916) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 8412697192288196706376) (lf 14698586323) (lf 14698586323)) (node (lf 16040878251) (lf 891813891356016662) (lf 16040878251) (lf 16040878251))) (node (node (lf 8043618172539877081226) (lf 94560953106443) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 1026930672914726952) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622509781) (lf 6124949611188743929864) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 7969876233336327274528) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1204359) (lf 3244315) (lf 8781695110963702595632) (lf 1204359)) (node (lf 12013887651) (lf 963875879145439243) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 8264979114614571089974) (lf 15369543813) (lf 15369543813)) (node (lf 1004422578034032798) (lf 1044939576282251272) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 11610988677) (lf 3490121) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 819740897712603164) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 8486484160886587736122) (lf 14698537163) (lf 14698537163)) (node (lf 128108608643239) (lf 8560262104693537964044) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 47830836371475) (lf 3539321) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 8412697168098940895260) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 9150566961834990714964) (lf 118761551708356) (lf 118761551708356)) (node (lf 16040911055) (lf 855771900465643546) (lf 16040911055) (lf 16040911055))) (node (node (lf 121506572230797) (lf 123154362794024) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 1035947767908483112) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930377) (lf 891787497707831304) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315186360) (lf 891813892295540772) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 1071965575314260038) (lf 2483134469)) (node (lf 1368103) (lf 963880280748900424) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 8486403093894271664182) (lf 127007486189767) (lf 127007486189767)) (node (lf 141302345441441) (lf 747674506507747340) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 96768634470540) (lf 8264916049926136627228) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 8043735284817523802176) (lf 1695823) (lf 1695823)) (node (lf 8781695141208057757862) (lf 12752191508) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14563942551) (lf 3539327) (lf 14563942551) (lf 14563942551)) (node (lf 105015777091751) (lf 1008900880973791272) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 8412724223781565628506) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 1044936278955327514) (lf 958515) (lf 958515))) (node (node (lf 12819112095) (lf 963864884028997643) (lf 12819112095) (lf 12819112095)) (node (lf 1441187618913386528) (lf 9150404810258172526636) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245066907) (lf 6125012661583527231496) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018049) (lf 909828290939273254) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1237127) (lf 3522861) (lf 1071965575716913222) (lf 1237127)) (node (lf 1035927981531652230) (lf 1117009263874179083) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 8486511180285328752694) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892579) (lf 855768600991186956) (lf 1892579) (lf 1892579))) (node (node (lf 2214731785) (lf 3342687) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 7896044218846057807900) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 66527500738601) (lf 828750302432985110) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 50031738740763) (lf 864776894657298443) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 1008908577555300392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 101165808132128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958565) (lf 7969786161343779700768) (lf 958565) (lf 958565))) (node (node (lf 10625756967207516225552) (lf 954863185621057590) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 9150449846254446313516) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 855774098280972296) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 8560289140584953397286) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 1044939578966605872) (lf 286731)) (node (lf 2617548835) (lf 1008908580441292858) (lf 2617548835) (lf 2617548835)) (node (lf 13490495683) (lf 8412697176895033917484) (lf 13490495683) (lf 13490495683)) (node (lf 105784551419033653416149022) (lf 8191147077034557440008) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1400971) (lf 3522881) (lf 8781695132953935151192) (lf 1400971)) (node (lf 102816082665643) (lf 1035951068658057312) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 7896161328929044070458) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 8781442889593360089100) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 9150485866255372320796) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 8486511190180933402696) (lf 14430134467) (lf 14430134467)) (node (lf 15973761194) (lf 972881983183716374) (lf 15973761194) (lf 15973761194))) (node (node (lf 33537319477275) (lf 102263641554984) (lf 33537319477275) (lf 33537319477275)) (node (lf 102816351084699) (lf 981901273039798312) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509769) (lf 7305541231908302716936) (lf 123709622509769) (lf 123709622509769)) (node (lf 2039929) (lf 8781623044573571514400) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3391773) (lf 118760007991384) (lf 1335435)) (node (lf 55528357437477) (lf 1008911878707740736) (lf 55528357437477) (lf 55528357437477)) (node (lf 47833655337027) (lf 7822284278442500816950) (lf 47833655337027) (lf 47833655337027)) (node (lf 53332690051105) (lf 7453376393276635529224) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (node (lf 90671650296583557193433100) (lf 954848888546983964) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1794251) (lf 9150593969139103825978) (lf 1794251) (lf 1794251)) (node (lf 135805324288199) (lf 891795194289242132) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10256777031044682629126) (lf 3391869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12349489316) (lf 8486511165991677591580) (lf 12349489316) (lf 12349489316)) (node (lf 52232775721031) (lf 8486529211176512684116) (lf 52232775721031) (lf 52232775721031)) (node (lf 909421) (lf 7305658335394219212826) (lf 909421) (lf 909421))) (node (node (lf 990879889489084556) (lf 125353654517800) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7084410014100092207262) (lf 1117015860944044072) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9150593986187843240136) (lf 1044909887320129544) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 958525) (lf 828755801064947750) (lf 958525) (lf 958525)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 1044953873154637912) (lf 9463472261)) (node (lf 56628540153895) (lf 1026930675263766600) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 8412670160794827784246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153045214564941984) (lf 104463000043532) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1302663) (lf 3277145) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 6863008536317934354460) (lf 3288719403) (lf 3288719403)) (node (lf 909391) (lf 9150539929242110165056) (lf 909391) (lf 909391)) (node (lf 1908841) (lf 130854232637460) (lf 1908841) (lf 1908841))) (node (node (lf 12416458889) (lf 109960223064075) (lf 12416458889) (lf 12416458889)) (node (lf 135802102669479) (lf 864791188308672552) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 9150612001129799385178) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 7305793443383040573466) (lf 811091) (lf 811091))) (node (node (lf 14966579355) (lf 1026915279751708683) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 7896044227642150830124) (lf 106115691323553) (lf 106115691323553)) (node (lf 999920078253867162) (lf 6051252706886319079432) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 1071957877524906022) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 1044957172092174430) (lf 40134926016521)) (node (lf 57727112241189) (lf 1008923970718318603) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899512329) (lf 9150620988537844842550) (lf 4899512329) (lf 4899512329)) (node (lf 1859747) (lf 6493974566855176880140) (lf 1859747) (lf 1859747))) (node (node (lf 270353) (lf 3490145) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 8486340029205837201436) (lf 1450033) (lf 1450033)) (node (lf 794697) (lf 7896161336625625464904) (lf 794697) (lf 794697)) (node (lf 7047028777) (lf 6494001593950499291158) (lf 7047028777) (lf 7047028777))) (node (node (lf 102815008792731) (lf 981870489734168604) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526455) (lf 900825483422728232) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 101166881873968) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147495) (lf 104465953980448) (lf 8121147495) (lf 8121147495))) (node (node (lf 123705863954589) (lf 1008906378532012043) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 8265042159511796252716) (lf 6644359235) (lf 6644359235)) (node (lf 1843421) (lf 828753600028393480) (lf 1843421) (lf 1843421)) (node (lf 3260681) (lf 104465954062378) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3162391) (lf 7969885249331675054128) (lf 548899)) (node (lf 6644097059) (lf 1116994970222805003) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 8486511174787770613804) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025162911) (lf 891813890416492552) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 9887580933094851559428) (lf 3227973) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550774955) (lf 1035953265466703883) (lf 12550774955) (lf 12550774955)) (node (lf 1044945627757707400) (lf 8486457139288823463994) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61029808365639) (lf 1044936278015803404) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 945853788618670227) (lf 3506547) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466419) (lf 8412670146501176623132) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9150620998433449492552) (lf 1744981) (lf 1744981)) (node (lf 893029) (lf 7453376400973216923670) (lf 893029) (lf 893029))) (node (node (lf 18143888187405) (lf 105557411561483) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816283967642) (lf 1117009263874179112) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564384969) (lf 693629111150739464) (lf 14564384969) (lf 14564384969)) (node (lf 1693419988130267224) (lf 7305658340891777351716) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 1597603) (lf 3178785) (lf 891820490707484740) (lf 1597603)) (node (lf 11611185315) (lf 1026926277485690944) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 8412580088802280210486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332555800609) (lf 8191264170624869285896) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 385055) (lf 3260753) (lf 385055) (lf 385055)) (node (lf 90673421238057828838834188) (lf 1026906483658653724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13624713357) (lf 7822320312737077985344) (lf 13624713357) (lf 13624713357)) (node (lf 131407143526567) (lf 999887084514967572) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12282159251) (lf 3506557) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 9150620974244193681436) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 8486484176279750525014) (lf 52232641372183) (lf 52232641372183)) (node (lf 909361) (lf 8781415875692177211418) (lf 909361) (lf 909361))) (node (node (lf 2214846491) (lf 136347495235595) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 7084369473998944649260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (node (lf 1711431637323710524) (lf 7305703377987562766374) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 1071984267011932264) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 1117002667811340360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 8412679167994082541622) (lf 1646665) (lf 1646665)) (node (lf 6913040483) (lf 972854491231715340) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695903) (lf 3440987) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 7896026204447548293148) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 8486466149786613104704) (lf 6375989319) (lf 6375989319)) (node (lf 8121032807) (lf 891820483057057812) (lf 8121032807) (lf 8121032807))) (node (node (lf 101165808402568) (lf 136348502523915) (lf 101165808402568) (lf 101165808402568)) (node (lf 105015642742935) (lf 1008906378532012072) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 9150621011627589025888) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023651) (lf 6494001599448057430048) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 1116987274648551468) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 9150422824656682041388) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810525) (lf 7231844327605877866504) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152082650513412) (lf 3359035) (lf 8560181070686570725444) (lf 9740205152082650513412)) (node (lf 26940786647049) (lf 1035945571368353878) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973286921) (lf 8043645209526441345082) (lf 5973286921) (lf 5973286921)) (node (lf 107598678076773038304280644) (lf 855774098549407756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879456909) (lf 3424613) (lf 11879456909) (lf 11879456909)) (node (lf 4362477615) (lf 7896071240443822080028) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 8486457146985404858440) (lf 1728595) (lf 1728595)) (node (lf 136904835899593) (lf 828759098526138390) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 120409073885339) (lf 1008892084880637963) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 1008911876090232872) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 12752191605) (lf 66526426882121) (lf 66526426882121)) (node (lf 974935) (lf 1044936279357980704) (lf 974935) (lf 974935))) (node (node (lf 10805813393) (lf 1035927978913873974) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 7896161321232462676012) (lf 15235326147) (lf 15235326147)) (node (lf 1810589) (lf 7453232278088559411208) (lf 1810589) (lf 1810589)) (node (lf 3195149) (lf 7969903260431649685546) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 8191327243009885143088) (lf 1204357)) (node (lf 15235063971) (lf 954868683179196480) (lf 15235063971) (lf 15235063971)) (node (lf 125908377215173) (lf 9150620983040286703660) (lf 125908377215173) (lf 125908377215173)) (node (lf 8265145767599913156766) (lf 1044936277747367944) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10537279629) (lf 3227975) (lf 10537279629) (lf 10537279629)) (node (lf 1417261) (lf 1117019160485757030) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8486466146488078221370) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 999903580276899852) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10182981046450943836164) (lf 3424633) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466531) (lf 8265105201110486532124) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400632852) (lf 9150548947436481200212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 909415) (lf 8560262110191096102934) (lf 909415) (lf 909415))) (node (node (lf 85837127663781805736280076) (lf 116553870016523) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 1035945568885194792) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 792708304429285384) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185305) (lf 855780697229885476) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1409359877) (lf 3326241) (lf 1044942878038360132) (lf 1409359877)) (node (lf 15369347237) (lf 1116998268757737483) (lf 15369347237) (lf 15369347237)) (node (lf 113812943986883) (lf 7896107283534492270646) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025212065) (lf 675616911396077580) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1187979) (lf 3424597) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 7084324429206577840156) (lf 95119232770189) (lf 95119232770189)) (node (lf 13557596300) (lf 8412616123096857378880) (lf 13557596300) (lf 13557596300)) (node (lf 131407143297191) (lf 891803990382395412) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396180759362289686) (lf 900814488306286632) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 103367511432038939215151126) (lf 9150593984532266614870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 860209) (lf 104465953931290) (lf 860209) (lf 860209))) (node (node (lf 6375596059) (lf 900814492534374444) (lf 6375596059) (lf 6375596059)) (node (lf 175926223011888) (lf 8043600165833586163756) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765561280206010400794) (lf 7305586267904576503816) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 25636552814) (lf 8781442903887011250214) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 188423) (lf 3375405) (lf 909835989131280454) (lf 188423)) (node (lf 127005875298467) (lf 1026937272333533268) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 8412697182392592056374) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023779) (lf 828744804203675660) (lf 15504023779) (lf 15504023779))) (node (node (lf 1140957193) (lf 3211615) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 9150404801462079504412) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 8486484164185122619456) (lf 14966972619) (lf 14966972619)) (node (lf 57731273269289) (lf 828747003898052630) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 972878685320429704) (lf 774704900767711243) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 7010591510958326464662) (lf 864793387331960872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 909801899371872264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 7305676353091263610912) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293649) (lf 864791188308672523) (lf 53330676293649) (lf 53330676293649)) (node (lf 1153027620231119024) (lf 8043645201829859950636) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321749) (lf 8560009900915381501960) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 3506491) (lf 8560262136579375169606) (lf 900799099506311300)) (node (lf 10920940892388331929636) (lf 1008926169741606923) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119310502125765) (lf 9150449853951027707962) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474425541) (lf 7453232280287582666764) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 792721505079361672) (lf 3424615) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362477609) (lf 8486367050803601473564) (lf 4362477609) (lf 4362477609)) (node (lf 6107619411) (lf 8412679177889687191624) (lf 6107619411) (lf 6107619411)) (node (lf 1117020816129425608) (lf 7969786155846221561878) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6862900449933387776138) (lf 1035913683047514123) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414163272303001642) (lf 954873077803057192) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 66526963769417) (lf 5534653800828964536328) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986667575) (lf 999903581619077152) (lf 7986667575) (lf 7986667575))) (node (node (lf 123705863938193) (lf 864793387331960843) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 8486457131592242069548) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001999) (lf 7231889363602151653384) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326221) (lf 972878686393663536) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p41595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf404c521b899201741f6921aa43b017490dc4650871486605e88050fda01d2405c80b0179485e02e812ea42b1fb445a52138fb610ea908c4150d15483e40080bca2e345c412c49139262244c3aa520d80ba09b4020807090d71fb4435520ba2d601e28d0c0e704e20b44427517f86d60d8a8b1c0d5019e458a472c3bb0625213e02e91a111ca213c12b8013000a45fa8d0c05d0fe2207c8d0519ba336096a8c1c0bd2306079a904c0c301aa0c4a903c29f0615462e00c80bd23161f4242ec8e510b9225e48c8896914b220c452520587920c4a423c8470179480e40180bca1af02f427a90d710014806407811ca32708648c951ff80ba037c04a807323fb1fb43fc51fb8bb213fc2fd85baa3af01a48eb51f9839a47de16f83b48513021c14451f5a3a647ce13f91f190aa248a8e9c76523a547be1cf82f9078d47b61cc83bea3d724fc43cc93110f147a640d883aa3cf22e444187fea3cb217447287fca3c703dc160830aa347022c07b82c12345478648f8888a3bf08b419951dd85ba09828edc79323b31edc48e8931125d21564868854a3af0b748b151d5a22e18ea8e9c76d0f2547461ba832ea39f24fc46ac93111a9456617f83be90ef471443b893d22b1247e490891e9013202405e51cd918e23c44a248bd926222f28a2c3bf228a21da8e5c7770c021f028e4c1cd0771471e36990c6a38b0c641c0480f901e24ac3f547df81e61f7a42cc28b017a462c42c48579252215a8e1c7030d894706109869904b9212e48c884aa37f20ec3f6c9190fd946d60308271236946f602f80bd233a04d28ddc0f1017946e649e8876a36f035c1dc51b5807e01c23fbc92b0fed432e3aa87b7219624428d9c7c112771edc865893a8fcf1f9c49d87c0a36342b447951a380aa02aa424c08700c2084c8d1828b109246be4958858a337466c425519980c2468a423c80112521fd23efc08b009e02aa3edc8a5017a1f7c40547cf908e213c3e787db0fd2228c8cc51ad900a02f28ccd19900e946ae1f380bd087220148d4c919113d469e42788e51145469626f8626a347084c12c51a180e2000c096519fa33a02f23ecc7d90179206e48c881aa33b206c8cdc91910091f663ec880690db1f6c4365199800e10e240bc929102d1f4e02f87d2a32f017c02080e7232b01c48b5c0bd22d61fa28c9c2e900d20d1c1304829920620a240ec51b1a311f663ec881d025945ee8bd8846a32306f4096518f9252211a412c92b1049226e494889aa31b02f4412918b9256200a8c4c3cf0769461e3e79185906e078a8c1d16b106d060e04681828faf0ee416f83e28fa7042c05e8801100620143e787d30fae20dc412881b03c605ac2fd812ea3032074481884ca2ff04b4038917d902e45ee49487e8a2f3078408e9177907245d6495880ea2e71f6c4275171909e02f43ed8808a2df1fe43eb88110239061e0468186a2db084c12b4187821a061a434c305017a21a48b5c929100145a60619167818a0ee28b2c06905d2458e10c826092171d043f1c7e3121545863b687bf215e1e42859c08d030d0ece3b690b287630ecc06a83b0a2bf106443ac5f30a451f963f28874a2bb088c1128762a2b71bd43d25159910a0f028abc13d06c9455604f84c4833b05940ce51538eda1f028a8c1f703651f8648f87e111120efa8a7c31b066145360ea913d0769452e3c2836d0f510dc63c287c706e21ea28a4c88d0781451e10f8038a28b1f9c44251438c761da427c88ed117e147a8a0c21b00aa091289fc7790f8121be49e886ea27b0364312513b83aa0eda89cc31d226f0de419851358a0a1634899c5f50a4944c6286858d0bce1492897c375066144b618e83308f2b1d943ca512b8bd21eea894c7830b32449e3e3912586ee1ea248ac9150ea922fe49088bea247044c3b1512191b623c443f48d3927a234a88fc7e110e60cfa461c93d118544762fb809f03fe06ba88dc2e5053944662f484af0979445e48f892111d944563bc833ca2271da42b784f90a3944462ac8551022d443e88584631c611eb63e287aca21b1f14381510b88ea118471a510980d6113c3c3844ca20f2284882c9031039440e03584dd2203113c87fc6a50d5e1d8a87ec31d065d43ee0e48622a1f303340698038a1ef1d9c33e90f58f6e23dc4908932843f087410f87628ac31e1c2b0806b09ba113a879c06b09ba1132878c7830c3943be27380daa1db17bc26050eb8392187a874c7c70f59439e3c087aaa1cb17bc26250e38182033c10550e18626437e06a820aa1bb1c0c37e87810ec5436e03280fb00fd4366032848f00fd435e49488b08c430b8439545678ace1d642b0461d8c42035c30e50d58f6e0efc4978931110d434e121823b007143462a9854102b5433e2fb87baa19b1edc46990cb927a24b2864c2210539431e3b287930cf2431648e88f5926223d2861c2b121831edc431890d126942fe2f787baa17b02943dc81ff036542ee3b08330a1731afc84d50b78bb216ea85ac7650eda1b2436686cf0e3a42ce3c990b18f7e42be48d90ad927a24ea855c7c506e642a62d587a8a14f04540c050a58eba1d6436486c305d60982851c7650ee61e52850c5090a1600e284fc319213b0e641bf509b84420b8c13450998bb217ec84bc4ff0b71425684a8c3f0afe315284ac5750aee310a849c2fd0e320ac23c8c7650f21) (q (ReplayFast.packedGroup 6 0x4bce0cb8094a5e3199c38652ef8be206ca976c04308be10e4752d23500e53a8e75286991d454bae30c850d0b994ba60e5810d02fd4b9e2e390a6a5cb031c33392708ca316a4325c6510f72192a971c095252a078a86cc113063a05fa32dc0fb09fb014c86c42a384e20b54109805d010e00fc92c81030fd21fac3e6918f10ae45d48b6919905160a343be83390cb60a8c1c0812110f613f448052e18a1a179430885cca5bf05042a58160a5bb091418f8330a51b0fc42ac928ca3cb0b5410991e4a5b705fc0c181150b994b66028849100fd4b5e0ea8624a4b719bc92d46bb8d6a1aec3b152d58b62189a969c08b03614b462fa87ba87fb0ff41fd8762a59f45ec12c52cd87b61eea965c3d70f754b2616f80fd079e0c2a963c4fb0b714b162fd81e2a587083c906917b04ad4b0618d832ea57f0df41dc52bd8902113a95dc4cd11514ae603381d101b54ade1e4830aa56b00f423792aca5670f241d75185902e4612958c6610d094abe170830ea493019c92452ada51201ca955c2d723594aa62f987baa54f0cdc1db52a5876a0edc1918396a5470ea406d52a18e261d7c198529f83aa43ba94ec72b2537199c38945898b1214148af529987ce10da94bc1e3012e4a563fb8838a5270fdc215529189ce49c2877c2ed21dd4a3e3308712a303199c364425ba302096a90ad21509e94a36271844ca5171fe404b5277825a49dc08e52898fd61fdc04b5287866e0eba942c5f30a494a0e31c81e2a5031204226527f825e460412e527da37224b293dc47700f149e60979277902e203209ac537026949d64549184a4e7146c08f527185da1caa937c3f108a949b618e83968ffb21743fe891482d30df40b4526b8fda01d2934c4e507e2113a933c3e70871499644787b6a4c7139406d52618e2e23c2926c5f7035948f61f88481085548ee341842aa467231c3aa5227821606dc3fc87f50ff6206c411883d025a05a40f08337243f0df41dd83aea43b45bc04a52178fda01e28f2c09523ca0a2a907c7b723ff223c1e043f787ee0fd43b151c1837e22a28d3c07122fa46428d0c2ed076d466e244924086cf1c6415b435f86be1d6c1b35197a34e10e23e9c1bf0fa545c6041923aa21f01848b8510b80c2466a880c06b2201440e26892328f9f018c3e750e18372465a2b0c5610ac5424e1fc9102927b03ac913493980c6470249bc08323fd24d6367910e926303f4870492f83724932495c06b247924a60dc9216924306e48d049198996487248ac083243d212616a8848921b11dc885407580ba01d2038c05d00e101de02e807680e70174039407980ba01e233dc7670cf505a6042816884af018412b409981060262145c087051505ae042816a82db02140b6443980c610e204ac0830129128604484a0886f018c21b443d80c610f221dc06308750976030825c84b3018412c425b80c2096a09ac05f026904be02f812e8263017c098413380be04ca096c05f0259128e04484a2812f020c04b451f8ed2147a146c0870519129604484a48f271d943c947978eca1e5a28ec7690a39240e1cf90928cfb1d9c33e46778ece19da33cc7670cf12406490891491ff248447f48c592422312439c92110e5214e490885291ef248447b48f1926224ba430c93110c120be498882e8fab24643ea48cd92322332422c9191089204648c8810915324a490747cd92521f32448c9291151223e448888e9103224444048679122219a41ac891106923be47888ee91b723c446d48c791e2231a460c8f11181229e47888a6906723c441948fd921a240247cc90d11f11f7649e87dc91cf24f447e48839106239a468c88311a122e644188b89133220c44c48e39206238a467c903119d20f6481883c8fa324ac3e8489592562252421c92b10851ede49c87b6926724dc3db492f925e1eda496c92d0f6d245e49a87b6922324cc3db4755922e1d523eec9110ea900663ee80188fab1f5400c47d18fa200623e6c7cd003145b6030916ca323042c02f9190a3bb01a48ee511b811e446a92fc05921b142e603490b884c301a4130426980d209a2132c06904c9098e034826284cf01a4133429d811e0a72864c08f2191113e035844e8283019c0a040ab811602aa03fc06500fd429e04690a6830302340c0417f811a05fa0c2c08d03091146035845088a701ac229444d80d61132879c3f921e5436e02890daa13701a484d525d9076078292dc66d007148063e587baa36b00fc07492012369218e4868862a4b303a48da52578b2a1e0c3d252558f9242fa22ac06b08a9494e311862524a314342e9524f8f720f7a8ddcc0d230f180460148af910622ba411c929104520060768089237618e48c38800a49b040c096524b8c7213d2924c1c501b5491e10c8244a48b04ec2b2524388921592920c06500a201fa403c62903cd02f640380bca37713248dd523f8b52194a91ec48900fd48ee4238098a4730b841895237823a204e4818812a46b226c3f4523380ba02243ed921a900702f44558802a3d347a40f352318eca0eca8cdd19b017945b616a916ca45f2274455c92b115548b602e80bd100224a43f48075000a45c28cec05d2459227e05e919d025d201605e8801100a24a448c87e9113e48b60398007086d48ae45884f4a45301a416e80daa44f11bc27a5225a37e079a911c93f0f7948860638312a43f) (ReplayFast.packedGroup 6 0x2a0e38f8fce94c7239c4794a538f6a15b451dc601239618ec4778944942716ac2f8864c93a71f1c3dd497f8bda4c3a4aac5ed0a45231e28685ce917f255455089d3147622fc3e288c726762a42463ca13118e23044aa8aa1152e2a442d285ad0b32294c53148bf93a6236c4198a13117e25fc0428083033e075c541933b15224c84329533b90664e4a541ca1313a6021404488db152e2a4499e912b15052a5e4aa85ab1541274e50989d314c61da454b8a3b12652a5e9c2939d0e2e4cec54b539d92aa2a8437b93a6a72722fc4bf895515424e4c53ac75b226d294e5298a750c0213e49ce911293a7255455085a513a617cc9d193a78e2e2a5a4e9ca13147624cc432887f13a5284e45f897f12aa2a842f185e10bba298c5488a830b3a141c8af938493a728ec0428083010e1d9c3a38a97070a284c18e8333045a08fc15b89d2947722fc4bf895515420e841ce8a3b14260ddc89653898be24e1a45fc8bf152217c49c448bfa70a255455088bf152e4e9637b933b8cc226ce20d8684917f17dc38b88bf14c61da4044808513662a0c2ec933d11a62554550892d0f761f1c51d83992272284a45fc8bf0bea4cea9d1d38512aa2a8420f86f72743148c3ae8684a73f1064295539d8ad6255455087770a7a11642d68a52917f26cc5418955154222fc2d58a90917f15ac4aa8aa1010a02242ec85fd267a235c45f88c50b4a16b42cc8a6314a629d427d91130eee116429e539b8a0e457a9ccc2e5076d4e5e2838522a6cb162c9a949b392aa2a844d993651522177c53185a526a54d962f59388936717ac4aa8aa1010a021c3dd87c726ca28ec0d881b302ee075c5098399070621e444389b307854d962f593650152274a9b5c39907054d964aa8aa10f8e28ec3e28a910106021c38c936b05fa0ad442f886711a61edc3b38769152e4d94531539589ce1caa9c9c95515424c4c8938a3aa7230fe422749b385fe26ca9c2ca53270a13bc548538f8cc21a1a9c2d38514a54e363af868aa71723044995385a70a4e264aa8aa1270f1f143dd538589de17bc548538386f21ea299dd35315061494282933b14ea236c3bb8605270325143e0537f8bfa4df62ec863aa6a7179c2838524a65f12bc9704955a65e24748e9895526a62a5a99fc17724d94cbe46a808501124cbc2eb9321152217a499f532f91aa4cbc548937d14c64cec294841909de294a9bec955152e1b8438b88d5010a02242ef857b26162a0c9bdd35526f322f447a86770e9e1472997c955152e1b8438b88d511ea0214044932f14c64cec29485250806161c33b8a750caa1d3c2e08a83095e1c4c38685cd05ce184c395533b810a022427b85070a0a2a0c53a85c18c0a1702997c8d5010a02249858a83095e4d544aa8a970dc21db404488d5010a4c2c54192e114ea15c43c8891b215a1c5c47a86770caa4cae38693258e3a1efa4aad325123a246c4308879117a2354856932b15224c844aa932f15064cec531935909ee143453a85710a3a4d562019118a6774cec9aa532f810a022498585bf14c613dc9aa4955a64225543dd531d8a0e14a24aac7b5010a021c3e48a3b26f2274c4aa8383142525564aa8081010a020c043932f052e25fc94785dd26394de63d887b50106021c991536d847e0cca995d36d08060224992891d11aa02149b28a6326162a0c2f4932b26d6274c9b9897f073a284c9bbc23f26eb0c741995373815213129b5c39f07460e6c51d897f14260c740bb8331035a0f2c1c9532ba64a247446a936514c6177c3b288f126561c644e9532b81124c9448e88d5010a4d94531930b150617a42ef88bd10f220bc043937312fe02a49b5932b14261d4c1c25373a62628ec9b8c23f26df0dd419a536d81124c9448e88d5010a4d94531930b1506177c2bd891b215a22f428e84f726b14dae2f480a926d305dc0d853598bd21db433084af0b9a4d643865367847e1a1a9b2c08501124d9499d933d1506179c9aa53658bae1764541850726ab108c2945325a64a294c3b69355152215fc3ca5363827a1e2c2b443638f160d8a992c76d264a4d54548876d0f2a15ec2ba8a6314ea107c9b0c5050a4d4d7e20f852aa6bb1f24324535b8dda474a9acc71d0bf21ef29abc5050a494d562f793330ad64d54529857d14c6108c295535588364ac436791d2a6a71b9c4d9535188461a2a9a7c297072d4d3649f87c0a697198438653498bd212bc2e653478bd64d160bb85cea687107c34253418cca00e299fca83267b17f42de533b810a022427b85070b7e2a0a99cc57b266f1db43ca93358eda1f9e3f3891aa6671db43ca533185ca0ed2997c66101520a5c38982c91cca12b4120823902e600e2996c4030ced4c4e2f09312a65715ec28e840309894ca628385cca617176c9855327a3c20f020ffc1ff03de036a992c56b0f294c8e17e82b4a643021404485d70bca17b4541930b14c54c7e14b870ea63b12bc541531ba3b21e4298cc29707214c5e14b9315863a0e42989c08501060e840ee819ea623247c3ca530f8f921eea986c319070d4c2e27d85bea3930b941c691c8a613018445191a922e646b40078258a60f022c982c0f501b54c0e2f485d2a6030fc423f844ca52b078494a8094a5ff1fdc44e52fd88724bee91a8074a5f3138c0e1855125ce171c0ff861ea5ef011402f80e125e624bc97ac8170fe9))) (q (ReplayFast.packedGroup 6 0x15ac035805b0056006c7f382530de210ac81b894f1496290403989691332293c2ef87eb02321c5c31d94e311d6278c9bc8249080a1f42129d4e51dae00fc7f380670b3216b4075806b00b653cc8218f0908ca040c4a78073148a29443f484350f9a094ca7189e2a9e7034c06786249fcf53942cc80d3019e01a43128fca9daf539406980cf00ca16647f34da580d63694232846f1dad369603580651b4e11646d254f18bb246caa6dd4db133940de232846f206d52eea5d94eb134d4bfe97f8096a9df1c5c9ec50838d2a414a71ec06b00ca38f484184791c6538f623284631c7953b603580651c72119483e54eb8dee13bc4cc54e989f21472a73c3770f8e1ea43ad912ea9cb019c032837902b9538e3c2836d2971536617f83c6a9771bc4a5d84ef29b14bb61f392eca9c30bfc5124f9780d601a40328df51f2e09dc7db54df80d601a4032846108ee37d2a6ed4dd0ada15e452254dd949615bc53654bb8de21bdca5d4fe981a6033c03580670c4a3fa431154db94c2093c4f354d993da093c54754d781a6033c3c18624a9ab2254204509193da2a3c12789a69fd314342b24fe78c4a38727eed0911fce3f743488fe8a123424484186932109424634a86992121534e821869920a951a653a9468a9a301ac82154cf81a2033c034806706be1e141b2946906460ed2a66d13f29970efca64c88f128d531e1358e10a98b17ac0bb81aca987040c44f54c181a2030418954bf8bd61eeaa5ecde504d6380a7cec27104da3e72a5dc9e3049e29429c6c23f271a0cbaa5cc06900ce0c6c1b246df80d601a436f84331fbd52de0358069296b197c36454b380d6019470b82711ff946763f788a108ca4672a58d17d026552be168910e8f9f1f3c12c54ad8eba1d8411554ab8bd606caa54c3e708b610daa53c2d904b149ae27a926b1169529626484a50812225c45654a389ca113aa50c7270cce1b0a2e3c5c72165527e8ae826082db16dc0b6549d81ea068c055549b822215540a052eb8bd2129c975549981e601faa4bc2090c9d52560b18380a92701a4131802f01b5524648e88f50ced523e282948d8f161d8aa45c5a122bd52262f8864ea90f0dac8a75485838e4f52a41c4af0985517e32f945ea9031984148870ea8ff0c84199547d8bb217f42dc547b81520b1aa3cc411084200e2a3bc71b073e08bc17c82b8a8eb167c9a9529b8122023c94d5473845a0cd2a38c2ef0e8151be3009030a8db23dc484546b8f0251a63e387a6a8cf02440478712a8cb107c24c52cfa59e01d2a31c7650afe1784a1f54619fe23a5c1529002a8bf1bcc342545d845e19f2a2dc59528495166048808d0bd61742a2bc7810f4d4f669ec863aa8ab1644a125453840e0f8aa28c20707c1513e85687bea89b024404584c0a89717dc26054498e561c52a23c091011e4a3aa22c8f1123a1e5aa21c6550e2550c6a1887b6a85f022c047942ea883022c04685f503614fc62f693f083431edc41a81a0a87f4c444884e89854e0a847445429819a0324048808d285218942e84e779cee0a947cf51d98eca4764a1ec6ed0f2550ee27d851ea87321cca1bc125067d1a8e35187629f0707747c1490b9216245aa1ac91711f219daa19c0cb017e0c4aa17c23f0591507e49d87be9d631d7c1994e719ce23ac275ac773285d39c6a0f8eb5032639c288fd11f12813ac67588f26a86322048e2542f867e1e543f2c7e5124d50b686d83e2a4fb059493e8380a85717f42dd5429812202349285427807a01cc8fe8914a84b1e0c3d45423819a032c048808f253b4a7438854218fc6245a9c5d38b0a394c6e3b2931a9d633ac40cb8e66a83f062c0c68e4ea83b0b8c1108262a8371d243a7853ca833089c1148762a82f021c1678808a82b190c31252bd87e24af2a09c0fd07aa0c2aa08c6990875503e085889ea81b022426988a8a0f309f47e64f8984da083c1184f879f0e18c431c8f889f0f41e431a8f86a81707341c6817ea8131dd43df540781fa50160e380daa80703f4a00c1c901b54ffe2728452a7fb0b6c15d93fb84360a729fcce97008a3b329fbc71726414316370867d218a1e4a9fac39f07814bee03392faa68b14349a253f38be24fc62c39356a7df1d94851839f23b14fb61cf82fd21a94fae3a087e312454fa67528436a7cf473c2dd480f823a203c03952fb80d6159a1a0c4cb08ca4bec21d433b86761d341a053e588ca10ea9f1c5b709494f8635f8268a7bf0b7c1db53dd911e23729edd1fd01294f664778932a7af03ac264889ea4e7013493953d5811e0b9406d53d385d209829e6c4710a364f3403953d187160ec29e7c103021639029e6c80f023d4f0e19b83cb27854f2e08990b2a7931f443f5489f80be227a9e3c2a504260a229e2c05900714f0e18e83b0a7830c2405082c6a77f0b3c10882a105154ef606c80c704c6008403f53bb8a9e4ee60e5810d02814ede2a393b589c6114a9c8c4dd2721467e0dc919f02654ece0e6838d05ca0eba9d8c38d22350c5616e830e861b0c54062830c8fcf1f9c85153af8bee02a40d953ad85be0ee29d5c71f0db61d029d4c56d205d4e9e3da8aa10c0222ec9d1d0ad0f794e762d587aca72717bc32648e791e6239c38f869ca70b2b941d08c72a6771ed42b69142a643195c33c4aa189f215b428f4a97a15a472a548c3e107c60b7c1dc80c3061d) (q (ReplayFast.packedGroup 6 0x19403580671b7e040c6ae8dcd037a49e475c4d5d808a019403580671b7e040c06880cf004e06048598189023e203440888170ff204bc71180ad03720e3404a8dd91c020a7c15294131c1114e62b5806b00ce4d4c52d85670bf218441298a5d0afe299223ec06500d6019c6df847d0a7238c42988e331aba42fa75cc0450326047a6aec06700ca19140ac453988fa42fc278806500d6385c23e81531bb203bc0338dbf037218a402d86411c6614e46ae81e31076206c49783371d7d357623e87c900ca01ac6ae84f101a203040cd81991d720c4c7044ebfa9fa388a75cc73d0e6e507a53ec197252d229e032806702b11e7634286df8eba14a223ec06500d6385c0338dbf1d7238c40a98dd908ae00ac00d88a70c6a11f43d1879d0b4a0dcc757842b296e1b7a23ec06500d6385c0338dbf1d7238c40a98dd9114e18d429c852d08ae16bc549847d080617cc294850714f911f6375847c914f01ac032852d01a6033c3128e3288fb1e44453847c9d7314c42b9857704a62a4a6ebc06b00ca375c22c8dd89d5f01ac0328eaf1c5211b471a4eaf88c636f622c8e2c9b1b11646c64db188b2381a6d4c06b00d21e1c3644da580ce019422c8dbc89e313c46d24da7855602626d1c65f0d093686034806501de37426cfc7e3111e1d043d983be9b3b22746cdc8ab0941365696594c08a03054c0d944f18a02369c26b8da100ca11942318daf1d5e01946ce86831b3613c46ca4d9d810602246be84b71b51365603280691b3a083c90280671b2a07046d8910f04d6367ca808da29b63034c06880650d1e1c7c3958db09d5f369c2328da108c601946d78edb0f46115c3814da79b423b6c280806b00ca369c23c8edd1da21e8c0338eaf0382133407580691d7e115c02d8ed9235a211438186710d063ae4020826d041e08d2768c06900d63afc1688ec51da254061e494c09db301ac04180891ca612dc76c469b8e3e1a6a764c71f281129f63028a7c9b433b2403284651b413b260358ec88ad31d843ad8568a9ff1dc43ca54fd81a2033c3e483b6a9e703a413882d11152227c3f4800300e15386a7089a09db701aca79846508ee3b6aa79c06b00ca53cc6d3508380d6420c2328477208153e6232846129f153ee29b8a6ca9f301ac03289351c75537e109910ea9a30b548cc52c384da4b0aa67c2fd132950ee17e8a1ea8370bbc1388f96a81f0a1c84f53a3876e0cdc96143b38e6e0eca8cfd33523a5420e03580651c2e118470d4fdb84d652ba7d6c1b903cd37ae034806505a20b3c6f54dad8bb650ea6d5c7912746246a6cbc06b00d2537c7ed467f88ee3eb231ec47708f241fa280c4ef0c7a01ac0328da708f23b7476484771db61e8c33f8a9312a611bc0758da500d23afc02d8d9729a2108c53685011515365e03580651b4e11e476e8da500d23afc22b923b1b2e3ae233fc63d00d601946d384791dba11dc76d80eb1b4a01a475f84570056006c2cf923b085619fc75c45018ee21e4448e891b11ea230ca0d853d0cf614042818041041e4f24906463d88ca18f26ccc271134d365e13689a68cff19c4a67463da10613bc0328dad0c7a53e44a9852d00ce36546d0845701a2033c02d802b003648146d284cb08c253446d58153085615042a48d990cfe1d8c0dc80ef233e503c6d183371b2e0e2c1dc54f980ce0194a7c859302b1481603280691b3a034406082d11b4648146cf4215842e08543ee54f98c8653ca31ec0651b4218f46cc815329e711846d5463d80ca36b403381d702b253cc31e94f78c821eeaa79c06529e636b2a7ac8a1235244148d6800d025d53b632f8686a98f1d743ab85649bfb531c6fe48a7914e2492a75c98103ba28f2365c7030e02197c34546c78d961d5c36354d78be64d5aa67c041299d48ee015801b24753ca634182c1048939a67348f29032639ca734c197031639a2a68c0d300ce01942c694ed02b24d4c87d54cf841e09b490687eb108608d2a5ec94b115152ee3b687bca8bb12bc38652fd8b92188a8a1c68f0e013bde2fa85289daf0fb42524e3d837a503a6c0c0cf004e433c0c0496992d2360c0c98dc492d3065c0c58d808eab019404180891b1612dc70c4253a9ca094c71e87a30eaa25a42d2845701a20304035806900ca00ac00d8ed71c2e3f1481b842b29d60c4ca594ed788ae0344060806900ca00ac00d846508b237bc70a842b29d61a0c18994bc92d31e8c4d38a2f01a20304035806506260bfc70184651ff91d56a7282531c7a538c76b85ad13321664522877f0b4a290427c87690ad6292c3d18a1b12d21e6c06880cf018201ac034806706260bfc7d98ef729760ce43aa86fd1ff619548d086cca12301ac0328e1708c6387a841c06b00ca36bc2318da69fcf177c31d4f09802e001497e4dc380d6019c0328dc308c636fa6efc06b00ca377c2318dd88dbf269c54790910dbd38f612994e501a603440678379299e0edc2cc8625206125a62ef806700ca23bc31d894f83ae055a129c37729ca16943e394e504a61e9c3c094d71c7a253c4b494d09daf16b44f1496980d2420c7e5494f8b5a2942202c71b28b9094ea7285ad04a65394015801b080a369421586f10b3213bc0358a6d151e10cc764440584a653942b5806700ca292c520859902ae177c52281d72285094e76b803f00ca019c0ab81f903ae53942d680eb0d9e) (ReplayFast.packedGroup 6 0x76400984792089004e278806700d607647838103035201a47e2803f08ae03ac00987e9101a48346b28fa6802707640d4806700d63c1c009823501d613ac32190430382133433f89210ffa3ff2490c06b00d23f1402d827105a252f2275c1a903b201ac27880671e0e03ac0348fc500b613ac82181c1099a25bc7fe892105a24964a5e87e892df0764009867f0ffb034406083cf062519fe035902a89d7076400982350d9e15ac2fc825309de2a4c275806b1ffa075c81583cf145e0f148f0879689d706a403581d909de01a46cc8fc4846b019c0ec806502b9076600981a900d613ac3fe81d908ee405a0ecc7fd08ae076427881a9007e01ac015801b12de040c6df8d9704e20b4492c87e90fd6463c8ba88431aca19fc10782590d1e376421586710469376621186fc9b7f01ac31e4d65a476145c090496f80d6019c23b8f188ffb054c00941d9802606a4035815303b113ae1ea94c0854711bc23c907683b311dc2379072802706a4278806b00263dc40ec8f65054601ac6ca84bb09d511f606880c1061d0a8e035803f1ce6037c23e87fd0ff2025414f80d101820a8a3fec47d00d639cc06f80671dd6040c0348f5b007e115c3f6881100e2483408f82751eaa145c7c5923b09d711bc7c2447d80d639cc0c48e691ef6009c067817f06fa0344060806b0792502c7af920700d201ac7ad821305aa037c3fe828883b313c4035801300d23d6c0d480cf004e496416887e910ae3dec0ec818908fa39cc734940b02fe3d7c1be93c688fb13c40d4801300d63dc40ec818900d23d6c92c87e91ef61fc4436918f05a209c407484570182006c055829f060a0eec23e84791f1511f6034806b1eb60194033847d1eaa0afc7af815923321e8c8a1447d81a2033c9d141d980d6019c775810300d246d47ad401389e206a401f845700d601a403380e703b213ac23e80b703723c1c7798efd08de11dc23c84ef24b209c478a8f191e361fa43f587ef0f46463c8ba8843107a07a44b78517023e004c08382571d6a167c549496f80ce01ac0348ef30056006c91d842b1dda19c410782fd046511f60d484f101ce00fc22b806b00d2019c237847909de078c41d87ed102201c423e8d6524b23bcc7eb896f1fbd359603580672022406c77e896fa476040c28b811e924301ac03494b31f8913ae29c84eb0bee3652275c1d900ce01940ab81590ad606a423784791b1e167c2c985ab12d625b44c084f90ee21e4448e88bd0a3a176c490896e85470dd418541d989e2065c0c481a901ce01ac060806900ce016c00d846f1b7e0a8c7838ef31cc63c5405584bb096e0a7c6ca8f171dfa376404484c924b209c43f487f1115221b40ec83048547009c0c480cf09e206a423784791b7e05fc0c0819700d6115c06080690036040c0dc82a31b2e3f1473e8fd71fbe02ac25b84eb071a3f42275c06b00d23f6404485e90f7636547db80d3019e3ec416282cf24761a0c9eb8521221a14b431285cc854713c40678189004e06a42378dbf0302062c0cb806b09d6359474985e91b2a3a2c74c940b05463a0a6e6c5e9098113ae0678027030206a427884eb23460cd4490c5e91b2913ae2758dd9019e009c0c085e902fe0df4237806b096e172480890750f76248431a84cd066e373482c94fd12a513ae6ec80cf004e05fc1be806b1bea13ac6e64df5810e02247fa838d20bd3766035802705a20b54804940b1fd53736060801b01560a7c0dc810301ce00fc035805b1152480c3ec87e9235e01c492c847d04923ae41448fea9b7f062c073806b00d2019c02d8e691e5e3d0c7718f4f037212ec25b8f511b2a02242648f3b24b20b448b54d8f89de25d229cc06700ca055a274c19722de357223ed41b00d63e5c1368fa0835301ac03284f11c2e11f40d48e310a723764274862900ca01ac0338dbf0372040c097881b1076208444180cf004e03bc0f18189031637340c085ef0b621eec3208e33099a183a274c06500d6019c6df84f11c2e11f429c8dd90372040c097881b107603bc27781e30312065c6c780ef00ca01ac0338dbf0372040c097910500d237d4060805b003602ac14f84e91c020af427784eb1c12254c16880bc89d303bc032806b00ce36fc0dc8103025e206c41d8819235e01a46fa80cf004e021c16a8213113e0a24274837d03c605fc0c58dcc9abb065c6ae4eb98182006c717c2bf0155357607080968a7301ac03281a902a638c20d4c0cf018215ac0d485790afa14e475c8d5d0bde082c1bd8a929abb1eec1ec90e30c8a1f1497d8a788a73115c0d4806b00ca146c714857d0af2019c6df81030bee14e40d9856b0f7635742fc92fb03f653726aec06b00ca38cc32294e5152514e600d85f700d201ac0328df500ce36fc25b80a91c5e02242648d951c120b44078889f037206f46ec949d1b9906a6032806b00ce15ac06780270a7235746c781a91b9a06040d181588353019403580671b7e14e46ae8d8f0ad6040c06981bd025e206441281a91d723afc7688ed914b629a42958165096e38bc0b687bb1c6619148754ed980d6019c2b387bb07b219148714ed180d6019425d846b1c513afe4b694d712d53ae603280670ad605620d4c06500d6019c6df8103037a04bc40c9175104a35746c7856b0312047c0b5804d1c5212dc71785b71c66056406980cf03521eec32286229abb)))) (q (q (ReplayFast.packedGroup 6 0xb123aac71f0f7e250443988ff0a770cf43a8869c8a6b195c47393f689e31d5c3ae915d05ba098a25ac057015511f604280630a5e06fc3ed94a884671dbc32b94910f2500ae0158a5d0aea296a015c57b0ae229b200cc699294d004e009801900561194033806508c23702015c06700ca00643aa8013005611940a98db28057004c23284f10032019c03282331afe065c0eb802b1b1e10c62fb81b28467019400c80671ab600ac2b58755002613c421884bb08c6370c27787a31b2a2a4c6dc823312ea06640cd8797123a1cf4478423380ca00640338755002600ac21884bb1b2a36e427780a913960bec4d3402b89e2004c3aa801908621ff46e184570bde18a403380650056006c0a9859f0b2636cc215923b0ce236d41198d951b7108ce032806700d236dc10782d104d611f4032806700d236dc135820f009603bc060801b0fea20dc4208d5d046635fc14f82fd015606240f4447da31e096421989a0886311946d2442f8be614a21dec1a303010ece2ed84fb0a390ce63de90af0f2909460228a7c842f083c7ed411b8f461c0a00cc3b309e21d5403281530ffa0064049811b0f7217bc2f48d810bee25a46c7411b896a006404984c08033004c278875507661ff423e84b50996054c0348065003236846fb8d8709de022425d811b1b2a37b208dc06500d2054c6e881b90206009c08d812f113e206c6f5883b1be2078c0c4818b2816371a08dc4bb00ca01a406980cf0a5a14dc6fd94f70c49006627880130eaa0ecc3fe847d096a054c490859f1aca0ecc49084f100261ff425a85ef0b56164c3148463099615ac081806512a210cc21785370a7614d400c811b042e0224a7b8e36842f03bc0dc84cb0206019402d84311c2a1f6445581e703c60ce439e83bd05fe066ca5782170942357c865411b89e2004c3aa87fd096a03bc0dc84cb0206016c08d80890862385445581e703c612941d0818b03360efc9ee85ba823701946ca8e0a8033004c2788103076615ac3aa87fd08fa12d426584631242164c2d584570056006c2cf89510a6a14ec21780ef037210ac2f786290806054c02d80b505a20b6416a8d85104220fc49781e30496094400c811b13393616009842f0982118c26584f1115e36145328d8d00ca1c644eb84a1251e0af47054d8d8e82241c43088bd22261ed40cd82b5130236269d789d69b0b1e4448e8923124e22f43f1888f0e821ecc3d883bf0a3a4c3c50f495181de06e4314895114f236140974921802613c43aa83b30ffa11f425a84630996054c2b58103124214b42c685991aca06e407784ef025e254c5498d859036227c41d82d103ce078c1d08d838fc21e5a6b2c4570996040c032805b1bb6377c04483ed2476373c025820f003222bc2504921802613bc53685370026118c49044b588fa1d5425a8d9508fa12dc22b83b30ffa004c03480651aca020c6c38d8908c613bc6c989530b3e48ec6c2826b1295359623e84b7096a0ecc3fe875502a6004c27880cf00ca009c6c68dd31b06132c6ef80f11aca07040de8ddd1b8a17240d981809acb011403280691ba20b44081845700b610c48b89175055635946e74d8d88fa12dc1d987fd0eaa054c27881030026033c034806500b6009c0dc8d8d1b0e362426580ef09de0b4442e8e150a6e078c6c8818912d236c62e481809b1b06e4278804501c213bc53e485d837203b444f4431903210c4901447d80261ff46f9806508fa36c416883b30eaa054c6eb80ed037213c4081805b10ba13bc0f38e1506ea253242ec013099601943fe847d002636c41d9875502a6375c1dd8e191b1a37cc16880ed037213c406780c100b6009c00d845909de388471981e30312062c0558dcb053e05fca05837d1bfe084c144885d282d38ce0dc810300ca016c41d8e151036021c042892f1bfe372c712c3372765386600987fd1be6019423e8db105a20ecc3aa81531bae03b40dc84f10206016c04181971c2a13bc0f14e15907620dc40d88a9086310c4097447d8ffa0ecc3aa8153002613c422b80651bae3abc0dc87a308fa5304365829f07760b046c680451c03065c07092949beb0f241db4df380d2019422c8df28767004c23283b29bb34bec5364dbf80ce01ac2b380d3019e4d4c31143b3802611841d94d998bf2467a6cbc3c11112362e48f91d29ac30de453c43b380ce01940ac8d610bde0eca6b0c0cf00ca1d547128d6101a24a9c3aa84ef06d627b26b0c065079638924b7c8ef11190ece009806500d624d4a7c8d610eaa1eec6ca87a10c8a383497d8e390a6e0ecc53c4755802613c40338065003600a43fe8dbb0206116426590911c2a25bc0e085371b32380c3aa80450096362c7948de48eab1d5403287fd08ae13c40338dbb0206420c00984cb08b238544b781c10a6e36647018d97103245d43fb8539212201a46f780d10182016c6df923b1bca083c3e883ed1c3212d425b92cd1b16039490380989b7f01940338dbb0206033c0608517023e06242cf820b079e384a3aac7fd00ca004c22c87551c29366603280671b7601a46f782d101e21d5444f496f8a721ff4032801308c625bc8414d978a721ff4032801308c6420c27880671b76040c0ec896f9c3a190c490c4ef04a6467c54947fd88ca004a275c3d30f7508d6032806702b907660e081a98a6e04ba009c06b0352076481b81a900d6) (q (ReplayFast.packedGroup 6 0x346668c95592aa9556e2ec8d269a333464696857719e555662b8857d19f9555e22686c6aaab34442b78d3eaaa7347c2b98cf8a87f1d94a1f5551838e06b2aa7c2db2a9b03dc187554b8ec244baaa4c393072a023c1955547811a023c1ca5545818e187a7bfc6310c723dfaaa1cf7d0c6a41a2195c329065600e2969c08d25a54f5e04493d6aa8307dc0d980f302b154fe06c80c7061d54f61c887070ec5047e08f917703c554ee2fa85a30a55532e3008cd09be7532c3df43a5874a0dbc6f955398c0a52eaa9bd3eb23a554d636486c52a6713942264d5b8c0215d46ad553182c616fa9d1c4ff274554be431888b077d54b60eb81acaa5716b48735529910e0f1a9a2c5fd2689549e2fe913eaa4b353c2ec8d54aa4718142fe8d3eaa4354846a585dd166154862ec85e11655547e2ec8ab2aa3b2be42ec8afa9a77181469d551b8ebe0e42a8cd1d50f29545e2bb8d3aaa2b100c294551385260b22a88c7870ec545264199148aa1f168c292550d8c6e18aca85c3c1299244fa6b2c7891ac954262f3850700b214a2a83c5fd1282454aa82c2f921a9540e6948bfb1bbe2e42a80cc4b0bb23132690cbf90bb22fea589cb130bb2177458a4b139a42178458952b5a56a157aa7ec71b11e153e62f194f8a2ab17dc8aa54f98bb6177c59254f791ee2222a72c0590855537630087bca97b177c56d51c78cae1dbc8e353418d1a1a1c2139340a96f07741e354b3a9964a52a57c6012365529e191878906c952962e58762a7171da49c554998afa428aa48c7870892157aa44c50d0abd520e38e9294a8db081c3264e378bd638daa2ac5710af634eaa26c01313c5506e0ee920ea82f0bbc162541585de0b1aa09c51502fa173aa08cd550ada350aa03c7870d85416e830845920b54fde8ff8946a7c315c458f53dd872207340c050f58026292a755d0f50cf13a3e747873f1d554f6e3c086cca78f1e1c36653a782ca2c2a9d1c6050b714e163bb860523654dce06b83b6a22f18ec88b8790a68b180469a533d8be6109429453118eda4c4297ec01314ad286e0098a1aa5e70b94973c1cd0769443638b910ca5c747ac3e052df88363b6295ac75d0d854a9e0eb93aea52f100c76c52958ef21efa93cc163036149ae890930aa4cb433498552598452086c343523b8dae43bc903cd8b128148162888038a3c31d743ab855ea36b106ca2f519d8e3e1b5c8b05199839604340c0516f8d9e1e5a8a1c6e10e8144363709444a1831bc432f90c09b471bc46d151038bfa41dc8e790ef8eea1c7c3de50c99d7e1d04135869ca1831e043614f4983163d22848cf630c6a4002841c5750afe33ba83bc4fb28f941d601c832b121b14443b1463d8c7a243282fc6051a79410e18482ca878749941e150378d9a1b1437a844c9ffb169c3244feb8dea1b127efc41b0d153f6e02c84c49fb310742624fd7a64e428a120c42704821a2a7d8c1c301b53e9e4788fa1923a474a7cbc879213d3e2e38b87b69f1315e42bd8b0e9f0f15e42bd8d149f0b0b6c1894ecb8dba467a759ceb30c6a3b2a520c01314813dee2bc857b0ada340a7afc1c304153d568e28f51a3d61efa7a7c76d287d3ade2b586310c723e1c28d8eb69e8703ac93547e78ef21f9a79dc0e125c53cbe0e992de8243013409045358da214d223ec4d708f908ce369823284a30384128469b8eea1a6a794c0eb23393a261f494a49cef3a2473b4f1b81ce078a78cc777274d0d0607583409bb703ac8814da781fa376a6c3c08b1b0d06761ce819c808f011c6d3416d837e05b278bc5e92905284e0fd8a129e2b01047c44f0989b25042779c0e5012d3bb616f94069dd70724a0a4ee3808a4bca2e0c4ff0b813b762ec933c9db7039495a493985ae24e249bc03d126d398e2f58e629bff179c6ff4d8580b2361253ec4c914f9239e0e788e69b63073c6d84dbfa7e236fa6aec0451ab93b662fb93729da317bca26431581f60c5275fc6d127ed3ae617593e09d5f07548d04aa18bbe2a82749c5eb268924be02f892e925703ec495491581be24522e3c1cf0b8d13c635384f09d171f14a2a4e83809e526273ec1cf25cd39ce17190c89cd31a643e74e6382ee174271bc1770b9e1d841cb4e3389ce0b9c06d4e1989c6151c9804e15923e1e4a705c201291137fe0bb8d7e9bf708641304df7a1820ad26f9c32306c137c643082b49bd7165c2b34ddf8daa08bc38d93209bbb0b7413341218a360482402c805000200449f44ddb87aa082a6ebc21904c9374e3af86c89ba303a43e74dcf8ec20d926e5c103007e24a48be80729b8f0c741c947cf9e121f3a6e2c4e703aa188a6e1d38507320e7457a4dc187320e7457b4db78bda14926dac0fd0c9536563718d949b671b8c36c86eb1ab136ae23282a2926b24d46d2c6d70dda2e2249acb8b0db6345a31ec63d1269243631e890d1c7518f6232863c9b43365468a86ed170d365637786eb1765364e36886e30dc2345a6c8cd150dae344a4b4c03d12d1363e38b867d1b1b51b43a045c7822a171a6c3c06501e643ba6c2c2bb0d06360610d82449aff141c2e7419d8bba06726b2c76307ee357e33580389ab71db46d54a7d87d2129252ec397077125d635594a292d3037c9ed807092a304542e590b292430d248e448e789be4bf2420c66d095a1c321aec6c70d860d743c381408ffb07441db47db852e) (ReplayFast.packedGroup 6 0x59bcb3b56d78eb21d6c08b4025811a023c06480cb254a0092b6ac78b0ac95b4e41287eaac371db4b0d565f8d7a1d8aab4c7890d915586ab09568885310a4b2f5663a662071c0e681aeaa47548cb318d4aada33f041368e12ad9f00e40b99548ad9b143c20055998f165662b65c2432d195b266e381c727315b1e10c9156ad8b2904009857b1495589eb1385710afa32e2b61c611118d5b0620b85090a515afe3a687c0921b1e1c48656a1850e5a82b5ec08d011e0e5ab52c0912d495aee0ea8392ad7305cc0d856b7850e4daab5acbdb0bbe2f82b59c175036155ee3ac957aad631b1cb1190f2ac6705d4b195557ac46555ab57c2db05c21c3ab56c2db05395aae1278cdead5301643424f678c6a3d9ab53c2f905093f861cf8df29de701247794e399c723f84138901ead4b0fcc01c567facfe321c2be8c92acff15ecb3f56a39722093c695568f825e003445455ab820604baab0d5610afe5a3aa46d5ab29195a061cf9680ab5759dcad55565873e55927ffce1b1ffe09c47e4560981865822b50c71d0e1d16d643c89130b6a0e02b0dc7772c350d8e09e915706c60ba4131569f83460582b4ec4e3089d5a6e29b8e3ca88b1d94a22569987320f02b4bc3992389523618d948cad2b0e6c8e25693895612f2b48c1710b9d5a3e61e8c430af63122b46d67506615a2e3c4966f0ec55a26b3a8762ad0f32bc3008ca0ad0b00fc03956838372227a7cec3f12ce9380e7018de51f3a3e52b40c2f9055d59fe2bf8c80acfb0d94b3dc1110ec559e612786dd23e9152623184791c2d15062a08549043d59de3c5890caceb0c7c19080389e9f1d947a7566f864a59bab39cbf5183215e4600567183a6057ab20c50d2c81596e60c85fd1825380eb2d8e02acdf0c9c01c566d9f6e14dc777566b9c1214dc6dc566980262662b33c2eb04c542c63b690b086731db419c54f380c253cab32c6391edd598e3008d38acc30e643e091eb0705597e20b965da8fe0ccc18f8038acb709dc1358deeacb3387c80182711f99595e3c58511064e1d8ab2ac5f5214214920f5c1b3036207ac85956538bf2481a8abc78b22ad5946054944a9ea30e647a88382aad355a46295563aac6330c667857919cd558eab1857d0af632f2b27c1fb0c95380e7d98f9d1c0520160318804ac9b31dc3028c74ac1b1db4b06564b8de21e0436445018bea1404292564983921892b23c1c7076958b6b168fb304ea380ab22c5f70985590e3dc81acac8317ac2e6563f941a1804504563d8632093c88a563b849e3f4ab1cc2ff299958de0878564ac6b0bfc4cc56338a2a173ab16c27304fa37ba951d62d0cc20a5c38980910e1e02a42fb824128f612b416482e104720c4c06080fd007205cc0d75207a40e52ea1d3c3a7254558c62f8930eac5f027418482c6ac5b0a5c11f831d262a0cbc1e487daac570b6c187562983f61942b13ccb70aee3312b12d0ad2529588e3c386c4ac434ee40d6561f8be24e7a4dfc013137d58760bb85d292d30aac4b4561b8eea3512b0cc0c501860edab0bc3f108a158561178902ab1f563c49656138eee47343de561191f60ae2b07c2fd1be558363bb877918b5582ea6487bea2b71e043e285a722b54f9e3bb860509fe4f9c3de5609818e189a49dc93b1d91581e20386e9080958160fd8430ac070e7ca8256018aea346aaffd48718d957f62ed8c5cabf71e1c3b18d5f8cd2357aafcc177072557de3029334abeb104c29455f3806e09128e6d1cd0a7d57c63a985baabdf177c5c75311a3964c444a055ed8aea15ec5fb55eb82ee3a4c30d9398ab030e7cac055e98dca2ea2af3d59519d557964308886abc7143c3349510abc3177c2fe942b239e44faaefd1e709e957764699570abb70a1c15855d9812651daa27d44f1209575e05e88e30c1d57563bb84ff0c0a574e9f387c0aba3181489f55cf814a10c27bdc56d1ef557360b181aca4af1bd492b55cb927e472aae2c2ff2b895726116832eab8f16543d555c58dca1d02ae1c5df1a41461e2fe9186ab83169429254cb8bfa532a47dc86711f537de17e8df6ab7f177c2ec8d22ab7b56b41df55bb849e1a72adcc4192a7556de26f861eab6b33741cf8c0ea4c701ac93155b380c20d0c4f055b185d6527aad7c0c70c4942c68588794ab5b1f8c44555ab8a1e434aad4c6f724ad569e3f188d8ab4b0bf417d8b70ab470bfc5ec556f8e321b5c38f956eab43143c2208400ab3f42b4992559d85fa0bec5ba559b85f61d02accc50f0ec5565e99a87968f871f0c3a05595863a44ba99cc5fd2671564e8ba889c92170bf4485559186da453aac7c8d30b7556361218332ab170dec87455898c0243baac3c2ff1689561617f8b4aa7330e5c9cc8392ab070bf43a0557d85fa55f2ac0c2f9299955fe10c86c8aafb0bec5bb47c3920a42b43e1522391e2488aabdc50d2a69501e32f9406aae71e1cab9557985d60982abbc7cd1126102aa03c449280d55d62fc94baaae71124364557189f642daa15c4fb285555be17d9536aadb0bec158556b8f0e188c2a884e70d991d563bc8754aad331a42bc8c48aacf177c2ed8d4aaac7558c664556585f20efaab1c57f196d5586626857d1885557e2ef85db19b555767418156aaa7129c25e508389be18927bdc4f92715009604680252a91346668c8f7b2106554aaaccf8d0c6a422aaaac32b0721))) (q (ReplayFast.packedGroup 6 0x3e6413b8fbcaf030bfc5a0577f9d922f92babc05d01d20b3c05e486baeae09dc43554bb8bfa52ea8e6c4f90eee472c300856d23995df62cf852a823f040c0dc811eaef70c641bf54a5a94a0e5abbcc77328795dde14b839507221d7c0898db10e255dd681586951f814f4e10c835727a539a626c8e68aee7037c03a5771a28a427abb7c5f30a555db694a94c927e95dae3b485e311e146068c0872aaed35dacbb48bb30da22ed2bb5c6ed0dc21b5c5d857698dca1b6c6ac575780825d5abb3c27d00f15d960208072869f099c131834f22b95d8e085812eaec3042c0b5575fa8320a72baec1cd071a4b6abadc2210d5a098abacc5b1030121ae4358304aeaf09dc0385755907a079aba9c03d00e55d4638c871717e15d3e3b98771187d5d360888140ae97073c0bf4e65810e021473251e9837247a40965749841e0962ba3c8990ffd5d1658485fd160d550e3e28652a50703bc9414f7f9efe550aba1cadb156a093c59757418cbe1bc4343573f84420b8c130573d9aa634bc2bd8d58ae7713741fc8454a6134c2421c8011002e443a6cfc71f1d921b6c17f89431b3e251ab9cc2e124421882925c46124955cde2579302ad8f0bac133537d8bf64df22c8c7c50b21571e3c195c6a62315d4988436386d60c6cb6383628a4f168c293573587420f02b99c7610eb6158ab98c60f02d6209446f572f8e3e1b5c918572d91fa250ab95c4b30b995ca676491b11d7d5c9e1b4914eae4b1774b91c39d11e15c861b492c0ae3f0164b52436386d60d8ab8ec93f0e661ef22ddd1210b75292e2b88a4b266537461688dd0a23f1de488f913ea313071c8c4521980ba4862b8dc6b325795c66896911aada700fc082818b01ce05acb698072ae2f070429895aaae2b135ca545713899614cca54571187f21c3c3338454ae1f13441f6843684530a74114870c9e3718cc0dd8f1aae1b04346d853cd807e4f32b85c1bd025d04d60e0813488b70f9c22d97098a3610227b4cf691eca14dc77257078cc21c3a6bfc5e71afd5c160748074ae071fbc03957018cce4c7ab7fc76107255bdea649698acdb254c51e82530f061804512566b8bbe4d9ca74564b80d6019c4f48deb13c5525618c9494ab53075c0ac45038206140c29f5569a06a1a648155519893e1c32522c013148947ee0b291faa9f717d4a8754b9a37e01ca9b3c403092929a64a986010bfa29a28afc01321eb1804522508590f20dfa804c5df0af6546278ec06b00d23f1429b8fca952714c42999084934f1c7c78e495392a6269a547c53727d12a2e18c833c94972474517c8bd29d127b638e923092a7292c547806b00d2254c54989cb8f0246024a9c953201227b24a9ca4b13962a2c54789530e3a01ac034806729c60c6c3c4956915260d941b48a2f22be5bda525ca8f12a61aa452589ed06d652e2525ca8f0026292c37a8a932013272c54586e50e2e254c38e8773287a248c3f1874105fe28bc1ba89530e3a1c5c372943d12461f8c3a082ef0026292c035806900ca380c11690c5080612542b590b093972a3c4e586f321e9272e5478dd91526197c4a9871d141a4d9c4e54dd98cbe01ac034964a951f254c06980d10e55254e6ec80131496254c5499009151e1b6c129801314964024547871f0f8e01ac033966b15161bdcad48f2329f6421ab35c0131496402454787750e3e3b24864c6570e2e24fc4a0894311ea23fc3f190c8a01301ac03486f50d8d254e4a99027151d29b698f82972a35283637682fb0e3254da4a9c013149601a403586c70de62a2c38b86ed0eda474c48d90ad10de199c9e38a6d0d9a1e2402d89ed201254dc39187251bb2254c06880c100ce01943e0860d2dfe283498f830f2cd659b412487170dda09b407590c7218a480c3a8865900860cfc09487d0adff27b406880cf00d60df418c83b9067e14dc1ba902aa01327b406880cf00d6019417d89cb0e1e0a5c1dc8a0d06320cf43e0833f04e214dc7114dd981a20304517831305fe3764034806b0d8e004c52586f515261b3c8e9891b215a402433389ed0f121b328afc01314961d7403580670ad6531c8af802a9bb328bc06080d106262a3c6ec8a93204f1dbca1e891b200b42b47644dd985fe1b6c813806b00ce094c2fc871f203a401478185370f463762813c06b00d2409c80d86991f79402619b80d1019e01ac03480670cce4f1c53683b7227e402429b8ef8adef1c5c37696f705fe4faab61c52d005629942b68a92ad671afcb334ffd8bde3ff229ac7750a693ca62658f288b231e0c2c856458bd65acab0ec0a92c8957062f5961ca9f317d4ae04e0b8f92382a589d4f91625361e0ea8d86808f038c0234a138f8a284a771c0e11dc558ce2f296c2a9eb17acb1953978bce4e5a855c785215553be3b394ee8fb3017c3ec52a185764a823e9c0850fa5465e02f94f480331a648cb8018adfb06e4ad556fb88de010c039484d909a1fbc038800504b14fa67948465220a24a400a800327d138f60428e3ca28f01448a354fd8ece53f2b7cd675226d5bde3738796adeb1d9c47856f386120c1c06d45918b221e92b78c2ff21a95bbe0a0832106615bb6116867cadd7167c6db5327a64e1e4ab74c2e128055b9e0ee85e10c75410e04e9042adcb1c3c73986ccadc7022c04884c2adc3023404885d2adbf4e4425e56dd89a65b6e2db8ed6adb3) (q (ReplayFast.packedGroup 6 0x9bc72d806100a6394401189751cba0b6471f81b91cae03bcc29846b0c72133c72a90f30a5a13d445a88b110365a3ac29c4c9011203bc24484fd00fe394401189751cba6144723806105b239340aa81491cae38fc31c846b0372435ac28c4890d664ef4227584f80ca03ec06d584b80da612a0a2c1451c993a9605880b90996132426684cf1ca6395472c8e5d01225cec7318ea51c9561360a68e4cb0970584c24c3491c9d611e136834d9c9a0d3472353c587ee4f12c22ce4d069a38fac10d84130426114725582181de0fb4264806501f6608472c9847037206dc7278e3f1c82052c0468e57253e492c72e88b523525c3c21c852d0d324ee41ab8e46b08f03ecbfc80ef00c613240448639249622c445b88a9107a0b34472c8e503cd608607784c90c6a13d445a91a930416116c2281b90d5238fac22d75b00c6022426480ef115222c4bf680ef0992492c72b5843818a031c395575b859a0b3c16882d31c92391cbad8e5ca9370b44265806301e2139c2708e591caa0224a4d8e43037646b48d4982130831184bfc5821ae1e14dc2978e3f0296395aa4dc0890996018cc119821235246b40e0949ab07f608c72580f104ee010403a87e9113660ec72e84e709c2396472a970f0a6e14bc71f983d828e395ac1dc7371c9560e639b8e5cb06f03e46be982304ee010403b58359c9e60ce1e48e4cb063050471f582f8442086416180fb05ba3934189982d8792393ac15c4cf1cb960a610c82230665609e7248e451c960b0c1508279169160962439807089a031c03f5821ae1e526c2999820b04711942308d7d3043054472b581f85d2393ac0ec34d1c99606eb9f9819868e39328c8d1911c81605e24197e2a9bf021ca6f5815866e604e72493b31c8160460a78e4caff3395cbf6c1551c995e2607882d904e21194734549b828638fa9e1c693259e5fe2972d29f1c9d4b3e000800f259d3a9634781c909c601ac35f86ab1c8e396c1688273284624e406d80f91afa11e49e18e5525ca3a929e1c089099248b2972c4490392138c10286249d4b138c0e4806b0d56396ca11893901b603e46be86bf1c8e09cc16890f30ab2154471f86bb109e393c9e18e4c92730bb472749218282526c08786ba914739340a4814d1afa119c72b455385da5fb200cd811036a06dc0dd8e411cb2393c9dc85530ab60064bc48e4680334ee42ac89211c92394c0a48d7d029a395c233852d0aa6156c046806700323974176929f07720e2c97287628033006478480071d49006626c86990426021c16c806700c2006421c827104da228c8d488a51c9639148b987f312720cdcc0991ad028a4bb40398e431ca200ec0db81bb1c823964727808d021a4ee42ad85530792087c9e883f70071604e0739811828a390a354c1491c991a8e35486a28d971bcc365580f890225d2c06c09d0365602e22c84651c5560267bf8b90b00f15342a18762b00b15442ab915c83c3039c0f0580397b62f842bd8be6b00304ec0ae56918bd65a42bffc5f709795ff6011844eaff7366c45957f985b209d491652c5837a4414414883d025e4b140b557f7913e465cbfac015086d37966f28fab1f9a09b470f4de5afea09d41378de4afeb3e5413d8deeafe73d647e58ef11f8a37bc2668a8eafe30e5c0e68390afdf07cc3255659ac5a5962bf6c75f0e0e2972bf5c66727b53e4e2ef85e1155d37a6311942901b5378e089817e9bc337a4bf58f931bc237a4bf58f931bc55fae6f4827904f609bc6f64de184e63782bf4c3a107322b8abf3cbe90bc62b02bf2c39f07422b026dec4651b795f8e029807eafc317bc9c357df86d64b02beec44d0d855f6e27c85710a3d5f66a2389aeafaf17cc21196e2a6bf17b42cd935eafab022c04782c6afa71634a6b57d186f2571abe7c5e50f75448689085beaf9b1d6c3af86c2a7db1c649f642a38d9e11a415157cb819602fc045808f06260b1a7c9c27504fa09ec7c943c38bc20e740ee83c2a84f037ca134dd38eb6374abe4ce450cea3942be3c6250bca174aa24c0cd019602440479448a4db023c046926caf8b17a4311539f8b424e7a36fc5f308461b7c9a84ae5af8a2bac2ef8ae4af8b17842f18c92af8700d428997c1a6065d2c2e657bf9d922bfabdeccc90bc22bd2bddc2bd05be0e5c0e680daaf732c6c2ef8b30af6f5edc65185e115d15ede2ee85d915d55476a8e85e10bba336aaa4d54905265552aa4c03902fa5522bdac4a70c261732bd9c66504724d42b05d60b2d315ec61d185e111e1450e38b9142af5f0bb438757ad89c249c2bd5c5f926915ea638b931aaf4f081c2d757a58206070409757a3ae7e588a875c5c921d55e861e58eaea46b040c09850c58e2e4312326d2352e1d0806100864caf3f10b42af579d9136224a97fc0e525fe5c3abcdc0eb2df55e663b99326805700ac53c57979d06056222dc04d08b5588eb1193c708921c0abcac779073a507abc9c6670e1d5e4614b829b048956ee3be95baa82f0e6484f83bf050e505abc7c39921a95e3687993daaf17151c879578985d2527abc3c06d05095e161cf83beaf070c7c19756e9861a5b6611f94eca02711bc80945238be6108c29156bbadb200e2731c4e72dd137f62578e628fcb1dcc36e8dfd0fca474a7ccc1cf2d753596b378d649bfb093c5454de99f3237f46f44f999f3209c41368fa29f33) (ReplayFast.packedGroup 6 0x153c71f519181d603bc8c843158d1e06a4729806f1c8e0c546be98111c864f0c2448483090e396c7288e570d2618e472e97c900de391c03081b52e16435c03798631c8d5c2e72a83e92ff613d29e1c1a91ca6035c227939122fb0fc425f43158d1e06a472980d7062a4f0c22783f1304a394218ac06f1c8e09541268e4f22fa0c529e1c68f0352394c06b93c31cae609472892bd2e16396ac12c06f1c8e01840da80432df661843f4824f102e22a4042800d1c8204b40e58e3ea78706a4729806f1c8e06d4242847f1cb6394413a93c30086397490c97c9810e0224c168e48835306a4c12529988b24a620d4d85521a2390c26580ef27d235f4bfc97c908c2132c0778639035261ae4109869917213d20d4c1a91c9d619e26b8e5309b6134c72e8e5507f225d2c32c6211cb945f68be8078aee30e64bb8570b80de391c13a98291cb211ec03c87e9102e393c0e881cd1c7e390429893cf2e15618e16a87091c9161860378e4700c206d48ca985f810a0d1a9e1c27505b24f0ac2ec6670e121b12c16c7091ca94ade07680e92323390cc088d7c835306d40e881cd03aa38fc9e781a91cb10c560e881cd232238fa037c06f303a4ada037c3151c7e01bcbe44315afda0c52be4ce4321a3071c727406f9afa01bc02090d11c8901be03780e72f92469c1a3ce41039a393a18ad2b730220d1c0ad406fb05a01ba111c821114a10ea037c0d504c201bc10c8e4504ce088c3568e5b04f2392c06a82612e7e086416483148447035413080c300de099c1118e4eb05b0dac726406f81aa01bc909826680df01bcc12ce3f03a2393aba4c30f1c9501bec2e8e5b0d5a39743598e5309b235f4ba4806f30a55d266be80c301aa098410c8e4504ee392c1898d7d1c9a09dcc168e4a80df394c29b8e5d0d1e06d419b813310422294c12843d00de004400a87d905ae5d24727585d9afa035413d8e451c9a0d1c6fd58558a6e614e72c982983aa393ac13c5ed0a51609629b843aaf930cdc95bc0d530520982868c0d51bb7521c6fd480785760c3a344c33704c10d7639a8e4a8447088410c822305d219ac01b802f0042604403f835d1ca61accc1284470906396c95c86892f92056cc1792b7304d0d76010807f08ae604472182211c92397416b808704be0864174866b00661a3c21684d91bb610ecc298e3f029207441ae981b0d62457486880ef1cb206ec4035853b022390c0dc80ef232d376e019852d303638fc6ed853703aa3962093c2211c92021c10c8e451c7e614c17485371cb20754296820d0d1e376cc2a81271ca9615612f822104460ba40ea96090b9229726edce451c7e14cc72b85371cb20834017802901b6137c72a81270fa35fb46be412787da018c020921b1bb6227409387d0b0a7088472482191c8a14b401b802f00520b5c72e8341253e396429b8e530d7e4b0e272845486830b5c72e82cf1c960d04961581b83a20502ba4d81b1c9159ee90f8e4ea4ff5cfc72452498a6604b472b81b902a6390a909ce4d068f0d1c727517b81fa4922870c4c930a5096e12d8132801f0034007927e900f14b434784570892394c031921285c71e1c2b2844b01a2032c333968885871a3c72b82cd00a601646be8e4501d611dcbb287e9231e0b0c72482e31c8e09b4ba442c39c8a1a3c143917b1c8e0b7472582c3054209dc59f43418d5a396c06380c3018a02fc1a08d7d309e1af21a0c6bf1ca61ab472d80dd008211a413d80750fd20d0435ec73f1c950d061a084cb099e394c35f8e5c868303f472180dd018e030c40b889b00821a3c04398551ca611941a0891900ee14b400a87ef107a438405b82d71c9e397435b86bd2cf638fc29b812d1cb20cdc75786250776201ab3dc3570282043cb3d50e180ba43844548e3f036e390472783572771615602086b31cb611e403b868f0fd2463c8bd98479c8e1afc3598e5d300f1ccc72d517b84220b541368258924303ec6be804101ba030c05d84c9099613342678e551ca6396472e83f90ab254ccb9d845712421afc19b98471c8e095c8bd8074a58703ec6be80fd1c86037406292c31c8e601cc2a8262b00f037407d8d7d01fa390c9618e47018a6174729980704c5617607e8e4301f635f40dc808700ba037423293e90a6e5d9472c87e911520b5c727985ba5223972c03c0dd01f635f407e8e432586391c1118225006e06e4063844f08aa601c22b852d1cae5d9431c87e90fde205c41e81331f5a393cc2cc33730af0eecb0c58558992132c2668e551ca63964c02973aa587021c16a826d2586438419b9831899a133c7268e4f1cb2397490fc3c91d5d21ae16782a110d6487c14457c78a5a14dcc1853b7838206ec71f8e43028660fc6be509b9136606485c909b1ca61a3c356843b08d2396a959c1d50e12448ebe386268aaf0e342e3806b03aa138c9ea80dd05ca155c72580fb27fa35f472291231c8e4b0c19b92b31c99448eb9f941d0f120d4435c8762900339348c98e448aaf0e342e381d51002395487985c90aae42cc385912290034edc1c685c709c607549ea80dd00be0224264880b115e200472b8e191ca2614e1f484a09003037402f84c9011202f441e808f0c7220040f381890776502c9d9801f006a199cb4553b780be4e44b4e93b71caa00d472b940b03122002b47c0511c8a09ac72586a91c9a03ec0a78e4302aa))))) (q (q (q (ReplayFast.packedGroup 6 0x228c6be8705220a1fbc40f917308ae02bc23e83151c9602c435b48a38e0a208445c98110906121c7218e5725ca392c35b916730550c5622b80af04ae09d472d84810629095e12b807488fb09c423e8257800a095a382c1111c7e1c1405c81bd1c82044c08a88a30263044471f81010a5a04c2451c6b71c9600d422a86bb30711c160888e3f020204b235bc6a5022238fc0578101006a009c016806f01b6613c06e80fd1afa390c0dc812d0fb2441404280010fde39040398113022a115c23c91011cb50d262678e5d0d7e098a088c111069211ee49c8e5c869304440b6c7370d4a392a09fc47b1cad044601688af0222390c3828e5d22f660ea088c7051cba133c0868e41036e1c1472e871f0d6e391c057802d004e01bc45780db01ba05b4729813f1caa1c1472e83490222043c01a94df1c921c2c3b187330aba396c357845482db1c1472e8349005a009c03788af01b6037435b8e47021a3904057869909b205b472181b7114505b606e9811304639a46be413f8e0a397426a802d004e01bc45780db01ba393c35b8e4700c204347208085021e02bc08092bf1ca6442c09f9111077239641be81bf231a05b2885d2bf1ca61c1472e84d5093e0d24016802700de22bc06d80dd1c9e1adc723810d1c8204440578101006a1154347910b2246396295fc7051cba1adc7238699257d1c16457872b00de043408781111c9e1c1472a868f0d764afc72947058e0a1c249618762a57f0d24016802700de22bc06d80dd0d6e391c0868e41015e134445181b71c866044c1187cf1af9228e4519308a217018404281bf221602f419b8829257d0d26016802700de22bc06d8e4f2952397439b8e4b1c9a0d241e49618a95300b435b8e47115e09cc72d8111021e1a8c39552c386b62972457d1911c9e22bc7268349003122be26380c71c9e1adc7238061021a390404280af101622bc9618e5d0e6e392cc198312a587131c27284e709c2394c72c96db1ca909ce037827304ea392cc278d7ca3d317a42e746b7b03a1ada75cc6b90d821d8a193c03500663ae435f8705064e59dc96146b780660982057c0af059a00cc35b8260905705b472a46b7a42602ba2adc465308235f2184c6b72cbd02be72382d51c92393c184838d006a00b4013801f065602bc16c8e5d006601bc383882b1cb2462428890750ab6045a8c4d2b30a2a189a415ce4705aa392416c8e5d0e1239547278309071a39041be82d11c9601bc01682cd015e613c6be80271dda390c05d80b7020200d431a85b702da209c41587ed115e220c252860f000e0fb42968e532a66115c2ab43099c8e0b44725806f005a0b340578e4f004e036c16a8e490066446c1849330815f391c16a8e4905a2392c72782d91cba02bc166810100de139c72c94a9077246241da8337064e390c1dd83c90e0e18d4b3e835b23d238faa54c2d91cba138472a84e51ca60fb42738e5905aa392472780bb02020df41c68e410b6e05b441588af09494afe95f816ca79f612400c53c3a72235f431884cd23224f0c72593cf1cb6120472896fb0fe622e449e53cf89ba1cccc3253c39c9e137439b92711cb9238e11282210e1d11f61389704868f1c7c31a81bb03ae17e472983e70996115c8c8806f0872228447187331cb6124472b864b0a5e183c39285b1068e11f4727808714de39047248567071a061a278c09100de137c27886a5309d13c604893c31cba394c7288d7d092e4f3c34786991c8e13c4a0e870ea79f132c8c892eca787394c728806f09be0b84c278d7d09964644962868f25d94b964528e5108ae465c72984cb07ce52a439b84390a5e39743478e59258b4a44727519788ae18e48c891971cb2133427a5197a356465cc1c51ab8e7e396a8cbc4570c72075c8c884e500d60bbc24486ab257a35f407f8e512df61fcc45c919701224b928cbd1911caa45f626484f4a2cf139403782e12846613a868c06f1be91a9616f8e4e8aaf039c0394347a322018cc08865b1c8639440dd8459235509be8cb84368323064412dc3f922f90646b4e8191308d06a603782cd05a609ba0c8c4e3089a156471f85510a5a5a74c088e4300ca01bc0d491910322396c35286ab2202397416c8e3d04b63904727968f011a0e2c03f968b22cd06460d484e33022390c03794230322096c16682d104df613c725425bad3a1a3c271844d0a5a156471f81b91c9e4644a6f8e3d1c92155c72041a9b022390c271844d0ab238fc0dc85510a5a5a74347806f0176133c72e89750d76396c0c88e4f05da096c19b831d0771064613782731c8a436c725406f80de35f40c88457018639340aa8e572fc611ac728406f8322115c8c881a91ca601bc72380d708ee11bc23c8e571ca2396c95e93011c321aac296854f1cb2397471f986705b238f41a3419183221334c294315adf639420c8d191036a43447218e4f03a207340ea8e3f279e396431a81911cae14c4c35812e83231f44c2f90d11c86464418a806f1c8e06d46b193c31cb609d4c14922d1cb20b4431a8e4f03a2073471f8e41279e01e43f7883d258a079c0c8818f0e7243529e1d0d11c8646440d48e5301ae4f0c72e86ab257a394472781d51cb25bec31a9214a787464418a81a91ca601bc7238061036a035c16c91ad245a1fb413696fb00e63914728803b00060fc42408683089a48f429694d7113e) (q (ReplayFast.packedGroup 6 0x390a080c8a50fe601e2007c1311ca60d247239823005a009c0b68e5d001e39647318e4b020260446be8dd10d1e4b12080c16d1cba0d24723800f1cb2009c01680af1c8660447318d7d04e2392a057c16d1cba5f248c8813f022238fc05781012d0505b60078e5902da464409f81311ca6044471f80af020200b403787371c960d7472181b927d235f4c2784df1caa022444f435d82da1cdc7258e4f079e083e07e831282db24e40b68e5c827f46440988e53022238fc2998e570a5a0d24723800f1cb20d747208101027e06e40958e433022190c1348d7d026a397472a869907da246445091052492393209fce4f027e0b7c17698391c9504fe2968553022238fc1a48e47027e393419b8e4f0262394c2998e5700be02bc03791ad0fda1a2410786bf04e211ea107c3491c8e0d7472081111c7e017c057803329be443c724820f071a4ec49d98e4527fa0a7c1dd88691c951a26127843300f21f4209fc52d027e044471f80af02021f642a9c00f1cb20d747208027005a01bc0448e5509be1724b0480da827f003c72c835d1c8201bc06c813f0112395423ec5c90c4d04fe088813f1c7d09a62738eea826b137c875400f8066003c7238e4f05d21a240078e471c9e0ba40888e3f038204c4729853706ba390408a8113015e04040198135104222948c891bd010e02240088e491caa10f434782690e160d643b144478d1e098a007c00f08fa393a007c1311ca6111c72e8699022238fc0e08537015e04048c8800f237911f623e8e4b0d4a01bc19b8df51c99111e0888e3f038204c47298537015e04048c8844688fb044471f81c10262394c29b80af02024adc39b8e5d088f5f2444f435d86ba111a23dc1551af90d761ae8e5d022238fc0de80850262394c05781012322132c726969b0fb2396419b967a888f0d7472e81111c7e06f404281311ca6017c0578e4b256e1c1440588a5088e13842738e551cb20fb429b855b086d111e23d8e4f066e111c0b18035003e009c016806f08fa044471f806f02c65b5c1ae8e5d1c96111c23d83371c9e154c72c92b7037a02bc042805f0e0a480c412810100de0ee4384837d1055154e0168027006a007c019855307720cac83a9189072d1c1623d8e4f066e111c1ae8e5d02c604c47298035003e009c016806f09a23954384847d87720cac52e447b8262394c2658e4b1c9e4adc1ae8e5d022238fc0de80850262394c0578101004e00b48de852d0a6e14cc72c8e5709ce4a7c77597ed01fd111e23d835db0761a94c1d8e4d1c9e43440988e5309b2044471f81bd010a02bc080833723221f621a4c0331c9e0ba4193d81904c109761dd8eae827f040405787d882630d246be825d0d1e04c419b81111c7e02bc01a8027005a0d747238e4f1c9a0c9c05681c1037206f472c8e431c82138c1e58113022a4ecc7768e491c96084c1388259231e1fa403c8457089a44042a3813f1cb50c9e098835d1c8e393472783491afa0c9c12e868f066e02bc037844708fa1afe6fa8e4a88fb044471f83491afa0c9c12e868f015e040401a92b704e260e4272884d220a04bc296844d08ae4b3c916444785be0b947258e49256e09c4a6f435d82620cdc019981f04c10d26727834904ba009c016806f088e122403e8e5b01b60bb416f835d1cb90d260888035003e064403f80c7089a442428897ed0ac50c9e72783271afa131c12e8027005a01bc1a480db27aa0bb4bc9434980fa06442668e58864f0c9c263825d02620cdc016803300de11f406283491cb609f413a8e4b2452391a23ec2611c8e09d472d83498d5660aa193c327016202e4263825d0d1e044471f80af020200d403c8457089a14b40979105109a391c35f982a864f01b405c84c704ba04c419b81111c7e040401387e9102e463c097852d0992133c2668ea51caa397472c83270d56391c72d82750692393c726921f01fd0d2612e868f004e01bca688e4f27aa392212ec25d022238fc013802d08fa39641a481b91c86393c7768e4b0d6f1cdcc2d4349806a097422a81110d6e35f48c8844f08ae14b471f80af020204bc1a493d7220a133c72a87ef1cba0c9cb7d80791c8e394413a980f1cb51ade01a825d08aa11f472c85471cae113c29681111c7e0404c0884891c86396c0dc8733025e397441091671172465c725447da32200d412e844f08aa144429681111c7e02bc08085f9038213341a48d7d302212242438e431cb6395c2b1864b113e18cc3c188bf0dae2a521a4c03504ba113c22b84550a5a044471f80af020204bc44f910500025c0a18ac38d1c9109760888e3f015e040426384e309ba396472a81c10112464444f9191022238fc02f84c709c639640e080af09ba395404488a90fd200d4296853108a2395c23f84871ca25bec6be41318262138c72c81111c7e131c0e09191020202bc26e8e5501121f62098c035062a113c347844d015e46443828e590a8e395c0c88d7d08fa04c423b8e4b103e44141a491730fde391c039800504b911f601a8315089a1c1472c85471cae02bc098881f220a45cc23b87ef0d6e11f47234705a32200d418a844f0d1e1134288852d022238fc0578101038213348de8085001e390472381131d710c5622b8705220a1fbc4518d7d062a391c1a48e4b0d6f4adcb7d97671ca25c6c72d4327899e0c9c72e434980661adc16e8348862b) (ReplayFast.packedGroup 6 0x3f472181b9010e0214c0a8074828b01dc06e80c7032235f4b7d80731ca211dc232868300b2395c729923d0b1a4c0209fc0c504c104d63218134820308649e2407580ee006471f80dd032235f4043800d1c9204b46c291051ca21fbcb7d4019827e04f4080813f0032391c35f87870289006603b810101fa390c09f80191ca6156472c81bb099a153c72b8639032235f423b8db500ea037402e816704aa11245c28c43149a093212acbad18ce22fc126c24b1151059e03b810101fa390c09f80191ca6153c72b86390ab236d472c807501ba06446be805d0d1e4f0c72a8111049a09545ab401980ea226c03b810101fa390c09f852d01ba06446be800f08ca132c784970f1cba39543848e4905aa20140dd80190d11051603a889b00ee040409f852d018a06446be86bf23ae1a3c722949f23ba15541068e5312424f9203ac101027e051472386bf0f0e01d472b854522ba47740a2834c80eb04fc03b81911afa04040a28e470d7e1e1c3f480dd018202fc007847700ea5bec7228e5123ae08641aa93c4828b23243f48077020203f4721813f0a5a03740c88d7d028a09d41368e5b1c8a39340a68e5708ee18e42ab96fb0b0200ec72885171b0a1a0c724923d05aa394c26593cf1009051603b813f01ba06446be927b1cae153c729846500f104fec26813f02030404725413f832235f4007806f028201dc07e984a8203064403b82ef028a03fa03bc6a5256e040472987d100ee138c35e8e5880ef040472981911afa1a9409f8e4704e2393c037806b27aa39240b380770fd2463ca68868f2e7649bc25f407782ce040472981911afa1a9409f8e4704e24adc03b80791ca2115c161c3f10899059e0808e5300d606446be86a5027e391c13892b700de393c9ea8e4902ce1a3ca68918f0fd20b0c2a7927b1cad0b0e0c88d7d0d4a04fc723827100de0404729806b1c9e4f5472481670d1e53448c787e900ee394422487d11c7e06f40e08e411cb202342a8854701b60b0c17141679c9e1f4435281671c7e070435b8e5882cf059c0808e53027e391c35292b7032235f42a785591cae396423b86310aa622d427a47d18fa239240808e5300d601bc40393d51c9d201e35281011ca61394c1c47d182ce040472986a5027e391c16881911afa09c495b805d010e537c8d6868f0fda01dc72883f10fa2528cc1c47d1832235f4352813f1c8e115c2a94077808611bc03b47cf8372390a0b3c4cd1cb2393c0808e5300d6133c2648e5d1caa024494f4101885a1a9409f8e4705a206446be8271256e01bcbc4810108ca132c72e87cf0d1e059c724808f05ce036c0338e3f100e252c3e848079012393a0b3c13f1c8e06446be86a504e20b4426592b708ca1f3c34797891cba10b408082131c9e0bb440388091c7e4ae404680911c8239541f6855310b622b41468167094920260e092911cb1201e09f8e47010e132c0c88d7d08ca1a941688271256e1f4602e920a827f607c09f46bd900e393209fc6a505de04fc35e8e5a827f1a9409f86ad307104fe09f8e530d4a0bbc037983b04c61f44a49413f827e1acc03784e52925201e9e781c11c7d1a9672598350d4a0c4a354c2db100d0c9e232807684b70b84931419183221a3c405825b064e392a0c8c1911cb620243548e530322396c40f8e470d2a1af4193c6a91ca60c9c72e81911cb6508cc088e4300ca01bc170855b0626036c72a83bb2322132c23184e707da396421c81bb0c6a5d54450481f864e39740c88e5b05d6599c405982f0e7e5d22405c1911cb6202607d86bc8d530c9c72e916704b6392a32dc07f277a5ff2278d1651c9d0d1e16991ac864f0644c03425ba35606461938e5d0322394c244825b12e906460c88e4b2eb61aa471f98111c864644bfc81a9899606e4230853303520044bfb4327832260ea0d4c461064d0646a1181a91cba064472641a9b022390c03791670ab6394cc108e548323196c72880fb3022390ca11834700fe055440580231cae18e423581a91ca60644c28864b101106a672b846b0a5a133c8c898111c861aa471f81b9085a60841f3826f0352159a1a3c65b1ca2604472184891ca60d1cc108e5909e23952405c65b1ca21aa471f81551cae202c29985311ca6064472c480b9cae11acc088e430c72133c8c886a91c7e06e467e864b0322394cc1083e704de06a672a84df035120265c2968f1c8d156e27082e1309d0c9e0dc853304dd095e265845924cd04067298e4702023914405983882030b440319191098e031c007806f0e6e397427084e71caa396404483ed0ab604049848809115246b434a91730fd246a472d84372f8e14bc19b8e5704ae4b646be4101837607047218e3f30220c9c6be81012e1d202e16882ef09c239542738e590ab602248c884c7293635f4020983f243206ec72147d185de39742708e5509ce39642ad83ed0112018c8c884c7001e01bc10c82211c8a392416793b7235a46a421b97c70a6e6112382c6bf09c6392c3828455300a607c1314705806e599cc1c46bfa4263772344cf2f1cb101d602080dd0aae01d4721827701fa392a1abc00f00de14b42998e3f06ae05022a9c271256e485a23dce5b0d5639721aec6610d150d261f8980e864f14bcc1e416d85ba0c9a09fc6b311c6098a098c2cb276104460dd940c815f04940ac400f8262394c265800f015e))) (q (ReplayFast.packedGroup 6 0x1d7cae486789c4b1c7431887bc9beb13bc5f48c012bda1e1c22486ad0d4e4dbcb93973f22ca4c54b72404980921024ba380969ba319543a493250e1d37160c8875d2e6d18be7a79333266e249c317888f2d3136d62cc94249b2715d4a7f4d9183a618926becd7d0365363626593e89b0b06e40f14d7d8bd617c46e24d638d5a5b1a55ed153127e21e446a95f107012a3e5478abf07322af2547c39f07362b8252ec3a307422f82526c3a3073a2f5a49cc06b1f3924861fe844c91c7015c94940b18b022324466889b107610dc05c80b103c5048e28d8122915f11c478d91bf0aad2296941917724e5228e08293cc9143134c9f1486d80aa06c2214c42906b921ae28a851321a521a62cb9242909f1c4c25b82c88db3213c36886d9170d213e5c486e3176101d66d98074909b00dc14e82e71081212e337819090871b84918482b8066007c12248258dca1c6438f8d8d1bbd2086b088678903f0e74a1f480b852e0b22404c24326e9201e376943d05fe47ca400c5ad0f0a1eaa3f8c6ed287a47c414047d18cce1f3e366973f0e1d1c163dc84c48d7f15aca6b46698cd2112c36146bd86360dac8ab46b7889252d2352c40327191a26ade87408b8708f49ba4205840a19422a9c3a107322ba22a2c2fd2f0913c62f18b068543024426f940081ff03fc7468e7905423a1a23dc7330e6e4092223cd370c0235221e6c1cf2b6d0f2e0e790b2876b599c3874359b01611bc71842d585aa537a1abc5050a450d56190936c869b1064bb7434b8e3a5c1a1a3c7032d610d0614d947925610c5619f8531227d0c163ad87591dee0ccc171c4032dd909cebc982c50e3a51c2134d64307c509669a395c11f32420a12ac39f29f9093614b871283c30d2c1e683b6834300e4337829b032312bc389416d846e544a0b3c23d06650516bdc85e30bc234b2098d5672ab634b2096d5230f79049e1769404820303b41a340ff81fe3fb41538fa281ff0aac1528f9a81671ee40d9407781de4aea03acd931b2101c602b96a480df1cac27087128033039c547400f89524bc2002c00f066e02cc72380191c7e001403b806f23ae39141a0927e80df06440388100801f0644038807701fe02cc7238005003238fc03b8e4f001e39241a08e45043205b2007ce4f0166391c03a80191c7e06446be807100ee0374007806f044202ec72091a7008239148c982bb2e3102ee1c6940b276242cc2f5980c816739340c88d7d00ee03740598e45241a1fac42180051c9e0b4472583c9061a0a7c78a40b3800a393c1688e4b07920b540598e4880eb00140c88d7d00ea391c16882d504da392c7278e491c8a39341e480b385760c3203ace4f000a02ec03a4071800a01dc07e8e4b1c9e0b3c72482d31cba0b4472380bb003238fc0c88d7d00e2394c05987e9213614b41ab85371cae09a472c40b380ee03f472580711ca6001472782d11c8e60dc4004071800a393c1678e4905a639741688e47303242e2002c00500e202cc26684cf1cb2397472697a11c9d02ce0c880b3020303fc03b40b380e260c40024071800a132c72980b9003238fc03b80dd018e031405f81911afa0cdc9098e47099e132472e8e5507f2213c1398e5b0d56603c22a8e510a5a52c4b7d40059c9e0014723807100eb606400c8e3f00ee037406281911afa098413391651c8a09dc13d8e4b1cb603f43598e431ca6049c9f44071803238fc03a87cf00ea09543f4889b10ae006471f81bd1c82393c0028e4700e2051472580b306a20d640968e53020239149df8e49044204c2080c077018a030405f800f04320404728844704ad04b603b80191c7e070472c81bd1c821c1497c8eb8816701dc03a82550fd2215c00c8e3f037a390472780051c8e01c40a28e4b01ba03140c88d7d001e01bc0968e4901662002096d40b03fa4eca059c21110d501d672780051c8e01c400c8e3f00ee03740c88d7d00ba465400180410fb2391419b84f080e3006471f807701ba03140c88d7d001e01bc0438089010a02cc000800d1c923954720807104420e34a0587e9276242cc40b85c3025a60342759286800b01d472780191c7e01dc06e81911afa01746b181671c9609341dd80050fd21fbc3f88259107a21b47218305037207840f38719115217841d180850341001603a807701ba06446be807104aa0004002425987963932126c1671c9601d472780191c7e01dc06281911afa01bc1268005037a07047208e5904aa1fa48c782591ca65e2472e8eaf066e0ed48b6831484b3006471f81c11cb2393c39f873708f61ada12ac077003238fc0dc8e430382396406e81911afa5bec03c8e51304611dc7298e191cad00160b38e4b00ea006471f807701ba031c0c88d7d00ba22a48d6919529e61fa442580050a5a01e412c845708661a3c2298e52849b006471f807701ba06446be8087010a02cc7248e411c4a213a0b3c0751c9e006471f807701ba06446be80fd1c8606e44278e4d066e0f240a28087010a604a0a2c0191c7e01dc07e8e430372037406381911afa017445491950fd2000c021807924f6227c72884651cae14b49808e5280eb393c00c8e3f00ee037406380c5017e06446be805d04e209cc1368e4b1cb6391472680fd0792390c0dc8075115246b43f491a92df60514728800700061f6444f824f0a5a246472983f1250101d600c8e3f00ee) (q (ReplayFast.packedGroup 6 0x5ef42f185df15f546fe43c94948ac315842e651bd8bf2049488f51ab8bf24cda463c70b0ec5158628688c725d215828d3c75b0ac9465e37086eb19120e745854d65821e606a0c2c113030904de09b8d64a32b1c64ac149d78da2275a434c78710d146460db96d2915f010c45741a981de06a2099c1b90265463e3bb94dc9b7b118c6de518d89565f0a8c4c0872ead45de26e9710804b1d7401250798b36587a76bc27120f1393e2688ed690031f1c72742018f9208021b9c373100145ce2659298a2db0af4aa746698f0e19a28a0c2bf2281156e048855aa2cf17ccafa515d8bca5ed28abc5f3273d451e06f9752a26700f4bb940318a5e5c5200ec0310039426e2f7909a9ffb1f147fe51258bce4ca2732c0831cc9061e0e58186a24701948a351118a1a55aa887c05f2b6540de3c09036804b144cabd401d803a0092885c399070144262f49692a1d717bc91f50d18c52570a864c5e92aa542e62ed942aa1371f24a4b508381363f6267dccfb0c023412839d0f309810f362e483cc9f7f06f4bb14fb5858255327d3c5ef09792ffe14e884d17fe0364aab844e9f470f443dd4dcf8eb2373a1acc35908c2602a1acc35908d611dc714435986b241ca7cec5ef083612f229ac7c70a693e6e2478ed89ebb477c33e4f5b8b72127cbff4f2f90e60cf278dc6011c85197632b865d2aed1b4e369871b26353c568ea94fe9e1313e43b8857b0bbe1e54804891d123622f446197db29d214fc281804d03720474077881124b93bb639b8f789d731bd4a354ea5a46e02f2743c71d240d390e0ee8e4284bf097c1154e798eea398e38f90c921dd39763bb91ed29921f0272dc59f226539662ee81652b1d395e9f5879290b306ec42c4e558f0e112495a4e538eca3e9a100c5f10401394639883be9c9f1e048924e4d8cae56ea725c3a30e322442724c31924f9391e1d096f09c8b0e844884e43a27e5324b9a4e418dea54aa718c7192ad9301e215805721d92ffe14e866701b2113a5fbc61b2d21209617d882495071d9c3b48cf493af195c877972d0d352756389870d05ce1caa42cc08710b1200eb32902e8fa3197ca8847cf8e3e3b24b96869c8d430a6c11542e9ae7e4c541cb82e9039a0eda29dc36d258114d61bb8519865e1d6c3d4443d8b3a1eb21f7c79f0f750d8e46d88d5126623ac0cc863a86870c6ca46426b89de09ac1a183630ada14641f78beb0dee301a1f7c43d0a3244a41f7853517e21bc46cf8bf28a6b1bdc37a8d9f183514661bc85190ad650943e3830d2b223fec89c83b08a331c5c2b686cf17d62d0c1bc86f51812195c38f8741120e242447a88ff1d7e56ec11692c1177910f65418b3f0dea2d2a1f7cbd90dea14ec5f24363868609ac277856b0d9e2fa437b86f517fa2d045ff86570e2e1dd438f90c90e825374877890917ee17e42fe88ff0f062fe434d850d2f3d0d0e36783430c62467a1a1c6290686600c600856d1816177c3b4967304d60d8c3798c1f1b3e2d321b1d4870d9e18a460e87172f1e0d8c5eb83a1063a2b34af5965b0df61f0c3c384490e3a1f421b1c8f10c7254a21a1c26b2e4e2f1c1a18c1f06c61c7c5a686fb049e5c1cb9f8fbf05b60c3c10186391eb90d8eb93834304d6307c5e38b4d2d8e093c1b1872b018e139c18786311f750d8e17682e11f690d0e1a187290c523004b39856d18165c9c3c384490fa10d0e314826b180259cc2b68c0b2e4e1e1c22486f3183a0dd43678335045a0d0c3338dfb0d990d0e38b871d0e82241c48288f5215a19e43a483430f7909ae277862906c615ec29a8e31300609acb938bc684d713bc1b185350c5238c4c01837506c615ec27785350c5259cc39e826a868717e46fa965a84d7177c2bd85350ada302c2b5862907de307c3c3844904d617e4a44965a84d715ec2b68c0b169a307c33384490f0e0cdc135871d0f9d09ae2bd8c1f0de630743bc82f5060215b43b4856b0d9e1ef42768639127e250447a88d510e609ac33c8677045a146487e891317ad09ae60f86f3183a199c60584490f0e27544ed89d913ae1b3c3a786590686091c13586cd0cfa1ca4393840322321254609807d28fa036c25081b510050d0e60f86f3183a19643a887791816276c4eb85df0d4210f47208c13285638f41a14e418cce11243c3850d28ba17a497584af10d24d2435687290982074c9828f5a8d431e1c3bc889d1156128483b834318260494286886887df1de45a686cf0d1e093c38f86fb0c6243bc49f894109da235447f841b0d4256ec88c83ef0e9e304c21b8d9d0b71244e18c89129c630d8c2bd84ef0a6a0bfc5a645358ad614d43c086f5224e2f6417f8b3e8a6b15b42b58e3117d6302437b8c0716860bfc5ee8371224e2ef43ad824f0a6a38fe11691d09c6344a4718958517c938c629d82ff15072cfc37b8b4906f22a0a6fac50d26912a0ea3997288a7744a43678bd90dee2f8c59e87750e3e4324bbf436389de15ac3678be916825e045ed83630dee1bd45fe8bff06e22eec3be912917ee562438f90c886c71b3c6fa8c0117fe1dbc3c9891b10de248c47e95ed16820d8c5dd824f15061c7429d4e258ea20cf21b1c3632e412a0e5ff8b41066e093c5418dd704ca0c7c8e84a8386ea2a0a6fac4ef17d23004af68b410d9e1bcc5fe87171bea0dd435e8bbb0ee65de448e891b11ea42b471296230caa) (ReplayFast.packedGroup 6 0x19c73c90870a663c8a73cc6f71466398c4ca4591943601ac03392fb298e17e47be8a3d0b221f1492b86cf0dee265451c8e7914653df6743923b14713a1e03580691b524f1c3678e869edb195c36886769e97254c7a4c60104a64c4451e4f4585360e5a79cc5f90f6a16e4795c49f2ca13c4e97483a527713c1e3b1838f2ebd3c0e3b8877313d13b0e1cd839d15993b067619423225e0c843b08ec126de0dd42f9852900b200e4b6092dc9d87508c89783210ec23b049b7823d1d853be63af875b0ec21b24ad897cc9ddb44bc3b092849c6b016496e4dbd8e1a1c4c173975e9b5736ac6de8e349d87459c01c4ec1863e44ba3cec4230be61e7274ad0f32695168637b841f0b421e943dc93a09cd717d42954ddb8eae4d0a332c66504321a1a00cd053208a135c8228f771e16006470f4da1964a181458f4d95811a3ec269fce97032e3dda673c7610665207691e8d951b421b945c547f1a59e59ca360cd4f0bfa355209fd07d08c6422a058c05101620864a43813e84df042c29b822280235fdc008826e8d73020c0448e6a8447088c09741118c6a044232dcf751d2a06347a244d982ca5752249c4d9087502c60588f068293206444a840a816305241ba8149232602c409284931df24c52249c14904323c0c32d832d2326053c058812500a201943f8881d04c2458c06580d902aa0de476084931bb61b0435c8ecf0c4e34fc7bf8ce69a7f3dfc5d78d3f195e548c9d84eb78ece1da469847f18292196c7768487069a376c10c919308925acc781814f045a091c0368f13097a17a430e876d0fe2602476185711d6e2e6a789c2192d6605248c98449016204948bb8ef99e725cfa776cf0302aa124a769c4c909ea479c04c4ec3a0da1ccc8354ddb9e06196c24986b904325acc028945f248e439415f870e9527166c2f6852a903b05248c980b1024a3ce2358d0a10a51196ea43865a8d4f5664b5d465b82920864028832d0d5a1a9c35884910cb6464c0a780b1024a3c0c032973f23ae09848b19315019603641668ec11dda3b3c31386511da6376c40e8ec3152603c483381a9099638f47954ec3a03a3db240ec7371df23dfc761881d200d3be6299853120313b4e9c690b29bb71ab435881492326458c10c826101b2019402880b1024a032c76086f3065a1a9c7678627029e19448eb92470cb612447cd8ddb1efa3dfc7698f4b03162c7a0a4c1490d5a521c8eb916523a9376e6ed8537211a1cdc80f4ddba1021cdc80b435186a214dc298906086a3418c299906882930864028806506620c6c13080cb05d6376a058c21900a20194058835102923c1c198810f06360984a11968d01aa0bac334814086a30d447834ddbaf9a110cb3a435181620d4479c91d71bb63c4478987351df10d468c9916506a20cc279cc789063645fa058c0b11e0f521c6eb40b1a90e02c26f1c52f1e0d02c605886ad22ca475c6f14eeda142149a767c76301c714540714ec190d2143c9024de39df21cdc78940e38a2600e2058c21900a21bcc92386ad0d4e1bd403e92d90cb63c0c032814327a60524a43912d06625cfc8eb82612846043cb3a83dd01aa0504b6680e31f360f9489684571bc612e43dd80b11d223b3c39b8f3903163b02767cf491d9d3a467768f62816314b43e586291d8e40bc7b790292056146c05840e381aa4aec6f18ec71fde3cfc7fd80e31d214ec617f8e5ca71b00d408a96889e07123c9c68f031bae0dcc20d97689e07521c241848f0432098417597cd276e4ec48eb938d090612341668f0287bb0dd41ee53b7829e0cc2811c3a1241d3c0e8ee873f0e66408c39f87331e0640760d4901ca763123c9d853b3969a0bf45be53b1890608640a4914f066209846eb82eb2f994e366ed938ca73f139c313538da90e4e346eb939f09065f34198539fa2ca05247884ddb85d6376a9c6d38d290e45947c0814f20654e36241848d290e08641309165059a41ac0d49064a653194c0e48648a64b1984984d22d13a94c1612684e1263d3c9ea5290a69dd319bc14a870e9dc33b840de81b91e4d3b8677081b71dd1476e14b82c68d671d948ed465b8912614435980370cb603141314e33811e38ca8e0c0852381044626480ef022248aa97cc1cd0716378a972c6050b75493e92783e30406049a857d0a3215e4a52967c57d0af62fba09fc13f00fd4876258921ca58b0ec41959398a43b179430985d081c7011407182a5020a064c90e52c3a3460cd2274c103008a13a2945c11d10224a2a95dd2bb03554b06896914f07614afe6f18185019e17a48c69674a57752ac0c3522f810e0b3c8d64e4f9c9e48bcb8752b7852e5c1a95ad3f71d9112d626084b5097908ae14a822aa53312bc978529392421b32943c5a306994a062d1939aa4ff4e3c20d8700a4fb17f43e0527b8ece1c5cb915267850e0e0a1abc58b06ad42de43c88d507021d4c85b5263839e060a682c5dd1a0906768a4819ca4bb15ec6d6524981f24902921c76f0dba1e4a91fc5fd266d483646e88db11022514906523d8dc2368291bc7171c8d48b639492f08b77178c0b284fb0b764712914c06b0936286a55ec1650bba2af290fc0590d0648f290cc0850b6e134caeb52178a0a2552909c5e128354836b5f910aa4170774b9a51f383ba5a628f8d0ad2811477639f87331ed947567fd8737206915862868560a3a3)))) (q (q (ReplayFast.packedGroup 6 0x3bbc7db8ded020600fc08e88131e5119fe6b083ae8c3f16b42cb8a788c17085413b83af042e1dcc305856b0b52165c0a990a312a624742ef861f14e619fc9d78a71138a0e7c369467f842e09dc96f89c50e324fba30fc61f236a29c230fc861042e4ebc21889a12bb22712305c277042a182c33f8a730c3e17e48da8a7110861c74b14866728ba29a233fc2770ee61b5c3c9891b10de19fc538827700d6019424d84950d062684b1e9375141119fe03580650e2e4d9c119461fa33e1bb44d0460b8ee601ac03380651bd6229c2fc806700ca254cad49008842b09dc03580670cfe182c10a861f12da165c6f594c70bf23a1c91d897c8c3f0194035861f0ad6085c3b983a112920f1c444891f0f261b3c24d49498ad6019c03295a88c3f085c1d087e12145085630582170cfe09dc2b890a3124e223c4a78953042a0e84a5b4215a1c615c4851891d117a254c55085df29d20134201891b118613e429687730ed2034c0678949298227a4281853d07ce085488c861e842b01a4032805b1c1e3eec10a93c92f3527a603580670bf218d47b4494f8cfe15c430585a92982034406783b72019182e33f8277042e019c032894f0c1656a413b867f042e253c1d08d970782221485687352529182e10b83a10c15253e17f89588cff09dc1d7867f06f20ebc10b8981074227a450a81d702a6253c512ca7901a20304035806900ce26d4189824f1dde3edc2998fb8942b27a410b898101a20304034806700ca26d4189824f1eae07744a989eb8b5205624f4c21713cf0bfc4da494f842e01ac0338deb0bf2542a33fc3af0cfe0de454f467f8ed219fc37a86f313022a644da85e30e2e391c10b467f80d6019424d87690a2e16b42d4898112a60514a75867f236a2a6233fc2170e2e408a305c56b0b52428c4a9892703ba47fa13bc3af0cfe004c4f385f92c96182c2d4806b00ca253c13b49e78c1616a40358065129e27ac4f489f713f209de24d877112c21b3c3c9891d117a01ac0328495080609dc20c89e684ef178c13b49f786f20eba4f5c60b0b520ebc33f806b00ce531c743923b13ed253e30585a900ca019c453c1fb02b1182e10b8953129e14b4305856b0b5a168c4fc89e71b261dc42ef84f913d6247448d8925117a230c47794e9009a229c512853f2dce140c0ed9276914f18044a9460b8c16229a4f5c94f12a60ebc2b68aa111822494a7f867e929f182c033806513d2165c0ac460b92a60ebc009806b00ce075c0a9860b13d2592ca638dbf0bf2279c12989f9201215ec3b78fe713ee23b46d4891f22dd182e1d7815303ae254c305867f86f227e2305c06b00ca364c2ba891d124a22f4477937d13d64d4cb3589e68b2301ac03385972da90ebe1d782170b2228e433f860b00ce01940ab895314b6364c493888f03ae44b4b4c8a048c1728cc305467f846a182a2c8c3af0c16164453282358b4608d21d7c60b1456085c2c8894f0c160344067806b00ce01944a9948702ae057489681d70ad6165c50a83af14f20e64782902b078214dc33f494f929e254c51cc60b145716a411a494fa90e15ec10b860b129e28ac5198f030f2a249c447912d2d322822519c597046928ae0eb8538943f019c032859702bd253e0338065129e13e42ef857b29fe247445e851f29d201342968629019e03040338065144a287cbcd87eb22ea055c10581891db6047408181051cbe068c76f4a259e06402250fc06b00ce01946dd85371c2d286ea5c81e29397190ca6249a7863a57e24cac22d14c227048e3823f14bd253685d8ef68c17521c305467f92de3f9a306c5e31495182e11a853903ae164497e801313c61dcc10b856b0f2a249c44780d1019e01a403283b7216219fc7098fc12f120f122c8d4e30c16253430685910d9e085c0098a4f0e2e265494a89430fc658d43a0499580d601a438e871f2fd62942305c0d1019e0edc10b80d301823764189872b0026182a4a6d44d0c1b085c2c886f501a2033c1db80d30e56030418984570c1701ac03480651ff640d48158e131f820bfc17b83031cd116462c8806700ca16b40ae459181a2033c1db80130b2201ac0348a4f1bb240ccbba8a508b2316440098a510da240ca2c8c06b00d2272a24cd79126290d4603480651c710c06a2e875d269109de2b894e8842f286c10b82771e96165c512427792a609dc7a48a2484ef01ac03392fb298e17e47f48f7d2cd9085e50d8217144a163c2c84217943616a424c89a7147a034c068806b00ce287c13b82170d1e1c7c39590810a6e3c8210bc60b0c1a1db451c82170e3a0d4213bc0650d9e48a210bc06b00ce085c78f853720fd085e51c879512461f8c50d894d00d601a403286f3146626548a18301092a100c862821704ee37e21a8c5f901a2033c035806900ce199c3668789076e0d447874a1f8932269c99b8a3c934f286c06980d100d601a4033915b0b4e28e439585910eea1c7c51290811e423f9429b86951cf2423a24cca1b01a6034403580670ad616445128499147a456c7918a390e5614bc29889a6893315ac2c88a25143601ac0328571143e28ac36786e10932107c5194a2b8ad616445128571143e1ddc3c9891b215a3e6c302947514553e6e0358069240e43bc38e8a390cce1b343ac96ea9e4715ac2c88a251436034c068915b14721cac79186db13293c8e38f877700d6) (q (ReplayFast.packedGroup 6 0x165c2b58019102603040bf9336818300ac2cb812906ea204c30f895301a6034406786250c0244b41dc90308057204c0948375046a0304015806b00ce37ac00c80d3019e5f120bfc5e914d10306094837500ca019c0af812900d201947ff83cf205d00663698235003100a610a8332804f0ccc3b08ef680370ccc3b085248033204c067806903d21dac015894f0032006c13e8275004e369c0a98fb8804f01a403289612c59006e0328069025200643dd83d907b6596440981e90ed6253c4ab801b0052009c1228683018202ac262402780ca01a409480190f760f641ed965900ce0f4c3b58813019e034c31281e9129e255c22b806b047e1bec34780271ff609c47788ebd1f8a040c0e08f1d09ae088a013c06500d204a400c87bb07b20f6cb2c806707a60d7c3b58813019e034c31281e903ae00ac4a9802706a2122c8968331097a05fc4618761093e17842e7863b11d623b446a891f04de29e484c8a8484df3c0c3c8401982520dd44a788130ed607a44ab87bb102600ac067881301a618944a9896b04ea09c484880cf1026034c094862512a6115c06880c100d2019c01391a307a21aa4187835f262a08fc0bf8ee100321bec347865b04de18d4773465b819e009c0bf865b118509be035902b1e7e135c137401980d6019c032801892d701a47ac80e700d6019c03297f292af034c0678069004e189487e832f02fe1d842e78a691f9609b47d4494f92ae04a40328375129e37524abc76b1026255c0f480d3019e01940138153225a0cc40bf87610c4a173c5348e1c92c34b34094495790261dac015806502520dd470d402bad8600aa4a7c1d7129304a4033806506ea055a3b5c06b00ce1dac6f5456980d6019c2b4476b8ed61646094806900ce0dbc6e785908ed7204c06980cf0c4614342fc89530252019c2cb886906ea3fa450f876b03ae25248048ecb14c12526094806900ca27e454f824f1f820f3cb168754918726043f389608b770e742dd435182520d441ea904c914f093c36d875483d304a41ba86c683cb0c64125833c815b07a405681e4902728ac369c37502511b1e094806700ca07e40ab45ff8b5617fa33fc59f0bff04a40338065040e057a2f3d6c329d114763b08db68933179c98e43af911e559213bc1632d2d085e2658436842b1d8429441df93621bcc4cc412ba0e23f5434a906682530ebc1b583af002604a4095837914ad04ae094801313c61dcc3c7821701a20304035806900ca04ac52786e113321c0c18982ff1bc2406c7de8e11045a132c12780eb25da4312095c217002604a44f189992ef20bfc493888f02564dd48f68a008257085c11f9565137d04a613b812903be08b424c812b0ee608fc10a841f0da617fa10ac21700d601a44ce89c1042a1bb440387191cae536c38e86f30d8d04ae09483af0a3a126413b85a30cfe1bcc37b8a9f1b7e04aa24cc129075e0de424c928714c9203e2ba8f1489334a1c24c46d3aa762a4c871449984ee1dcc10b801b0052077c122829f075e0de4116812901a2033c035806900ca297c4ce87170dda5de417f90c5132a395c863891b124e100c38e8655215a223cb118495076e12642d4913f23da58fa33fc06b00ca168ca3244ed8ee61aca0efc1df025209dc1d7821709da25ac4ce851d05fe0e84305c7e12ef117fe03380650b460562095c3af06f204ac512451d86f22992276c5a303be033c060806700ca05641058ce72dd5077e09483af03be0de41998a650ec253ea0efc1df025209dc10b937506661d84a7d899d140a5de41cc87e0842b50ec4e041df83be04a410b83330ec253ec4ce82f91381077e17781da825309dc09481df042a01ac033937506661d843ad84ed0ad615c42b294e089db1dcc3ca821705fe249c447891d10f2085ca67898f282e261210ac27703be1dcc0948215045a085c17e82ff130a08fc4d592972189077e095812883b702a4165412b875e085c1bc89e6825308541d7821701a20304305812906f226d418985710da6054c095839f275e2612095c2170fc253fa094c60b042a09dc06880c1062606241d78013042e01ac034806700ca04ac1278eef1f6e37b475d81290a6600fc08e8fb9102616a40a987ef12a63d5c0ef807282570344060831309f21dfc0c483af0026085c02d812b0ae21b4c85185a902a6247448d892712a622f4461888f0bbe5f6c28e804d09da092c33f81db01d617fc03941db83b60f1233fc04d00d6019c0328e091b7204a408e959304ad17fe3f487eb22ea047400685030bfe22a2276c06b00d201947db8ded1eae039c26592ec82570ebc1bc80d101820c4c0c4801300d2019c03286d30b52054c0958eef1bda3d5c75d8129007e039c407412b8ad603440608313002601ac0338065025636e47568ee51dfa00fc073827500e63c043f4848b1136095c77d412b849609244a980d101820c4c0c48013042e01ac032812b025213b47b28ec51c12077c01f880e89db254c10b895700b614dc33f81df09da55946c444ed8bbe13e444388bd0a3a2a8402683e709da462a369c3af06f2145c10b806b00ce01940ac81d703f6254cb6190171dfe14dc33fcfe712de0f12305c215019e01ac034806700ca182c30f867f1bd6531c4fb86d3153e21a40ac81fb22211b4e305821513ee062413b80d1018226d4127831300d601a403380651d76) (ReplayFast.packedGroup 6 0x17dc583952716092c1e2fb8590960b4c3c5f74a9f990a549cb188c8694e323543da87b3187a308c6209379073613ec2fb84030b222ee229ccc451a0e549cb188d0c829b20740a64381a74e341a0a6c14d0cba2a64278865d1506474c48e88f10e2e0e02278c4f114e22c0a1c0ca8319ea32fc6448c451a0e14e418c838095332a0c67c8d15189232346858b0f09e22a5e38b8e48952728f4534c717288905360a6856b0e7b296c532414d87622074381873d0a5a41ac0a6903294cb1f2c867414d82a605340aa8f811e22389c76a80e71b9529860859730943730f42ed8c408e7b1c0c40e8a1b0cba1cf44f48a6115263122530c56b0cba0ec4b13876d0f26249c44783c1142b075c76a819703163a847a68e8325d2056239ec703103a286c32e83b115062994530906b14e22a4c2d78a69142a18a449385ef0f76223c320864720de3e040dd80ef099a13d445b883d03ce1cf41df4a1b8762286c8358a5b1a312a4e67c8c8d1a164b946814a859a164e146814a7998824e1461f49e993d22c0a539cc491b2e30b2538c5e30bba33c2534c92d11e242b448e8a151a1657446814a61989231045308c3e94cb2c3c5838b0514c31814acb4a5f8e4e1ca406d4a5b8be207ec97781ad1d06061c0ac4a1b83120ec42d786290be207ec97781ad1d06061c7138ed51e223e04073803f0372286a52bc727294213749784a518c0a4cda33fc67f25e1293e3b3943487fb0ff488046c78aea1b1a525cc430bb23102522c4032189290632e8cbf161634340ee8a04822f045c99e8038947b2b4c2ee8c408a532b8c2ee8c84805314a4014850b0a1208f411b80388cbb5fa432e8c7094732bcc6389725197528ce06290de945705bc4be4a258bea4d4c292850b03d5287e74b803d01be479230fc927111e247443c8c87197a187c6214a15ae9e1e42504cc89073232fa1e8c3d118e20e7c5e545358a6a3232502cd15197e5e646224a018eba1d8494949f9839a55424fbc18110564dd24f4cb0f0ae22c12104c2090ca51ac63b886b28027004c35849e7802638ca4f1c0131b29272e0098ece81c7004c07146a780261a9a4e2c013249d27060098ec0826f004c09b49bf80264b121a0c013068121ae009886a8543004c15049b58026357a4d8c0132bf510a600984289357004cb444071802601c24d0c01327892676009971e824f004c093499980265eea4cac0132a91263e009968a9317004c6f44985802641d24c0c0132aa925f600996f292df004cb7c496d80265a324b5c0132d9d258600996a492b3004cb65434380260d0a1d3c013074d255e009965492a7004cb3a494f802659724a5c0132cdd0cae009832a9293004c9a04913802651e2475c0132909230e00994029183004c98341ff802607fa45dc013253d21d600990d281b7004c06d4039802600e2409c0132141200600990a48ed70774a6c46d382524c7a363c5fb1e291aa6bf28af307462f6233fd0f30d9919761cc839d15e5196e96d85d08c3f427c1df828705de0bf4a3d8bee8bff4e2c3a5943e8bcf3e1c6864591815258740d8849f2a6115a633396e489e3176c278455d8bee274a1b1c2870e1d063e2fd83631b5a4cec45d818f2bb90d8e0ca83632ae114e66838cbf17e2176c9f645358dc2322224dc0a90591125e3708c4887d71b8466143db8bb644321c0c399123a249c43c888f07020dfc1df8165050e0bbca3d8b0a87a708b429d43d187360e645ec41a1882610940d0436f852e546c126435f80aa4dd21acd6af06a303dc188434b980e4462149c4e724a509d625781910e22199c9484223a69237f43ae822284df141c129c1772e6d08d64e59352844717a425781912eba174210ac22d26e907a600980e32e5600e20d0c0132e6e05f40d041df8ec604a6009925a81a70bf459f40698b8601a2060d3f52b5a4652035c287069501a60098e37268e0a4c0714067882621d2032c55d0f12115200cc0fd1f09004e094801900260ddc2ff40138032004c03281290b5a14d2009c013003204a41bb8065065e094c2fc856921ea254a032c12900320ddc00c85ff00ca16b409491290032094c8af895280cb00642ff825312a604a489490e900ca180403340658032094c4a9806b00ca1bdc341835921e9019e0948019100244a4539822d2e5229c202dc3750f92514200cc0c100ca01ac03481df09361b3c4a980d308ae00640948067042a26742bd85df06ea057c02d81d71bd616442fc81e9222d0856776812883bf04a41ba80690b2e00644d080d30ee201a40ef84030ad6254c00c86c70b463e4c4ce85e7118224943c8841b0dc226aa0efc56b01a601a422b806b00ca125c2d1859700b704a41ba86c70d9e254c3b2801900b6252c4ce89a112b23e4c3b884f90f22247445e8aa10bce013408c9727225a262c4c79723122619cc1f5865d03be26aa0f4c773131505fe8208fc90d324142069c019136903463b091a680d359a400cc01900d24bf2067c5f9040101a603480c18252081c4a4406981820064094806700ca01a429685af06ea0572034c019148a030400c812900d601a403380132d8a033c4f1836f1b9e46ac9b140cf92a604a41ba8773148214e40eb90090bf215a419840c180320304522858d1b7d0306060812906ea19fa060c52d0032254c2ba801321ea4cda015ca971235006609497270056))) (q (ReplayFast.packedGroup 6 0x21e48e28163035a075c7eb95970e2e17e4a228d7f0b6632ea181c0cf0036061414584970a521c5c4e083028a5317d42b5935326ae296c84a43038f2e249c44791610e4a1c8cacb8c2d13ca27840c48a730c5e47b40dd830324e90a2e40e85f51382311450291d303ae24748df81ac830b006c0678c890a6a061438b8c2309da467c294826d8bf208c62839348830b14d40678c230ee60614644401b819e006c4e0865c807702a4512401b819e17d42f387730f6627a45048399073600ec2b5801a80770c64a2085f50ee61b848ce879722c2565c48e891b0e3a1c942fc88f510f242b44378305221e286c522850726a635fc8928ef702c60fcc25b8403070e06cc33e86771eba021c108828b02a219644a9885b007621143ea82311d6a0cf413681030e0636ba522ca451a11286ea9386051436343c522d7930cce5cfc8e14a1b8bea4fcc9878cb89413033c2f389e90ee614d40c2ca1b0ad628240c28c84943717d400dc01b1cd608b45224a098f2e246c85695972a4e181464393f3190527a64e08a088bcf033c6118399138230b229cc7c928a508068ce91610e3a185a0a6ca1b1ca5033e0a680cf0402312464687790a72220431b45619532346229cc9470f7e3b2438e92991a2d080640e8201019e053429c876d14c2158461e86371102251c3df8ec90e3a4a6467b4561829a0804067853914c22a0c2b885e70ac21db438b89e91102251c3db87bf1d92178c38e8a6893d315ec8e2816313d2178c72949e993d258cc58445618ad655842b08c3e8bcf15ac0a685e719fe15862f2856094c315ac640967f0ae217946418561ac661844970856125d20fe42b345398a721e5c48e887914c22a5c61e977b233a0a1c67b866703212a5e8b0871d0f2e247438b919d2ed629a694c8b0c94c321e46228637a38a5dec30fc1630b6b0a1c6e245399912320457187170bc65112100c81d04010b5618c876d215e428c7eb891d1236249c3f381bb10f221bc44784db2ef60cf48f680ed05a908060a685eb14d215ac10081f906ea06cc7418160840329a41008189019e05342d885390eda16d461e8cb706321c5cbcc84ed2462474c8cf86370376136c48e891b10f242b443791c5062a298419f45b5829a29a42b885b50af6033c1008a97238a058c54f861f23a52a7e2f58a9983f606b254bcd8b10f519ce38e86728b6b15acab085b5187d14e62b58cf5140a179c8cf81d70a7129a6100814d019e29a454b85eb0f2e247448d8879215a2a6454f8c3c95331e5c48d90ad123a21e438b94450bd6177c54c8a9fa38a44fc0b185f92a96173a54cc19518852a5e8ce91611a261c7494c4a6984020534067879722c2467448e891b124e1c7443c886f111e1db433986172ef60efc54582ff05fa212230bd299188d08060a68c810a6a185c0c240cf819e0804646839d161d08060679197019e19740a68201073a2c0c3ee856b13d215ec58485e50f921844a3647f18e3a09a62fc8300840319743da87b3191232041348200819f033c646839b17ea0e6466183e383f24eba067c81d029a17ac1f1839907361f742b58a69019e07e41ba936f036606b4b4f8a970fe22fa254bd80d248129a62b596270b6a558a3eed5970bf2458438e83008ce74a6466043e3991232041f186178ad615c4b3f8c830b6b07ec308864a87c71ed43d982018f2e4dec48e41958f9244aa0c2d161233a1c7494c8c8a829b08040a68c8d161e0e7454c414d903a061410084f1029a2a0c0ca83e30b6a185c3398cf1152e2c0a339c76d063213c438b892d215a46e476487bf2ef61c74143867309e224b485684fb1ba2432a30bc56b19ea341c58585e7157a1f242fc8207272516d60a68201030a065427883e30ad62a0c61e9561188a3104569871709f6081c72c85398bf2192a1f1cc8907b71c5c729419589e214e43b9819526361e5c48e8879238a1c5c1c04195af5232220c2c201232e08040a681850ad609a41ce8b0313d23e2458487c9032909a62b58c812cfe15c43e48c83032b0dd4103805b07c64eb430b97ee830b08040a68185073a565c92a9744830b080413487730f22247445e814d19022b8c6428dad032a0dd419881850e063d1a134cc23073a2b4a100c81d150608041348cf91a2a31246468d0b0ef21c5c18c84fb0bb624b43ee90ad237219543df96a106fd09a6100814d07b60dd41344539988a286c53443db950614e43b98791153e0f6c3b98791123a21e454191c50b6a33c43f385b3221916d618c87730f22247443c837f050e2a0c91887e70e3a16d4b978673af2634222dac791123a22f41d985db0b6a19cc72943db99020f6c6424a9f923a235445e8cf51a0e176c27d83b3288a100c58397508a732a0c6228a1b221909a62b581f9066a05840ad90db030e09a2100c14d0a7233e46248c8d1a161de41cd831909f62fd4582893f1282235454f8873067e049479c8200979708b49b74b05aa4e58c46884a9f99f213ec68a87b50f6623549bc8a7188062c1a29cd1d3123621bc0a6853914e21dcc54f8319067e04946cc82018ad6080468c9733225d2a7e2b580cf2cfd29c62b59561019f033c8cf4539829a474c48d90ad0a7224743da87b314e22a7c1cd8b0519e22fb494b9378960b474c48d90ad160a549cb188cf2960b474c48e839b0f6a1ecc9bc84fb0806246c856891d11aa) (q (ReplayFast.packedGroup 6 0x13fc3028e589b1758dc3b14d8983ae17e43284d7f8a1a1844a484d619ac2177c2f18b2e9ac334ac2f08b189abf165ca484d3b8ee21dcc62b4d219026543a68bd3152fe20eda50ad345142934160b9803899f7371c98a8cf582de0a6406d4cf382f633cc2e887611f3133ce0bd85d299e307cc3284c418892165c6208761159304ec7cc8dea944b2b2451243aba8aa0eaa223c4470bfa417a583cb0715560e7c5524c85990a2b2c1cf8afe990b0e841d18be49903319c2bd8c5098870e6c63c41d183aa07442b34c418f0e11249224ae795ce31342f08ad4987b1d943b6941e984755fc40046b78f0e1ada603c59b27352c265848f9317212fde01a896c97e31c74a5d4bef8a1621d2231c92d215a44fc319920e85470a8c231846d1c512a4e32f8a9297d3421449f4b3d8eda1efa584c5e30bbe2ad2583c3a307422cf2582c37512d92b9e2f194bc95c7038c0bc930295a70e741cd8aa495930e641cf8bd495833be42258952957b434469085db18192a7e20a8684898302842604a9980aa06ca54bc65f296a0fc4a9a4a798dda29e2549c4230d090fae2f083ea951f038c2e64a8590265baa293c23b0486204c2934a798dae2dea539cbad0bbe2e52534c6eb1b492986966864e94834e3c52086612cad0ed6a0e83b494b72f7c1d18af89497107ca9d4a45a7c22c52520c8750cc60d0a51ed0c90c4928e6367879c8417031c06b820a945f0e7c1d08ac8944b2f8c1cd8c7a943717642ef8d248e7b2a3c39e839d07462f2250acd3b1a8d28262868bf6845308a43884a05818656ba4f4c3a115cd2796517893e93c3107405384be87575804694436587560eb406d436186c20d941d592b893630e7c5e949a787e254ca471c5f30a4a14ae2f98813084a14aa457c625039e174a0acd7e302b12116573860515d1026e2f48dcd0b9a026c0714791897a238c260473d87422a3a39cc5db0bbe328a396c1d501b5082610480da8da7139c17080da8d8f176436346738c023c22329c39d157918ae17c91ec8c2f1f2410390ea8bcf179432945b38bc6176c5934591ac1208122b0c3990ac10fae300876507d515869998927111e42c4287c735077d125e38e90b087d75c7439c88f0867318042ba8338860b1bb45d542598dda2ada118c3a12ed5061628789b08237006c18e912f0235053639d872d2965046e08d801b030a32fc1f5871715e605343548e530bba32ec8e9891b215a48c47648672830b207400d811b030a474c493888f233e17e4918871d123e24743b287170e3e0c143da83bf05fa0bfc24b823104b22b042ee8bec84b309642ee97011a11125e3da97e704b25dac5bf4305a7da39145608259ae022c320c2cb0b074220748e99231124e1c7438f888f1a260efcb8082fd17e105368e9891b215a48c4764871d2e02330208dc01b063a080440e801b23a6246c856831d04b20ccc116912d030a05343b9913f218a046c201852d1cd6167c16a411ba3a6246c43790ad123a23d411687730e2e3b248628305218e100c32a87511cd63bdc88a811b0a0a142412395351a01096640e801b063a06140c4814d23a6247449188f511aa215412c8cbb196e1c5c27d85db26723d7499a95f7197a100c65c85f126ea16441168bd90e062dbc18682fb0b2607ec1429021115e3daa12cd1d3123642b494a871d124e223c76482591a125c042a28bec84b3246c8568ec90e2e4a5438e8927111e247446a801d2a4e09641df84ed05fe176c5bf4259873e08d45f48bef17e617c433392f10e1e127c2548299261607fcae64235863a170c9a781730da5061600d8259046a341c0c2881d233d06162fe8605030a343212cc01b063a32fc67a82591a0e08060bb820084b31d942ed93ed17e220745c392311b3e1c74b808d128403269c9cc81d51bf9053600d8c45092e1c5c0a68c2d15a60e848e98e53124628f43f185b31772465438e871f0c2d053662284970036053410082358a0e37fc18e82352bd60962100c7170bce1db418e83331ca608b452590c50806167c735414d988a125c00d814d02ee17ac18e95eb0ac20802034c177063a269c03481d52731053600d8c45092e1c5c0a685e7985a0e7c5dc85b3a4621c7438f9701188d161e1ce95270bfa059485b893e8a6b161c90b4529873653f21c0c4b30e190b5667d85fd0c0a33f20c2d3f319fd033e05481aa8037033c00d8d15189232343b3871705aa2c3c1ce81851a160e0449685e128ea34421c0d0ad237244fc2fc838123890b5606789c105a90c0e2fe94f085ab006c66180cf191a0b542fa8d150e2e1d9c62487790606141c77b852903ae06cc0d684b702c644948e285f925c514a6a8588770bf20e060b18d7e8607342c89a8a850bb234442cf8a5a85ab0e644e08cc28517062c8e2401b903a033c4e0801a830b05942ee943080370c0c145801b019e06142b582d50e2e15ac9a98381233e394c3158d052e890e062f68db70a561d84201877323be431216ac3b1161628143818a14830b0c0c3b9828b030a006c0678791123a249c43c888f238a058c1c095970bf235fc3b28717233a28e48ac82d487032904a3a838086070a2c0c2801b019e311438b8497060615ac569876526a6310451e8abd0bfa29e49f88c4286070804549428b903a033c4e08303019e006c0c2828b0a5215ac9a9873c8a531dcc2fa8791123a) (ReplayFast.packedGroup 6 0x55c0f8820314be2ffc38742d5a8463834380837506620c844a4870106ea0b52706c37506624dbc070875f06423be4381868310ea12b4b6649399e9624e2703ce0d08ee11ac7034e0da026383231ec63d08553d5e9b6823f0ebe1a1a716c0591b2511b6716847508d9207e7ab846f103d3d5e710846520b13d3633381849d4f06e47c34185921a061401c4e3b88de11948084e2d88da11ac23b8e2c9c5712f49c882a29ac7046c5c54d198c022e12236ce2b08da11bc71d40e19382038240fc4591c4516beb9f8d632e0d0f5640f8dee85ab44b42a4801a827f04fc3498695208d04fe7e286911f9d03861ea83751e9a0cd47ae83751d060eec7ad924900a2436c05892410f721f2405f8a050b5e3464070881d256208ec4b6803507e207a416a813f0dd6548a070d08b2ab23a9c8108fe31f1a06ec266808305a201840704f4d87aa3d74381870126de0f7ca2383d51eba0dd47ad8051248208ec34187b90f9225b450285af1a3200d40f482d52082116481d4f479b021a021eac3d526dd207e2328fc487ab56541ea406f80de1c3a1efd0f30d564d2a1eac37507a90b5616a904c87ab0f547a383df103d2716173829c903f0dd40b083d51e8e49542d746818e1e1c44048812887ab0dd41ea44eb8e32207a1eacf5707aa0f7ebd381f11ef90f563e38f5707aa0ddc1ef8f4d288e08ec11f8681223613ac387871309c227127a6c3d50dfa199c3e3837707be080cb9391371e723d34475823d2faa1c5638984ad12a50f5607e93fd0e2a0f543814715847e3e221eac0fd07aa07c438a4f89a55e5c1a38ad727226e475c3af8f89255e5c1c38a978d0df93e2611f92a10e1e1bf4048872712f93d5e1ba816106ea3d5c38185af047e1f24a438a909eaf1f1c7ab4e2ba0f611e47154f87820645e27c2c2bf072d3d5e1ba8f5707c13df68a78f7c9f031a0c6c940e181c2460a153cf951cf60a9c7d74f5d86ea3d727bed6ef02b93db6331896c9b2757cc2154921873a364a31ec3f10c791abe35789209ecb3d943254f69a4da0c744e54f658bca58221eec0c5018603ec1dc83dc9ebb1f1c19a8f5ba49250b27abc3311aca055a7a6d16525ba508c0118f39024e40da002c03f007a0012704ce0708b238226d5c0e703cd0a8e1518daa9e97016419a4c238eba1d646114e1f9a8618146a745498a92387c23290449e93178c2ed8b2a9e8f0dd4a344f3981b246da3bfc77f295d3c8e1ba87c70b5a1ea43ad83309e431da448b88f9080e19dc3a7938a9e3f332c2b88cd49e3b2acc2ed8aae998b2bd42ee8cc695a72b4c66245b38b66348c2ee8b169e2b2cbc2ee8d489e232ad42ee8ba28ee31dc42ba931a9c934fc483c81589bff2eec2ef8bc098bb2b6c2ee8c5c959f2b3c6ff4e0f9c92383a13bc27703592fbebeb8bee9e1f1c5c1184f099d7600e2781c59f2dd638a475d852a94e329c41d94f019886299277fce831bdd3bf611f83331dfa1d7c9084efd847e50bc199894f0ebe0902765c5e31d95366686c83308b1b16349b04be18de636624d8cbe1073226c277dc24f1a993ade0fd92ef035a4ee475b97969ddf44fc6c48d969ddb03bc27a4ee586663b863af8321063e1a2c20a8427007136a66d495bf0bb6351a4dfc96b137e00e20acc5ed03f658840ac4edf8be6108c11d824300252cb66a385dd16593b3e2d491b508363e74872973b0fbe1252765c5db15f1148ebeb97b30a56148a2f3c2050bce5822762c5dd19bd3b06b9d84949d7708dc4a74bef88461b7c7148bef085d2526331887512913ade2f881fb035a3e7432885c9039e46920acc5f103f6167c735954102b1310e0fd93ae97c3310c5f04355a85e08fc1aa936d0ebe0c7c489868a9d6b108cbb74ead873e2b1a71ac4171c690b8e17183349d0f08fc36f4e7988464e5a734c23b066527e617d8bdc929b076c00c849a882f2534a20841712b126fe0b989f9137d398e8b2973f262909c61388ffa9cbf3b644b096509c6b0cd471a894c9cb31f2c895411f81de047a567c3a107322b3a724c3a1073e2aea08dc78f023508d693682349bdb1dd46f64dc181de37026c6c0e71b19252633189488d6f1bcc35b4e458e2e3db271cc5eb26d1376e37b8dda953f17a48c646638cc62a7a35cc0850d7138ce3b28eb69acb0d4c6b24e298a12459a713c5d91eb50c563bb831497ff39cc5ff48218e36208205dc1cd0175386e27392b29333022c4cc4ded8dca398a1a0c08f0681048e026812280ef06ec03b4dc18996492a4cad54713292606aa3898092b3256419a4b11a07e11648224a45948a15ec2ba8b1093d337044f48dec9c2f385c5ed839b18e5385e1cf8399179938465fe839f1995383e56883a3176d2bee52e8afa9bff30841ce8ad09bf32bec1ce8c789bdb370463a4a018eb228026f5d0f30979117e8328e2708be41726ecc7870ebe37644a94de983fe06b2171c2e31299376622586cc9b9f08b4a8a867c9b9717642f08b2695ab2b542f185db15b12b5662585dd15a936be3b091671b5d371656e85dd18bd36fe57e85dd19b936ee62785df18c936e660a85df17f936be99e8952992332442ec8c929b5b54042ef95fc9b5356fc6944ad38bc62bda554cad315520e8c59d4da78dda2d62576cda715da0e8463d4da787320e7457e4da5a90e2d626bfc58f1afd366635b9579280d36560bb93989b27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33cc60b866708312b0e92a84af23a6247447a90831c7e3ab4a2e850d0e3a0ce45618a0d1561420e5638ab51e22283438e92f09c7f19543af8e3f0cf13c465638ab51bbe2cba6b0cac51566377c5944c5d852e0ea404d931f06561c7405394152a6d2b9638e97008b1352ec210947c883317a4841409b852e4c6498293c1074d00a68e9892311fa2474430925501c20f6c2eb809b1e222c4c2c484192dc628f46ed80292f6e325c8cf8667088d00a658985d700523c443d886712196410411782fb2bb528f662e85e12191026e2eb91d3124623f4257942904ea2c245738ddb1ac2199c9788191192e1c74572920719e60a6c2fc809a84eb12bc283858908324494b9b81cf1479088e14b931704ea088a841c22b03223ab4a2e829b01c6420c52f4f119e221784a8f50cba19617642ee8ac6a19730342f08ac4a193176456c409b8136297a862d59517a1429692e90b903164dfa850c5071d5b51749a4871d2ca5325e8e9891d10f248c4b50977a95f70a5cb8087291a2d297657d8a5d1d592c9614b8dd0963f2c94afb8b1e96332c641ce8c96a1334c848f888f28d430ca435050978e3a22044a392948277164c2b382050276036a7a4c6ed16d114d629a8f49291d42561439614980b1c7438646b18d623012821c71d2f25263e333898e9bb71c7c6ed4fb7850e427275dd73f2f2508ce8e9892311fa195c119869b88b21a6a726cadb073a309a6edc6d51c991a8633786a095c717ac7db402180423aea365c01f15c519ae18e90428a131bc4365425f8cd6097a1d4c66d0751019e28480668b43376c2d043eb8eee0faa530c7c914c1045e7148116833b0e740ce508f8be237a24fbc9f7030501a69368068813702fc04d508d837e4862317c3990c5d2b8e0648ae2a1171ed4a86414d8f6605320f4cb8d03d1421e06c9324a087023495f499981ee26621b7c7db1016410c04580a306de0e9c982875f025205cc9a750859f321892515c035129d14e61ba853886df0a5c1b7839514da13845155081852e4c7cbf88a5f00dd3b4e123962296232f0c3f28bd485470a8c0aa8b10971b023404885d0951f258454745e781ca3b4a210c71d2a310c962f3830e84bf0c9412f413d827a056a208c421082225aa2bbcb7f0aee2e3232dc4af28ba17a412689d509ce035c32d484f852e213a83fc787130916be0b0815d038a0502115c4af28ba610c25a409d8b5e08aa047c09d0146297c047507d9dfa41d283dc2df062541e63dd81b303f61f2a555d76b155541d69ba94471efa3f5419950718d9e4e3a837c5e50b9d3e96b688fa4a0db2d1c2ef8b40a03f407c9d95069a88e21d41ae5067adc604a2831c0c32a8941861d09212a0bf015478b467f8cce19fa80fc2ff203d417625480daa0b70e7c15895e52ac9416617d82b2a08f1c6472b5041863a0e5cbf889f69cd30c7c734503b846e08f419689ca90ef0e6443b476fa88a1dbc35950218ed2245a80fc2fb17cd40761278ca6a0332db43728cb2a02f1bccb6c4c9d993a0e7458f50138e321c5c5a450118eba21ac34543df8de60f7a806c22f089d40261328dd72f05401ea088d309fff1d743864fe9a4fe0d727f3c2650b5e19927f2cd55166a07746754f1d9e3a17742f18b8e9fc73e6ca8e86b29e8f2cc458d856d16453c864158f469caf0bec72b4dcb8d9e4ac2596cdcb165938ee3718f20864f0c9c580839d18fd242e38c890a9c1338ec7044dbd866617dc3b0875b0ebe0c8438a8dbd014a12bc0f54d1f9a3e349c8fd8d2c9fab1d7c4a984270d153f469739647035d21364268038864f0e841cc8af0808301041934f498caa4cb2426c0e31e910e06094884d0071023e340808f02520e0401c49c58caa271234ec6570d393b0627389d49a373b0425e45b98b72425c27d8d1a8c3f5a5c30f909e9903122c88c476f8ede1dcc6404c7398f2177c6394a1b943635266a485db1a553e6e38c871717c53d76667839f18013aae7558be71d563d727c4d6992c16221c38e8879281e5c1a711c5eb2795388697584af13a9242e1cf890a88e71aec97844698e321c5c60e445f9f363e2222ec45f08ba3884234905888bb11cc22e8e2287bb19bc1ee4fbb8cce48b49fd87129f73416c235846120b10f7609483dd011e1a027dbd4591f63038c2e74fa9881e12b4bff4f9b87360e7c63f4f9382ee17ac28984b30ba53e3606c93729f132f5c1cc8be69f0f1a4c3488fd09efb19b4426c84d07510f76094870701960f72797c7790f7e3cbc4a0467b8cae19ea7aec3a115993d6e7cc97ee9e9312cc2004ac988822b2221fc3f9087e2752765cf491a4e177458d4cc59d96331228ec59f0a39271638989c50e1914962d285251e971ee43d44ec38bca504a755c3a3073e2c02706c0c50155371e3e287a88a3b14741984715863a254c4268714889f1d9c7554229889e528c9c880d904511c563af87148d7b0a7403743dd8cda1a0487c872a875312b438941f182de0ea46e340e186ea07c407083dd2e4202c435e43dd83e20cd49249241225a0f7231ec335047a25b2236c63d08d907c6070912903e12ffe256928e949b4a6c7a641f1ae4e07c216acec3149a2bc20f8c2d506ea508c0f89391066a0cc43af8939097e1c0434291410e2507c6a1182d506ea03842258335225a0cc43af8321063e24e44a98875047a1c0c00d846d0a9e) (q (ReplayFast.packedGroup 6 0x25aa114c71b201908960b290b880531b840144205863a2bea014c78f00520944112831d15f6199c33891d3123a246c85683db20825cfc10287cb0f76175c1198229252a44fc12a871d2c46461c52e87170d6108a68e9891f0eda3f8c52e950714b508163c7802904a219c4112831d15f60f6c82082992e7e474c48d90ad123a23d4333929b04524a5489f871d0bf24bc41a38205095233c406d43db8cce4a6c2f484af1d5a33cc3ac850708321e42128c029044a199c3c791d3123a246c46a90ad08ba09443e587bb2552175c1ed8aeb1b8637e4563839d18ee13ec2c4425188ba474c48d90ad00520894333878f0ce2094456784ed07420e6494a913f108a1c7475d962289db00a4128845d044a199c3c786712462467c38e97932e7e588cb2689e9073a181457c425188ba474c48d90ad0eda00a411286670f1e19c42958c9704a24a5489f84ed2f31094663b8b5f04a22b82295c45d23a62474014878f044a199c338873d1b2e48c48cf84ed83ae1c742fc92f12f265cfc328834688bb089433389ed28b9094638b85dd23b108963c78029044a09443e587bb08ba0c7498b8297101e3e34938871105be12e48ed445d80521e3c12887cb0f76175c895876d0f26246c856852b08ba2bac38b84ec88bb0944014878f0f9644ac3dd85d70a561db43c9891b215a11743b7452b80522b3c1ed4251805208943b68793123642b41288999164a08b438b90c684a300a43b68793123642b4128845d07420e647648aee88bb5efc764839d18f9094622e8029044a14ac3c783b10bde18a4be5876d0f26246c85686710df61dbc89f929504a25e623b7c0290eda2c6491887170e3e3b14359445d80520894295878f076217bc31497cb0eda1e4c48e86710df62b3c39e9231233e365c128c71d0bf2075c0dd88411dd23b541288ea1014e2a14328878f0df6046c741842b2dbe117239ec7671866308456887172e4914ae4e2865a844b1e3c014876d0f26248c47e82250f961eec2eb823318ba00a43c782250f961eec2eb92a90e2e1dba119c0291c1e0f6a112c0290ce230e41128233063a16a47ad89f7273108ce1128b1f00521db43c9891b215a1cf47778b1f0eda1e4c493888f123642b42a28ec91789089661c8671044a41049ba8d812282016487242298ce24104014829b1c1e0f6c3d8852b15a90896338811b163e18a43c780290eda1e4c493888f123642b437d873d07623df41148233077e44fc94a979920ca135c38e82d3037603b40318225179e1c5c45f84ed24ea066c76a423380521cf458f876d0f26249c44783db0f6215141198bc4963f30e43c780290eda1e4c49188fd123a23d433886fb1f362f2458f9041053614ac66286b318bb2c1c6ed8c848a5749b42f793750b3e14ac6e74b1f861a1e4c48d90ad0e7a0ec43598b1f1632403c2ee959c987317bc4e2822a95d72b3c1d083990aa6549c5754bcfa0ca1a647e9422584ca5074112870e979330e45db8ddf169d2cbe30f909728b9266614b87db10160ea404580a7065626047c6899896331dcc3c9891b215a2b8458c97be963f2f24bbf8b198cce325a563caf92a4e2b424e2d19f0eba5eaa4bcd2950fe244fa407c2971a2d1b2e14d89808343141c0d0911880531b8401446598cce17a41118ac3095e2a7c9788191052a00e436584c114bd12662f98507095e1264be084030066271433b428f851e036a19cc5e324f500a68e9891d11ea00a43d98e3f163e00a44bc839d0f6649540708659158e474c48d90ad123a23543c7867116324a6c58e83392976162438e84ff09f65e4cb9f96231382323a19cd29b163a0e7492a87b50f1e0ce438e97932e7e588c30e8c9b0c02203c0eb819906ea3aca19cc0e1240e0ce42fc8c9b225e1d846af4b19963e00a44bc839d0f6649540708659158e474c48d90ad124623f448e88d528922c7459794bb0b121c7c27d89c116312cbe6128b651bb6329a58fc0290f66474c48e88f5165e19543af8b1e965f00a44bc839d0f6649540708659158e1ed48e9892311fa247446a878f0ce22cbc94d8b1d194648c438e92f12f26127cb9f962327463272597d25528922c745b38e4d1bb632b258ec31d013525e601487b323a6247447a8e3f12f200a43d9925501c2196456391d3123642b449188fd0ce22cbc5e7929b16392f3e3b6927c963b474c48d886f215a1db43c78ad918ba2ba4918831923961c7419e8ed316392cbe3b6927d15b22acc6ed8b2892f300a43d9925501c2196456391d3123621bc49188fd0eda1e3c3388ab515b625e46ed8b2f0cce3174575923106321c748cf833d1da63682563d1d3123a23d42f4942904462a7c5618953158e195458fd1df0cf12b1e0c88ead052a038a561c0a7083a3c5a32cc0e124aa00a48e9891f07762b0c32c83a3073a2b1ca8390c4958f4954aca8bd28cb3115c3d991d3123e2b1c58f95070cce474c4918855123a218447a876d0f1e19c45628ab3141a101417d822f0e3a431c13f870f09e6196412382872c460acc58e867300912c7e48e88f5123e541c6b04ac7a3a6248c42a891d11ea1e3c3388ac7156a3c4417d822f141a199c13f871d048e588c58f4ac3a846038492a80290f66474c48e88f5095e17a456183a3073a420c71f8ead28ba143438e8339179e33cc20c50838bd212bc8e9892311fa2f045a38bd31bb6) (ReplayFast.packedGroup 6 0x17e457145b596ba559444290ad110e21e42da816322161d3437fc7bf0fe21f02158c6c70e360e6c15882f916b9142633092b7052e09041d4898106560bb4407409d987608fc36f8c530bc602749bb8c2a813b08fc36f8c5316ba0bfc4fe91ed1b3e221c63788bd0cbe46d4a7685090482312420184152226254c62d809d14991b6611f894c8d8f08bc5ae46958bf21844b0687bc8b1317642c48c688b3716343e48c3b0e2e2d7437282ff0e822414856932f2c1a1efa2c6c71d0e3e4a6463745898bb617746298adf0aef58142fb8e5b0b3e593c0fd977d035a1d7425b81cf15a914fe2cd834c8a3b247448d88d5215a162211cc7830f5504f635593fe80eb08e403a87010e061b3c5c591d3124a23bc09e8b8520fa1a0c88c8b8326fe1b1c2bd8b810b1a2dfa09ec239171604f42b580750d9e1e5c493888f0cbe14fc5a8878901c22dbc28e969916c24a8c1918297049a1d8c9a797f11e4d14fe11c8b8b0eda04f42b580750d9e1e5c48d90ad01c22dbc28e92951f121c7495b8b6080eb08e45c580750ad6125c78b407584722e2c7bb8f73027a01d45c2857b103a2a4c5bf423984723ddc2bb8b850a7e2ab434a8f7321ce1eac3c186d9149e28e45bf46958bc215ac2cc8a3b170114fe11c853f16fe1a462d294f90eb21eaa29fc577170a08e47bb853f1ee61eac3c18a4e8a7f177c2b58599170218043bb84f90c7623b447488c5215a14fc29e918f024a1a447028b890166515a11cc2390aef16ac09e423984722e1c5c28e91170244a428e87170aee4ebc5564577a2522dbc6b390608473038411c86f10d9e15da28ec51d16dd15de5b78b890eea1c7c7bc80c12c165ce43ed8b608a3b0c3459f82fd1ec508e637886cf047216645c08e910b562e1211ccf77171204f45c28e910e3e2e04a1287c7047e030203acb89027a2e147b98b8b0aea15ec5c08b7f00ea3ddc37f907d0d064d8203ac6cf290e01d48388dd71e2e4ac47ac92690aed04f628e813d047115de34a8f70847308e438089351eed08e65c48f731d162e0438f8f7927fe3dc42978f7525223dba09ecf73027a15dc5c587811b8d04f6745813d1ac62dfc0708b510cbe1e1c7458b8b0eda266c6b38b6f1f122d849978b830bb64fb459f8999049a090411c84ad13093a46314852d1d223dcc2b68b7f0c023dd4502861d272e5f8c0b04e918a5a18a42b5879f1ed63d6c7c8862501aa17e42968629140a3a427c8c79f1ed63d6c2fc856b01b2031c748cf791ace3a4439783131c7e274c8678b830bae17cc55693d9031e2dfa7b5cf6b09ce3d6a7b5c52d0c523d6c96b8f6e9eb718047ba4f179ef21ccc7bb4f11899224f2777c38b27953b5640b889b0a6e135cbfa81d89c0b16b4aae427b85fe0bec5ed427984f2381413d8f9e9bcf1784a774abf85fe2afa4fcc9f916860bf45b949f985fe27e213ec2f920b509e613c827d1bcd3b4e06c92209597093c5654ec596de4ad45c44ebb87220b7c68b4eb381864362060cb6f01822cfa756d33123ee0b1a750c6f10f4d393617f82fd169121368ee8f910e6e3daa21fc43f1099392626c8cb29ab7137c31140198592006416547718ee21cbc6ad4e3f8bd2274a3e7c7750f9d2c663308b189c7717c4211977c9bd737ac7044e2b8cc208aa5f4cbe90f7d389e38c8b4c9c4317a425797c09bf3100c7134ddb8e3a373e330945c9b271c6436d871f1b25370e37b83729b431c646c9d4212b35358642282fd15790ed610c83b49abf17f46834cf1882a109c4a54cc796fa0e8455c42258bfa08940b2920c99472ebc2ef8b96993b32745c885db174532762ec95ee99370dc464bc5ad01c1293e2b6857917011d3e9c5874f149d323e32a870e98fb586c3e04c21818e12a425a43dd98420f744f34c5d883a029478b4c39895e0294a254c219c420f76b9b817507b92c963b3871716492f26a279194978b1c5c71d41f983f2573a4f2c9e5231d2c963bd871f16492d7e8d88e44964b18049114b1f8b4a0dc24f3d34928ba0644b9b8a05039e279a58cd349095e2b1a422d55f108915de2bb85710afa2e02577ca5f0e1d1dbe207876e95d70a5439e4ae19d061312209c5f30752104c25682bf09852b3e2f796e122ba036a3ebc5f70fad056689a815894bb17dc0528fda88db17dc0528fd8854700a41518c4314b90a8e52e80291c920a8c52e802903f61e3c33895cf159e12b47d490ed02361c0c741846c959f00a43658a5d054607ec768864b2b9e2b3c2fb86710e2a06b419981cf10563c8485991a104650a8e52e85a90dc219c43c787030236167c7688593005207ec15195cf0e2a364c1994ad5a1da1c34389809f13cd0d2e257834a95a33e4c7be42a3affe43cc1514acf895e184c30a90ed013e036c984875d025205d4b9b4ac79d821c3252ec6cb0052296e3c78a6493db12b401c494d929a4eba4e2c1730d01211666385d919910a4e129875d0525054e0a993ae8faf573c27684188edf17dcb71961d095a18f239ec5eb0df353d40f446cb80521ac6338852a8cdb12b4207866d2b4114ae1ba81f9066a573c9d792dc89db05cc0d6445d89525ffa1f0c7d707c1110e37c8e2a887f110c21f41df9026077a20cc8410e1e0a6c01c43db89520e9a1dcc70f0e1a0a6482e42938bee12bca2e8dfd02ee33cc149425583aa0ee417297ae84a3374433c42338d96))) (q (ReplayFast.packedGroup 6 0x307cb938c6f16be1c640709595196a0e6c18187670ed235645258d3286071de43bf8303236635146a885f9095e59025afcd570bbe2c664e08d3295c7203c98c82ed04690dee1bd8e4095ab2e4c9438b86958f039c93a4aa1a536297a549d031205614bc8174a4fa492053c19a4a47863a345a522c31d1d7528ee3f6914694734fe482585e71d2d1dc63d98e51215d0fae1f587708857148421549fd810e4aaa4ebcd871af927562d8861c934311a4911499983fa036a4c2c3692259109621292849303166411c45258b361492497c7c52151231638c959a8e934e3c958805904762b0452646d9ae7e5c1a120c605075d026e330824104460a5c98f824d17fe260419597ad269e026cbf88afb214e263a361c7810df91a563c08ea087a75bdc8e543af81c232e45c083af1b3e34021d7c695075e0f4c61f43af875e320c1cc86d90e3a4a544a3888f22b22e021d7c6c3262e0eba361c6d907a60eec1d78a472c320bb4333831d21010f4e5c086c3118a33fc38b86d90e3a1b9417f8741120e241447a90ad0f7e1d241e986788d87231436143af875e2faa47cc71b0dca566a1d7c8c519fe1c6c36c871d01c22e0465c86e5075e566a462c6d90e3a23145c08efd17d656445068d02918b3bf446288f91a061a545f58b8105f61e0461f86d90e3a0de41cf87a70f8a33f4bb6863529990ebe1d7890e91f33bf45f586d90e3a5d3c5c088ed8dda411a462cefd17d61c6436c871d0d9e1bc45c08d032e9e395a33fd7932e7e19fa36cc8c501c232e436c8beb073e2e0417c88ed0cce1d4467f871b045e0d8c13e48ed9702038465c8c3f0c16340a474c889123e5de2462c0e119722e043c488c51a061b0c83e876d0cfe08b41238806918b0c6c3c486670ec60db485d47519d2a430236cc6672f264bc4b9f90f32d624f6c68180e119721b3c8e9891d10f21b6461f97932e020a1c84f8c828db31e3cbef823f0d87340c5c08cff0dce046c38191d312461f8c36c871d0e3e340433387890d8643cc97846d98e2e1bb43a082ff0d2b038465c459b8ec244da285ce4d0b351096285875d2ede109420c459b96f20bec5f143c7a9b2034c1e34005800a01ca2c6c6011cb90d3e5228f46868b2dbc7218aac843f1d8c10f811313390c26073807885d70bac1a783090d5a0d1477c4589a872158a0d7c8eb035d154670e85b71b9114f66a88c63049e2ea224cc55122010c5e0b782b190da3602139cc530bbe31a204ec09d04e62b7c18b8253056258c461d4317813a09cc56f82931856126418b8bc6893302741398adf06cf12bcb28409d86ce30ec04e8adf05620e3e1298292813b12bc1ae8c49013a23121b3c4af06ba0382139cc6d013a31a42578273031216341b3853d2e6e4d2488c85f90806126472291c918de199c97889e70f0e16241c7953c8b1327f454f8e21003e26aa29ec7170ece09cc47c88f7122e392c1ce8bc7044630aa24cd28f0e2631b43338c6f16be43ba1b3c5070a1a314c62d856d26aa279204ec4af0bd227f424c86670322027410d83670b9a1d643b0851501c6268482f4367893212bc04e822d0cce064414392f10e3a27f430a869514be43b449f8093014221845e383a306cd12660c4822b0eba19849a4849918d908ae2f4865b0455126638b87670b1a4cbcb0682730bf2488c1d08195187509ce2f185e10b1214f46298c6918c631242578507265e45749a48c5b0bf209cc637843318de275c4ea866118d909ce2f08c690b12318c2f18c530a0e4d2430a84af13fa4bc452f90ed013a06840508fba813b062433389fd013a1ec42f185890a7a314c6318c4926a212bc283945d269231b4916871d0c2a1a543718acf21da24fc0d080a111ea126204ec6d9013a31b43b3871724aa30ec1d087b71102245c3f18999185642fc5ae859b0dca318c13981652d6d1b665e386d90e320e8c333925518761d4463687670d8e430c143870f0e3a242c3728b5c8ea3062404e85ef18422f1c1d18c3b05fa23a41868c630bba1d4418e8333063a318c2ee91b518922d743778667045a090c11d8a4d18b6181421a8d731f32189a21ac719074610d43ded6a121851d461868bc718760bf48da87190cce27f46158f7d07621ef443a8d71270a0c844868c5a813b17bc987809c87071d447db8dd0856330ac1dd838305622f1a129c5eb095e094c6fe8cf30eba2b52474c8e918560a7c2578f9d0f561ef2474c661077617944fe88e91d86064488c829b084e2a3a474c31d0cc223a44fe8615273217240be8e7d26962b1c351894891d3065461d82b118560c746ca86151bf91ef662487bd118b13bc63447bd8cc24d4462987bd0b12178c631831715bd1ef63b4871906fa0a7c4fe92551b7a2d7461d8e4715bd1eae947908727f51b6617d8b5c8a7b162463185e30bc2314c6038c68886b0e8c6d0435d88360d7433091b513aa4a3c063845d097e0154717414989f21dd42ef86010ada463c4f29613127e25044a288bd118a23bc550853d0c760134497843502910e0e1c186d918d90e0e2f587bb0b361f2a18bc2b1187603845ae839b0e32163418b838318da1b94412959b18de241c3338861032216d61438e30870727f48da841b20222c6218bc22d0d8e31b47588fde85632d741cd9565110e22144308879215a16d484e82b107060c5c3a68c6d02c60ccc3e08e690486) (q (ReplayFast.packedGroup 6 0x1ed442285ed1b521de464e82f92ee201ac6f9437f82621ac419b83b106fe21142f6849b2d2e058c3588131108a1de433882c9053e05142eb87b5193a0be4117830d1be63e7c38e886d1e41126e0988845059221e4443956519390dfe3588339867212bc3da837f0e3a0c0438885f9050e44fc8f5977a86731ac409882c918e6126c19c95648c3f451430f46b182620b2414f8145290e36b4149873905fa1afc18686b11b7608bc4108949095e3eec1d88f9e8d63051409885d7290e4b4c164829f1b5a0a4c8678a6515a21ac43d0895890430b2439c948705fa36b43da86d10cae208404984af1b991ce6a4381310e712526a438c510bbe319a3f8c88f22b11ac61c0938e8abb18aca7b8dde804b1bc401243038efa1c7c6f9413182620c0a1c0c4af0f5504c60988273a36a0382098c13104e65cbc539413182620c0e2958144826304c46ed8273141a0b22139c6b106060da413985d7026250a42ae8145095e05d461c8129180a0dfa181c5d702621ac4a1480e10aba0df4164829f028a1fc418191b5066a20ac61c83808fe3175ca148ca305920a7c0a2882512922b444ac46b18bae274a2aec1310bae274c0a282930fe1126e5b385df16c504c6164829f0bae126cb9089d302621b2c83a8da8893732742eb849b13a61bb4098449b845a327416481450f621ed424d8da90aba04c48e9876d123a218472b867980d638c224dc6b102890b26164814507c62a8c1648145157a19e4149849b290e37fc3658db91b9e1c741bf43818702086c4254ae786ee3ae40704aa3859215740a242c9859229940a24a2ba3a6365c48e892703ae21e444780cf077e0bbc0b1926728f5252669885df1aa91fc664c85df195d19e660085df18310b2633c96b5290e37fc83687b5028a0b24149849b22b2221c43c861e82eb05d428a97368cf319e4164474d86f218f239ccc2f0bbe30d235fcb530bbe2d5a33cc3670289199694b86768c6f0b2c16280a315d50b2655e88450592051477e8da901521ec43da880b052e476c11682ef077e221c44288f5215a374433c8efd1b521b9464e42c98bae051455e87bb1dfa36a405488450f621ed464e82c90bbe176417f86e522b2367c4458d250fc61d0438e894d0c6e5e4a164c845157a051464e85d70f763bf46d480a9129a0bfc3728d9f0c6e352482182c88c6f0a447e893fd1ff61e8480742c9957a051405482c928f608b417781451dfa36a464e86e51db2100c6c745ed8e72324224dcbcd0bbe2f4a1bfc7790f6a1efc49f88790c6d05161bf85d70936274c0a241e9a826446433081910536109c0f4449ba90e2b9c3bc8b13093644fc3f887be8937521c5738941123e5de4584437fa3a2521c5738b130f6a2c248ac8339910a42b44bc40258f0a368c8da865f084e33c43b189cb0cca0092154c4771e85026e951809a84a309441548cb526ee0dfa128cd590e2e0c0c6768251166e0ce469985e30ed20e84b788bb48673126c6ac87670671126e743837e867335641548cb506fe0ce438b830319da094459b83a1044635442ee93f1270a351219cc2a9196a0dfc1818ced04a22cdc1d08d5703ba088c6a883c1110a223485688ef06721afc9bf437f84a22cdc1bf85e31a6617746a882a9196a2a8c0d043838bda5df21bfcc1f06fe35641818ced176a0be41288b3707420c3438c8383045a1b7c69984218ed243521c1c37f1ab20c0c6768bb505f22a8c9f687691ad23b7c699437f84a22cdc338876716bd0946128830314c90d562e1831d02e65ae47c28a2a84a30aa465a831d04a24db41818ced176a094460f871906aa0a1c7f4822d04f90d561548cb504a20c74551839702e62524380841b1f3a12b483442519ab22ed41818ced2ed21c5c1aa8c1f045e559413e8887110a0a1c47a90ad04a10d561548cb50be2170c05496b906aa126c11b8e5e86ab0aa414b8cb4867335143028c7c85532ed41c1822d0552307c1178fe91ab10aa61c1822d05522cdc181894c85532ed41818ced073245641548d590ece06241c1822d06fa221c19c8d3328fe1c5cb928d510a0e388219cc88705520ce46ac42a985520d5460f42a9870608b45da830319da0e64315822f110e22146ac8879215a1b7c699976b05524dac1bf81650e9a35446ed87be87070e0c210497f8bfa059485b4383976a0c0c676839922b2221c44288f510f242b41aa8d592ed21c5c1c1867886ab3d5c1aa87008843307c1818ced176a0be4315888710c22214856839915460c344818719050e0ae404984210cc25c1c947871d2f5a37cc94a8e772c360d0c6374421860633b45da862b110e218448182870e32222c3f188f51ab25da447c86790e3a323a1eecd712f1d01be98c82970ebe01ba181c3032b2a32d2181c30326e214ac1ee8d511ab21d9cb938c6f06322cdc1ce8165084234cc27d8779238a21ec43f88811202236c4a386552616127c995442187ba3544b938c6f12fe161c6ab43dd96320c0c6ac972718de2a8c0ca8d5708422cdc9b7823d046e038c1ee44218e2e177c3bc8767073a5e543f891b2860727041818b3724aa355c2f08c1f07465c9c6378d330ed203843bc871916be106c210493382fa2522210cb370bc21da449988db0cc244642108d5096bf2ed417d871907463564bb4822f089e195421a4303ac620c0a210c5fd20ee108491143039aae) (ReplayFast.packedGroup 6 0x39ec8a387e9102e080c7788fbf1e5a4be41c581fd25cd080e02083530406586205cc5470b8a3f1202fc639244a155a020c2ad1cf6017c7e180410992150a020c2ad1cf601047e480b91bde03d47ac86390672037416792150aad0b3e05c86211bdd017e1568e7b01ee3ecc167805f08a50ab61f38fc3017e031c16780c5055a3d644618fb3017237bc19c9147284e1fa415288911f5e1cdc7e7870921c23f1a1f3c0bf018e0b3c06282ad1eb2230c7d980b91bde0ce4a13829f05560a947ca8faf00b2360434185fa855b1ac405cc0f301f239ec7ac80b904af065c75e40b981e639ec12b8fc300823f2407c8f590c720ce406e8ef30ff61ffc41e88b909ea02e4941425784ae3f1407d8fb3059e031c1f88483089a12642fd425781f23d640798e7b00823f246e085ed1165045e079849b1cf50106274854d1cf60ff47e282cf0672031c06180c5017e37bc35d8f590c86230c7d985fb0082095c7e181171f8e3bac311852d0b62393a12bc22d017e031c0628f5911863ecc26585fb0d9e00f42b585f9067203741f382ad226610ac3fc91a9112e45cc12b840b0e6e1dec34e8a631d7d10ae05f80c7018a230c7d982fb12290ab601e87eb0fe61fdc44a88b9122a025c20584f5055a379a020cfb31f2a01048fe8046822f0fcc245864300b21a0ca72842b1dd6239c2a58541022d1aee73d86b19bde28ec3fc837e8a9b0ce406e80f31bde1534357c0730c4300fc75e454d8a9a1fa22e2c52d0a963634778454d91360b3c1fe80f308a63f0c07b8fb31bde3f1439b8fcf1f824a44347921b0a8712dc7e3445381ee3ecc0798def1f8a132c06e92ed0d1e1cdc7e792911f810ff616780c707fa3f342298e7b01ee211a229c0c7059e0ff47e68e190a8e114c7d980fb1bde2cdc3998fcf0c42024c167833901ba1aec2a18fc7099213d43148a048a871714872906288a70b3c06385fb07fb151c24286af27690b3e0638fcb059e18d43188f591f9203f47d982f51f8a17ec24283fd027a114c50090fe87fb12142a6854307f9180e24283f9089a150c84945fb8e7e3f3217acfcb0bf63f1c06180c5018e18d47ac88c11cf603f47d982f5054a3ebc3848aa285eb030c06280c70c6a3d644608e7b01f237bc01e805d01fa3ecc3188fc9099a0ce406e89150ff246a43f68a492266010417a91710c0645cc21d8fc30d1e1a0c24586fc8bf718d47ac80fd1f66030c06280c7118239ec07c8def099a0ce41f686b1122a1fe43fa91a911225c3c2fd84a48d630ce425088ad0fda0bec89942cf9f96133419c86b11f8a1afc73d82cf1eb203e407e8def1f6600f439c8fc700fa179c1788f428e7303e46f780fd1f662c64266833901ba13d445987f7122a0a9439c42cf8106018c266833901ba0b3c03b922a859f2c642668339162637bc07d8fb3059e3f047d78a43116a22cc8d488ab0e123f1c1f6970f1142129429b8f2d0b623bc41c6818696333f3c39b8fb301f603f4031872516312cde45a8a3b867228ea58ccdef1eb2020c19c80770fd2451a35fc6b11f8a3f2c35f8fc701ea3d6407b8fb301e637bc0318fcb099a0ce406e8b091f86027c25d84f5022222cc16788ab1f823ebcb6e975d1e592c2678888b311564382020cdef1c0601047ca46bf899a0ce406e84f501ea3d640798def0672037400080f71f660b3c7d782d30e123f3a358c6b106722c243fc87ed00be3ecc07d86be96133f2c5848b13899a0ce406e92150672451a584cdef093703e424d4a499dae44ca521c33901ba13d2358ce7b01ee017c7d9400180ba22d445887ed00ee0004039405f8e6e1cfc7e78fcd0d56610a005cfcb099a0ce406e808300163bc402f81c121ad11d69808fc880173f2c26680dd018e031405f800b1eb203e48bd8def00ba290c8e08f2d1f8204346f7803d1f660ce406e91470fd61fdc358407d9bde00f402e8fb3099a0ce406e80c50bce13d47a1829f054a22c47018faf23824fec796838d1f81002e0418fcb099a11d42968a43112201dc005807d09423f1a03ec05d1bde01f48794a438672037491544759f9606ec04184cd0672037486b81d7067201746f7807d148629242a7864a86730ce47e4847708d6118423a8def1f863f147e680fb15d70d244e9caa31f650ce619c8fcd08f237bc07d88478e7e3eca19cc9d308ae031c42383490d563f0c19c939101e603e47e38e7b1eb20dfc3fa8a7391224382423c9d301ba031c7e788471f9629cc7e193010a5a153c77881c115463ecc07b80fd1cf63d6431a8ad19d7a2af60cb91852df92a8e39b8fce94e711bc6f780fb14371cdc7d94847899e274c22b80dd1c325e2c7e18fc708de02246f7815101f603cc0a58f591f6639ec778837f05a6017c0dc884693a713a41ea4949a40606e4422c14b1de113a60798e7b01f23d640a58ebd09d23bc2410cd811f5d1ce63848fae8d7f451c6f746b18132025c152818928163eba2f6c7f706fd126e7ac837f9aba3af219ccdef07aa11bc95e8fc285931d9c38b892c828b0c341bc8ffa82631ac409882c9053e05143da8339052621143bc837f1b52358418183bf1be6286c443871d0cce327443090950e1d0dfe358814505920a7c19c82930ef204c4422801d0f6a198486787cb1ac20c0c9d28df314361c743788da310825c1c3a89259084e41fa19cc6b106720dfc35881310592)))) (q (q (ReplayFast.packedGroup 6 0x7cc75e816b1de2040c7e18fc9031a04866f7979b0fd645d4090418d83ee508c0c641f782d63bc47e18fc908d63af428d90f319de14c47e5863f0979063624487ad1f9a4ac400197690e66297c7e7416b82d6050c02fcfc31f9211ac75e851b0c5237bcbcd805f0fe6127445c8f111f8e5cec3558fcf099e24f20b5cfc31f9211ac75e851b009a192c27181d302d617c40d681818c4e16c42e48e891f8d05ae3258f591f863f242358ebd0a3605840b58b0309123f343d68aaf16361b9c9588b1682d73af40c58f2d0bde5c3425e41698eb624ba0afc0430aad01f6bf18dee80f312dc7e384c908ae120c2408def1f9a03ac07e88b511621fb44548079059a01f4b1640fd896e03f2097cdef08ee0f542a78fc8822f451c06f9288821f0b3406d41019136205c21b8015025d03f68be8fc6817b03bc01e92ac800306ec07788b5116e00043f6883d228e01e4bb28dab1cf60bcc7ca91a31f6502ee97a8fbe816f3f3c04cc8bb1f8101f67da8de4800f3f342168def23521fb48a3807300f239ec00396591bca246409f82e11f6901c630e85b11bde5e6c3f4889114fa3f1c26f96492ce2189202fd79b0fe622e43f788cf0b023c4429690f31f8d011ebcd83e929aa1faa020c29f0bcd002e0a38ef08007017c73d80f31bde017407b8fb300063f2c0238f59037618d400584cd00820ce406e80c300fa3ebc03882bf1c060c243f487ef1f8220f477781e71e5a0bdc8e0407d80ba06ec31a84cd231248bc41e87ed03ce0bfc184407180820314113829d07123f0202fcebd00063f2c0238f590c6a133419c80dd008a065caef8096808f000c7e58041018e030c06288c101fa39ec7d98ebd008e209c038829f054a017c7d78f2d037e089c14e8193020a05a2038c0470ff2030c06280c7118239ec07c8def007a037404c40478186031406388c11cf603e451d8dee8017000c02087610b6247a4020800b03123aca005c0031f96133419c80dd008e39ec0388f5901f203f46f78fb3001618c47e4807d028e3bc405d9761016e3cb205dc03d00ba020c41388290fda1fec05e913305e2025205bc0fd1f6603e46f7833900be24da03ec00305ea3f147e586311f9201040df81c11e5a3bc47e083532775002e0388f5901fa03e40238e7b00063f2c05d80b7001601f47e287391f8d02ee06e833900063f2c26680471cf601c47ac80f91bde03f47d9810101723f0c020860f0a5a02ec0874101807a238446f87ed0fee44cc17d80948177000c7e580c70a5a14dc29884751f8902e6aef8ef280e3000c7e581bb0c6a03740f180031f9618d4266833901ba61a441f404780063f2c266804101ba03d47ac8635008e3f040dd8d650a5a183c441883f03c5011e0018fcb01ea3d6431a80f71f6603cc6f7833901ba031c7788d85107620dc3f68ed52f3602e47e287371f864af43558fce8007010406e8003008e3d6409980711f86057c6f7979b0fd21fbc411883d01763cb408b81e30c52418c2d8816b1f82042c0804117808e3d6405d8f2d03163af205dc0711f86057c6f7979b0fd2224405d80410186044c0c08db1022d057e05d8047031a3d6205dc18900e23f0c05d8def1db6027c73d40bb808e03ec7d987371f9e275c7e040718082000c0238f59026603740388def01f603cc7d98e7b010602ec7e48e191f8a018c265815f03ee3af40d5804500be02543fa88a91f820b4c6be8fce83ef011c7ac80711bde06360798e7b02be000c02080dd018603147e08d6525f23bc4796922706fd057e02080c30312063486c8f2c817701c46f780f31cf6011c7ac825700e237bc05d80471eb201040018133250620e43fb80711bde03cc73d80dd012d04ce0dc810f9f8204066b28ef0817703cc73d80451d7901c6023806d021e057c0238f59021e3bc40dc806d00ba010406e8e191f8a132c35d80f71f6604cc3f6922f1f5e089c05d8089010a3f1c796811300e102ee020806d008e3d6470c8fc50d7603dc7d9805d021e3bc40dc84cb01ba04cc3f6922f1f5e089c00187611f8204047e78e1b022602ea099c33901ba1aba087c0410006030c087831b0281011e05f80c7018a230c7d980c3118239ec07c8def0672451c3f587f700820314a138047053e0a947ca8faf043a0c7414e41178b6207da02fc0410ebe1d6c3b080c5053e0a9409940038a5a017c7e181171bde5e6c3f4889b102e45cc7e285470ab23f2477880031f8107de53e8fc6822f14b406e80f301f2045c73d8f591f8a151c2ac8fc91de218e40dc8ad0822f017c7e1852d22e622743fb811680bf017c7e041339e0e3eba05ccdef0672451c1848e7b01ee596202fc05f09963f142ac8ef11c323f242678fcf01ba04cc6f7820300063d6440d863910763eb4a43825c80bf14b40208fc100be3f242a3854b1f8a3bc42748def01723ca47ac91051f7e3cb40fb92f880bf3f0402f81338ad601043ad8761017e014c099856507e20cac4a59168826703e47ac80f31cf6014c2968041067202fc1a985591f8a3af40cb804525fe3f1c1f9832b22d1017e7e0852d008237bc1018f5900be3bc41a985591f8a3ca441e8133036e3cb41c59168826718e406e985703cd017e1018f590c720ce406e986b0007080c7ac81b90a5a010419c80dd026624a47df833700063cb49e883bb00bd080e29680410672031c06180c51182) (q (ReplayFast.packedGroup 6 0x39ec00b80a701523af47e484b71f86146c026846b2ede44b40048f2d020a0fe40228f95009e49cc5818815091222647e686750819013e0278489125625d44e9404f9d7a3e547e48fc30a365dbc7e6868d0cea32540b291191a45011603e8e7b002e02a400191a32336080a00bcebd1f9201f473d84b71f86146c026846b00123cb40828003002e02ac0c49273102a2264206867125ba0cd200bcebd1f92013c090400980123f2c2e481cf002e06248968182802f3f2403e8e7b00123f2c26f85c9096e3f0c2358ebd0a3601340e780030122036c0228ef1020649cc406881510ae2264204801700ca498c0d18f590c72047a032c2cd06fa0a641468fae808b00247e5807d1cf65c34b4f807d1cf600247e5970d03463d642e48187021a137c25b8fc3039e000c04880db1f92013c0228299046622ec340404588d63af428d804d07ca0fe42048fc50063225c45a8dc0801301f473d8fc91d7a18c4018806503463d640dd80ef03c620ec40d97171de2072c004800d896e3f0a004c0ef0c6206ec0f1883b102220dc048849f1d7a000c235927300120034022810f00ed0196018807d1cf601240278fc90c6217e475e84b709723f0cbb7851b162a192c9ae86490f8a050c57a8b1b155e3bc417f86ed026e3ecc7e6892b1f8900c603e8e7b0092013c7e48631099a024475e8003031212dc7e1804d0a3611ac05d84f5116a46a440d8897119a00c4b8b8409081a16147e28ef107ca00a426e92e900ca252c1b040bb80fa39ec0c480f125863eca024cdef01d6012203ecebd00fa3d6404ac197002901f675e807d1e5a064c00a407d817602547e585c91bde3f2403e8fc508ce137c06f801503125c3487d812f1de101f605d80951f9637bc7e4807d1e5a00540c4970d02b901f606f8ebd0326228c156807d1f8502ee05d82a509ba024c7e48ebd002a064c79681c302863bc412e8fcb0b924394311425d81ca1334298825c854b000cc0b40bb9f923f1423080ba826f5c5c883803081773f147e48ebd002a03940c98f2d02863bc409781371f9618c405d41378b92137c87d412f8c5202ec7e586450c7e1eea05dc4cb1daa48aa04acdef01be0122046c4e30c4e014e0ea8fc080933f2475e8def007e11dc31884cd0439011644d8fc709ba13847e28fcf0a5e1c7c24940418c9a01ca00ac0451f6617ec0228fb3008237bc024801500b23af416781051e5a040c778868300a624dc14f82a51041014e6f78059011a115c1ea8477025e0fc490f8fc908a24ee42908136808b010475e82cf02063bc40248339053e011422b83d5025e0fc4a9f844c808b01041568dee8083012400a80591d7a0b3c0818ef1020a3cb40e580450006497c7e6807f0286115c2468f591f9218e4399873f1f9e3ecc2ad82e11f8e010418740158126000c7ca8015053e0a9c155962b1f6500560728ebd008a02543fc91a906123f3402480bb00a60b3c0828f2d011a040c7788015000601fc0a18457091a120c7ac8fc91f8a18e479d84cb087206ec09f8fc111763f2a184c0bb0092000c27e40bb81760c2419ccdef1d7a0b3c0818ef1020a3cb40248093126e115c1ea8477025e0fc47e48451089a4ee40a387891da60e9495d8f1286130a7c0498003017658ac15342f582863d62167c2cf1d790bce166872d1f810b3e07280452515012675e80451f863b6c7798def0ff22044024846b059d01267e18ef30ff2204476d8def1d7a011402482cf9f92047475e81031089012677987f91022039428d9273002a0122156cebd008a045a12dc1511eb1040623f90f2817b3af4296854f2f4a3bc205dcdef1f2a3ecc7018968812f14b40488003012e115c23f848d09163f146f78fcd228e132c3f4889b087604fc27080bd053a3d6204bc52d1d7a025c03e978b0a9e3f2c77881c12b56206488287f70fde451c6f781510175025e04b81011bdd025e04b80bd04b63d6205ecebd032e02f212dc52d1f8a025c0728ebd008a01cc26587e9113610dc00a825b00150a760938fc084b73ca48828091000636340ec8f591f823f2c15088bb05be274a080c4b71cf6025c7e284cb0a5a3af40808fc904b6050c7ac8d5d23ce370212dc0910006159ca63815b09be3f0447581270e1d040675e815102963d647788d5d037204043fa40978a5a3f1475e846107aa3f2425b81511cf63d640a58d5d1de21fe440d96fc80fb115c001809704b601f204bc45700063f2c14e97e3012d0a7622b90f30a5a137400184b71cf60394266825d1de25f8c097425d81063af400181030382227cad582cd1032278c3fb80bb9aba3d6204bcdef08ae43cc2968ebd007e3cb425b812f1cf6039477881930176025a12dc4572f1611dc7e442578ab243ca113c2df1f8107ce2978537108a3f220b5c00302d6605c0b583f103e654cc7e7844d09c6036400187371f6617bc5308312843b485403941f39bde03ac75e803f08ae120423f80731f9a1fa43f78817107a07cc0fb4203908e3f320fbd42300061cfc3998fb304b63f3a0f9cfc90c523af40f98fcb0c965c5c0e28ef083e73af40e981c9039e3bc47ac8f2d031636120c6c1511bdd05ae0b58fc30c5207cc0c68dee83e7121c8798fa6831b2c247e385a921e50606271847c82d73af47e1804d1f92146c235816b1de2040c0c68f590c9606e427188a503163cb40e78180831b) (ReplayFast.packedGroup 6 0x3f3c39b872f21a9015e00180491cf6013c7e1805701560a7c045810d23324ba401c899506fa0e3410682891f5d014e0248e7b009e3f0c02b80070116014c7788071002e01e47e782d300ca3eca00bcfc500fa0f54230801680fb00047e383ed0fda46a40778ebd042e00c4b428dee80f30fc493495330f0e1ad42aa89aa80e3012473d804f1f86015c04580050c6a03bc0dd85f900023af4001883b03c6079c0c4818b05ee02ac25d8f2d1f660af4160810d23322a3ca5685cc80a70b34002863501de06ec00180531f6601947e7805f103620ec472405f9d7a040c0278fc3000e017c0024065859a012473d804f1f86000c16b8fc11f5e0af425d8fa30621014e39b80531f9d017eb7e81d90a5a269c7e240539d7a040c0278fc3000a18d407781bb0e7e0bdc7e681e7069220ec7e2881b03b1013e00380491cf6001431a80011f8e2c2477f4007800a18d407780011f8e134c75e8457000e3f140278fc3009a0fa458484f51bde22d424388972e123f22027c0071f8a012473d80050c6a06ec0008fc70112120c6f7805d00f1001e22b80491cf6001431a80ef00023f1c1f680531f86001c7e4852f042e46a4027405380023f1c1f680050c6a03bc2698b0909ea37bc45a80312352085a003c457009239ec002863501de12342458007009f22d407e403183e60012011c1d702c1005e0a58fc8800b00147e0400d80ba11c4073916b02bd00160028fc900023f1c75e804901de18e473d800d1bde00fc58484770aae3f0c3f988b901f900360248e7b000a3f247e58ebd001a3f1400b8fc30062116a00bc0031f96012473d808b11763f3c3998fcd091e0124011400d8006022c45d8fcf03aa138c06d82df143500167e58005001a005c02483d500473a0c73d40179d7a3f2c0278def007e039c03987e9000a3f140248e7b002e3bc40dc805300bd005e7e58023009239ec02b808b001a005c1d780051f8a00047e384d107da3af40278def007e039c03987e9113610e43bd80630ad602240018d6b03a6017c0db81331e5a3f0408693b911760d6c7e783f70d2e00e410687cd020e0424919850280bf022c0008fc709a20fb444d843900c6022400188a9059a036c27387211f9d013e011800d00065f8a024c0951d79008e0008fc7000a3f1426883ed002e3f0c02780230fd6012421c806301125e6c0778def12921a3c1668721272a3f3a027c0011f4d012600b80011f8e00147e283ed09a222748d488b5004618a47764023915600047e389d5094900564558014802f00147e280011f8e008c75e400d800a3f140008fc71d7a115c00b85a9001a008e296854b2e1e0124778401788ae00047e380051f8a0fb42688ebd000612342458def1f9a03bc01f807328461fa444d8439013204fa006cfc300023f1c00684911bde5e6c3f48891002b275453e400d801a3f32008d42300061cfc3998fb30da63f3a006d42300061ccc05b400583ae00047e38e191f860fa42648005090e37bcbcd800b8fd2224425040058a8e3864271844d07f60014c13816a800b151c271844d00460012004c8af0c390016001807f1b22055a000cebd00163d6400080951cf500060058f5900223f2c0dd800b1eb200447e58635001a03bc25c8009002e06240f383bb0002164c2cc92008003002c7ac80111f9618d426680051f8a03bc004801521e613d424380011bdd00460028fc500163d640048ebd2f16151c0088457090e3cb46f791910b62023200bc00b1eb203bc7e5800d0c6a078a008c547039e0602002c00b1eb23af40028fc300223cb40428105036e062c02f8017009e024400182f280bf132c03180ef009a3a92008c017009e00147e184590996002c7ac80ef097200240488003039e036c16687bb0c820f34296854b1de206e40084017800a3f0c22c84cb00163d640778fcb001a06ec31a81e309ea062445a80012352005c6f7404f800a3f0c22c84cb00163d640778ebd09be129c7e5800d037618d40f184f50312062c4588f2d1daa46647784049a20e5bf2006c0051f86002441d88370fda0034bcd8def00923f1424390f2809300147e1883b0fda5e6c6f791a91f96005e0f99172802b00147e1845708b243cc7e2400b8122000c0058fc509ba005406d81c71f810056004801500163f1487984851f9a089c423400b8012002c2658009002a01140028fc3002e37bcbcd87e9102e1fb4075805d000607647e58643079a0a8479682cd010a06f48d640459d7a040c005401782a2002200ac0051f86002400687e92f360632006c52d000a3f0c004889b102e45cc7e28547017a3f2a002c0091d7a12dc73d809702023f1400a80e5032e064c7ac8f2d02a237bc1ea80050fd2051c7788ed5026a3f2a004c07d1cf6003402281890092002479680171f9606fc75e81051f9249cc40688172e2e3bc445282f4808b013c03e8e7b0092005c7e580091e5a3f2475e84b72ede3f0c23586310a3601142c085850a5a14c43c7816b1de20d3c0a1818b1eb1011675e8105119623248ba881724e65c5c0c58044809f01f473d80171f963f2475e8fc50a5e12dc7e191732f3a116a024c01700923f2a00bcebd00fa39ec7e484b71f86005c6f7979b0fd6225422d8fc502ba156402f8070802f01f473d84b71f863f2475e80171f8a116c4498897113622d4b898dc1008b0bd4778401780fa))) (q (ReplayFast.packedGroup 6 0x1e043a897070d8a19a483f8e7282231e4c48e892310c21f8c035c90300d64652009c4230be6004a082c4af1f7617a494c82430e2a21ac35189330ba5034eab2839f1be2221a00bc0d316dd00460828c79022232bc0088cab2e4e1b2a008d48720fa08ec121810518f200445078135195a1bcc1ba801712264ac209acb67184e41f411d810518f21a3c1278265025f0dd40004111820a31e45738cad06ee2d9c64d8c27020f402402941058776521c0838cab022232bc0828b668223041c0208caa820f521c1dd8b6702223bf45e9871916ce0be41dd89b1020e00442d084210005041e0088131149609d4bdb401182722f4c38c8b6705f604dc09a812f00061da4098810701c226c40088da0827f1bc4b6c41399dfa041a09bcc870dde2d9a09ac22d20fa041a099c379066904be5f78107a90e2d9c070811116ce03846559591020b041c082411f9c8a40144794107823e32ac6138c790e2e0bfc37281070e3a04863a096251209041e0838667141e1c3c386973f27b60fe43a641079362047c0838caa823f1bc4b6c8bd313620c3438c8c7905f20ec46b8900f21aa1bbc9588131083e321a088cc79184e32bc0888cab1dfa2f4c474956482230a8c6574107984e31e417f81070c1632ba087c7e12879041e3c0810702130de4292410798f20bfc38b8767006104163728c27195a093c32b87ce82030de487340e58e3e1b5ca9b40b981ca02e204ac095178d03f620f8dca81cf107ca2f40df85fe5e3a05ec6f72fa102ee29b8abc816f5aa4343409d84e2384a04cc251174210cc5c54097874e0e4204ac6c718d9023619088751fa9022e333836280ff0274631407d8b1608e203cc7770c021da48d94077a8e643da038c5cb214d01962018dca805700ac3cb405f89f6147202bc50702ea428499e812880a7093c000404f89f629c2023c0a3058d000e023800280971c5cb7a8045910e456200ac71d1be5000e62680452d46000c00a8377009340240004045802a2b9c001cc4d002a000c5fd80491a5208fcba08044809304c46648b9105fe1c5c3b3978f192644b41bc8014808f564400a4045972234ac36d96a30ea9005600a8d291a5a0106a4382a2802b000c77e8bfa8007521c00a8cc900060e6caca8c928007000c0208d2d0dda2e42020cb91002a332436d8ae71a55000e38c81310006244400a8cc901c231343b287671a5a34a45738fe70dee5a8c6b640039722005466480e1189a0a7c48f88f72ef234b457383771a565a8c80495030dee000a00ac71917220be400a8d2d0eca0e7c018c13121a9005609883790015004603590c280170bf41dd829f061a35bc9f64007873e0be46f94003ab160ddc001400586ea005a000c00b1bde005422b8ebd007e001c0188fc301d601cc3f988b900023f1c26484811f9a000c7e480051eb213d43188fcb03920042018c0031f92005422b8ebd001637bc01f80011f8e146c0234003802a001c0028f59000612147e694230e663f3c272829c802b002c6f780311f8611bc0208fcb002a00c47e1800b1bde001c02280bd220a1fbcbcd4045802a00c475e8fc31f92146c005815d027260040008fc700823f2c26983e91bde00fc0028f590812224c44c88910fe6129445091470b623cb41de8e7a8083005400580070ab2151c0ae401580023f1c0188fc3001637bcbcd8b090fd21fac3148891002a29f42fe8fca8063002c6f7800707e20104296844d098e138c7e580451f9211dc3188030808b001c1f880410a5a1134a999617000a3d640228147000e138c7e5800b1bde03ac7e784c700023f1c0448ef10382012c0248fb305a61f647e08337225a3ce2025c1c1001637bc0758fcf00ba00047e380891f5e0b5c90188ab0c0a128a024c0051eb23f0406b83cf25920af475694a71f1901060258049001637bc07580011f8e001c02083491f9e135475e803f009e3f2423b80730fe622e427a86311f9615640ae404f801637bc07580011f8e135475e805d000e00147ac80031c32153c7e58ef1017a040c0e0881b27ae27f416682d31f823ebc7d983cf11d60c2cb28820a8097001c02083f1000a3d642268aeb1da60f3c7e040498bde00047e3800700820d247e784d50c52002c6f780051eb200c423b87bb0c8e3f22020cfcd000e00147ac80411de207140fb4041801637bc7e684791d7a00fc07580730fd2205c00381252b5607047e58e1902b9002e00382a500163f240008fc71d7a3f0c02683e908d6146c2048a731125002e002825a800f002c0038fc5000a3d640008fc71d7a050c6f783d5007e03ac02040319d7a00fc075821c801700147ac8007028e002c2968031003e453c2d740318a5a00147ac8007038a453c0a08017805a2fda005c0051eb2050c003cfc5000a3d647788007001614cc0a88fc8801700047e38fc507da134400580011f8e3f1477880172e1e115c1f684d1000e3af408180630112000c91a8fbf066e3cb47e092411f2a012c25088ad0faa08448e48fae802f00047e383ed09a23672005cd9b1031001e6f783d51d7a00fc0008fc71f8a0fb426880eb001601ca002c0491cf6001c002805d1dfd0016002863501de00047e384d30376022475e8053022201dc8d6920324ea20dc40d91af0312062c0cd819903ce3cb40278fc5002e0f5477880312985013e0278fc31ad60fc402b8ef100be) (q (ReplayFast.packedGroup 6 0xde47204009801208441ce85e10c0205240f98227031a08e410b893f227e086410e8ce9041a31aa11cd2812232100c71f8ce9199a1c5c7bd4227831a05240f986f50f024a6c3338211073a17840c4837d044e12bc32c9299032239cc88c871d050e1b2423f918f0f4a373449f87c7012621841018f9b17c6142c15a4227829207cc3338211073a1784113816523f64f9c46e88d30e3a22043878287070a1d1c397892c844f1bd41b9822706f63372113c39d0bc21d9c38b877f06f630ca0f9c149073a178430087770a5a07cc113878104721d9c38b92230e3a564433f4239842213bc0c54227842e572a10ec39d0bc21d9c38b892100f2349210cc2190ece1c5c4908cdf163e318210ccce9163e31aa10bc00904220e742f088d5040647ec6a641f3829208440c4837d0a5a18a42f484af042e08ac3ae93491c4207cc50284e7096a373438882bf28fd085e25785e90cce1e0410c89e682930024108839d041614b431482510cce052410b85e9095e279c3ac82198ec2141c3c842178c021ddc10b414980120e741058251042217840c486010eee052410bd34d073a082c2f088d5040647ec6a74149a5364a6494086590e3a38cc4d0400984220e7410585e10a5a1a3c38f9589164a13bc49f8945031621e445e88d511de47ec0a480091a624a046a7400986fa00248ab8d228013062431485e9095e4a04115875d0eae16b49a497370012449c5028f5f09ce45347c18cca842308449d28211236a106c22b8671073a082c296862904a21c7cac4893f1286251443c88bd11aa1f8c47791fb029244649588d1f0d9e2ea42d18523118a304a108c39d0c02472c49f894511de0844b7384ef01c22fbc77e8cb717b21c64bb54211a396251c447839d127e25fc2b5856d0ae647cc0708cbb1cf232da106c5ad06e1082e2f083ea82930e742f086010ada13e40a4851f051618ea104d39d0d8624ba101c76724c107de11b82ca828f051c76441f3895e00249a441bf84862dc413d830d196e288c0df84ef000617bc38a8ae1097a381c70484a90c05079e3ac9382838b2d3c0ee8aa6803300640594117a90e0712003c779000d00f601e8116812f5af404b402d805a0d520f1c77311d907562f78c2083830e7c0e04159a90e0562017c5db258d00860178020801f1c9c007418f8bb6063a0e5c7c9041107162f88eb683831c6499141bf80b23e0209ad26d19f501d62d59542802f005c1bc801700ea08b403e818b01c22dbca43972917121e045a88717026a042489c892f25822d845c2813107321dfc23183af036f16648174075836e2cfc03a81bd81c225320dbc0170a762d443bc80e116de04d41cf82fd27da0c0c6f985d717121c743c086670e1e1eec97883352e7e1e84c2e407d802e0de419a801700ea03040708b6f026a266c121823f167e01f44b681b70d9e4e24098890b0e3a21020dbc99b048601f47b6413580ea005c3b3876903162dfc060c379082d01d60608b5100ea14ec00b40c181c22dbc55680c1170a077400b8779036e2dfc0de83af0f06162c2828135068a5cd483085f911121d1c2c441bd955a03045c280e116de346472141b781c22dbc55680c1170a07742f08769204604d60708b6f066e2ab40608b8503ba0e8400b8ec50e2e04d40c540c1802e16ac3e2807506f2146203ac0750182066e38b818a818308fc38c8b3e80fb0de400b407581c22ab400b80c10d9e066c0db8b7f06f22dbc55683a1002e01f421e8075075e2e14498820b2c921ddc68c85e108f635e4911419b81c22dbc00b81dd03362e120dbc0e116de2ab42f187692045066e1bc939c818303845b78aad002e03040ee8b8521560de45a8939d125e1d643ad87570f0243745c4823f02722cfa060c0e1155a08b4060823f03161d9c0708b6f0742005c909920f170a175c9c340c196de2ab41d08b3f01820f1c38e871f110e2e24430866706c6240a02bd6b12695005e0708b8b03362ab402b81b723a6248c3f1891f167e2dbc3b28017232a1c6472580e50e3a17745c49299170506de02b8b3f03362dbc5c587651336521c151818b1b9641c449a8423020a13c49f641999dfa062a02bcb6f03362ab41d08199170a3bf402b818a83372e2c5b78199170a066c77e8b3f0e320e7c00b8e3b16fe1d944cd907d01ca43545c485db020a2e0a0ccc62914ca06620cdd4871ac506665c28b8b16de2ab40ee85e107421d940cc948716a205342318fd683332dbc55683a11b2d015e0708b8b0ce2207438b8e5300ae2dfc2ed85e317062ab40cc825316c1015e338881d17161c5c72987031ac6015c55685dd28ea2e0a02bd1d3123642b448e88f50e2e266c0cc8b61064614d41d78057170654e438e871f10822e243c4866714ae5f720cccb6f23a6249c4478a2b002e47b209ad74116a21de409a80e1047e2dbc00b8fe1167d04d63c0865f0de2266c38e86c51bf60864a408134832f21e47db418d83ba0f4a0c5c18b290e046c68a91390319064e1b6912c831b521c644801b188a064c585818d1a26199c5978d070b0e5f84686419387324e246868b8705fe58e430f8d5e831b367c5c3418b81c232fa0c0c3a1264d05ae0b2801082bf1d0c6f9415782ca44849b541518e3a1f0a027c8bd11aa013a0a3c657127e250447a88ff0d36391209cc77d0e3e2f2209bc30d203504d633386f1016e) (ReplayFast.packedGroup 6 0x28d438f87750e2e488a012c085010e07bc1319313105a46e49b590ad106a17841d081a1024e0204147822312f228444ee8661004a196a147c7671f15098e111812712ca070c1cc8879110e45644ad41ef83420b3c0f78253146107be11181a103de094c00841ef810a021c9b58879110e0e640d081ef04a71f14be741efa2b226a20e1c127059e0214043896526d6259a0d1c1dd22924c4a0d0c1a1038627620d0c1a3024e260c0f785e314ce0b3c51f80810106021c0e0885f2372098c0d08a1683df068c1678a3f024e260c1d08083010e070c4ec871903822194431883326262a54a3a902114cd070e0d182cf147e049c4c183a10446285c1318879008a26da0d1c2cf147e049c4c18a870bba068c0e189d88347020c04381c10346234c42f41c3824e260c1678a3f010a2a1c2ee81c326262a540408089010e07bc53393f10b3e5bac53d84f702ae4f9c50b871d084907be0938983059e28fc04285dd07420204044930b11ba234c44082c9290e098c54d8509142d070e09389830bba0214044882d11a64c2c2df8a6709fe0bdc53d93f11529049e0938089010a07bc42f88d304a62a1c16d812704a62a1c0f7885f11a60224042930b14ce4fcc0e141a3810a02240d187450b7d094e0f7885f23720b3c0938a3f03860214043936b04a6285a0f7c12703de276416781a5147d07be179812703860b3c51f80a91dfa2a6c0f78a8705c2235c46c88f70fc6202c11689b70e2e3afcae28ae5117d07be054808102ee447406786b91cca07bc253828e85e7049c50b826310fe236c1708367150d0b860e18127010a02249858a6727e20b6e2e08a7a84c70b3c51f8201810a021c9b541a3873e020c04381a28387049c0e1948713f5070e1678127147e2a5404389b7030e2a1c0e189d905f25604bb885f90c02285c7498a7a8387049c1678a3f030e2a1c19b808500d2285c0d3d2a710ed049e1679389024d068e38c8df6830f02140448edd239e549a093d139024d05c618e8200824f564409381710112020c04383b10346061c4dd8ff31d360bf480582db06a1061e0b8812703460214041808726d621f443181a70382061a0d3c5f9010a021c9b58881128e21fc46d887d10c602240d289cd1dba472c4e49641138d069604180870381068e0428089137a27fc51889df0736471443f888111b6251c76e913f239628b42fc9641144d049e0b88085024e17e4ac881a3137a27fc4ef839b238a47ac89f41a3ab22049c2fc8171010a020c043818704c60bca0c3c085010e0bd44dd4127824e56441bc83b1010e3fba093c12725e605c43848e730e16069418582e10346061c0d381c3117e3f74b9d85951efd069eb5888bf27223f720c3c1a70f761c24385879f0f42061a170c1a5024e020c9798e9e83871e047f541a585c2070c0b88127061a05c418592f301060c3c31a87370e6639bc74681a507dd0c3e04186311d390b860e1870b02e21c2409381a703461eec18583590c6a0c3c31882e0830f068c0ad945d030d0c3e3cf884c85c31cdc7b341c3824e05c418582e10e12020c31886351d5239d40d281c30f7625443cf879928325ab474742e182e20c2c3858709034e068c3dd83590c6a2134318879f1f1d049e0938709024e05c404280830e160b847368f5306b21cdc79e42e1824e1c2c0b8830b0c6a0c3c17085fd28ba28b2187d45d0bfa2722170c083010e0b82093c127010e021479b8171061a1cdc7984127810a021c79a817109c239940408085010e0c2c31a8f2501ea049c799430b810a020c0438a3100222734131d36b10fa218c0e04171811205c404180a92272021c74285f72cc63a6a0b8c1710152399489c826323f251ea131c0a9061505c6131913902e202a418887830f0a1e041d8973b064a061c1874311a27205c41889331064a4f2c4a888c6864b02a404280831ccd0c4605485f7036202a40e18430861f020c74f8e991cc214dc53785fd14d5098e13181cf0392033a131c171227202a46ad90f10d7242cc9e585c700661d8c31180830112036427384e30cce098c45f430b8106021c74042639d46098c73f4171815238e4054830b02e23ab40448083095e3a6a185c5eb03610c260428089010e28c453f8011000649ac9b542f7810a022476e42f593721de4b3042f393fe2774ac0899085c30704af293f4859f49541708089010a0b3c16b8a871382299c98588db128a44fcb9389fa85c30b3c17082d70bfa2a1a170ca9506ee2b9c64d9009135222fc02989ee859f0b3c16bcc9729cd0b3e167898301c212bc1ae852a859f2a540408089010e062407089b7059e276416b8a9b0dca12bc32c88bf0df608ac38f8ff90e0e422216bc0e1047e405c7f442cf8e320e8c2f08083010e270453387690f6e219c5e582b685970e6484f8a8b22b2212215ec5eb0c6e2a6439e42b5863a2b8a015c57500550ab63e592a8854f11cc22a41f792fa07da152c09113d90a765be8ab903ba2eba028c05900a21252114c6570daa08a2145d73f1bba0b12144c5111b1509d62b6904c84e3350c7248d4e84cb1f24103853900b60b7c192425b831615fc12d425da90e00a212dd517031509061208d0a84730bfc57e422791a2205210ecd6f21a907160e28b568433005c17d95a2842f44b49fe4211847e0cba106cae70de25ba20f9d57d168d063641581ea8293))))) (q (q (q (ReplayFast.packedGroup 6 0x2d61bb8ae7009102b61fc83ff0d99018e069806301f23ddc07d80c51d063a5c76681051a7e40cc0568f0b03724bdcc2c80b4815b3a5c7668ee30ff620f40a5904f0c724a0c0dd9053251a095c81f846b1471018e82280d301f203ec0628e8300c6413c23080171eee18e48018e971d9a041469f8ee30ff620f417f80ac80c7009406984cb00c603e47bb80fb200603740628e831d2e052c7858ecd037202ec8298105016a4bdc77183bb066e1fd481988a91d5e0b4c82b4105a0063a5c14f82ab28c23eac89693fa817706e431a80ba81a7490419a40b59d063a5c9fc8e011d9902266a98bab049e3192043c7791ea90216beb841f0a4e10a2040c2fb0f7a368202ec31d26320a5c162880b21fa0f2416f80a1062500b6030805d05050096a438087005a00940448085010224fc94a871d256e261a012c089004a021c016891d0ee61e4c36b88bf0dc2020449f89cf29065c02044c0d3073e049a043c98d010b0094016891d26b50206016891d004a02048e98085010e034c012876d1ea200b444380838e6a47b2040c02d127e277489f85f9252a1c7448e802523a6022404080831421020636786612e0e02dc92c8080811300b448e802501a627748e9893f252a221c4b283a10a1d0206016891d004a428c2b5808112ae281ca4c857b140658a400840838dce2642016c02510f2020c77e802d0082064a016c08301a60eeca4382b5004a020c77e80d307760c740168afb005205a2041c02d10c2034c0128083010e07049ad8986805b00b405a80d3077600943c782ac805b041401680b511aa218406980850112020c043811304de4fcc0e089c90b82271a089c11301a6020404180870382273c83e823b04862a12089c25d004900b60829375020a0a5c18e97f1016a059c98b8081046e44b408985f5046a00b43dd82ed03c2077a089c105016a08dc18e81671dfa20bca438112820b02d443c80250102067c77e8193020a264437381a1046e08f4409822d10f2064c47a80250102104c151842f131e100c33d88be83430094199831b0545067e0cf8879032621840698083020a26eca3b89908327034c04280870325067e43080d30106021c83e822d020a26ecb408990820b21e4082411381a6009404082a312f62a149898a8c820b080406940b5804a034c05a891b215a041443c8085010e1db49b58a07052e067a05ac10511aa0214044930b0342044c05a8a810082009205ac0d3077600943c78081044608dc11e912b01c65cdc1b38a9f25d219ac3e59349095e02d40448087265e45743208645054e43b48a08ff71dea3fd40d48f608227022404288d5261621e4069808702264dac9ba8a0a8227088c0d18ce7095e17a4b9b97c102260cca0d1c0d3077625320d0cefd020b2354040808501120684330907d045a068c98581a5139217a46e7819105ce4fec1c781051c55069643081a501a5068e43080d30106021c4e1839f055e0be44cf41a190c2034c04181a10346270ca3b899e8347068443080d30106021c0e08089010a2354985887901a6021c4e4936b13760e3c787895e834321840698083010e07044e74193a6d628420b4c8bf248626b2069c0d3004a05a40c99487287a1e543c986d7117e009436786cb010203844d6874901fa268c2b8899e83271db40124187922610fa0b4c0d3030e24740b480250d9621e40c989f303460684508419f8f7e3b240cf41a3810a021c98641a1923642b414b80250ee626b43df88a7033f1c74bc988be83273bf40b4c0250d9605a44e7907d123a235404280890326272498589c325521f2476e89cc8327246c8568661004a373c2f481910e3a0b9c9fd957503d105a6012891d10c2247c04180870e32064c1168169056e0e8c1cd895b132258c44d49507052626920c9c0250d96247c83e89f3135a078c38e871f24aa22fc54692992a0e2a020c3d72701a505a6041808720b1034ea438025010a021c4ef8773132e50f448e887901a626f477e8a3500520ad498689fe81a700944ef8773132e50f448e887910c2021404180870e320becb4a82b3042a27fa012c169059e061c4ef80d3004a26f41d181a1010a021c1bc8997032620c4416886323725a544ff90fd045a38c20c9c2cf02d2067c0c98a30833f0b3c0b481a1030e277c0698025137a0e8c0428083010e17840cf913913fe5dec44089470c6a44fa0c3d591034105a6069802503420e840b48987030e26e485589cd26260774419888d29b1061e012816903420de40698085030e075c0ee89cd1d1601d44e385d70bca57544e4418782d200940d0808510ee44e44dd416981a60e84093c083010e0bf4a9781c081a7049c167896712b600944af82f90106021c38c80d282af05a489b4025830e064c01281a30386000c53f85dd059e28c40d080850112021c2d281ef00224dac0ab95d510f613dc3a5875314de21ccb308783290e17e42b1943713dd07be89c81a083870b3c0d0851722720c220d1c127030e25dc0c9d7e10341061e0128127010a02240d189711dba061c46e89631102070c0c981a0834700940d082cf03460e845169591030e277a0d1c02503420b3c0d18a2d2b2244e44ef858713fd00960d08127059e02040f7802512ce17842f48223095e27fc1ce8009144e1e0c2869251269238849b281130bf200cc00f8a210ec63d343b48661117e) (q (ReplayFast.packedGroup 6 0x1c040c283df1f72055440f401780360bcc00b87c50b560de43d487810032094c684401985e6006c00b87c506f216ac3d4878101c23304a438c4700322c341d08db5075e01d430280232a15006600b93890035005ea4380e1003644e400b8c7100321974047818b0ece32f457985e1185a1de403e8717051e507c440813f8e3a022e045977a811f005c65e801915e630b450e807d00361bc432f80b7011e31c40048587075e32ec2868ac10fa1023e00d807d2e821bc432f80b7002e2874047813f04760c740c2408f803601f46d197410de21e047318a968033005c0cc8057002e32f403e801b0f02066c1d881a300320ebc1bc867f0c0240c40f493ae803301f400b8c2d143a32f400c8cbb2a4e24fc46a8f2b20ed006600d86670f0217aca5f850d14121d8c18f8321011e006431e884109662a840ef85d2803340ec00c41a3803608640a2419ba272006a01ad4d9111e0a3a00bc01700360de417f819b077600d49608ffa806b006c1bc83bb061a50cc90481c30c7a4f7c01b80350346397cbf4419b833601f400d810906f2005c09882ff043a43541068a82842318b4101419b80fa066c00d87170e32062c09f8bb883371ecc1dd807d00361e043bc819b2ea21bc410c801504dd066e03e819b027e006a03ec19902620bcc0708cc100fa062c3b3801b002e1c5cb7883992272322a060c7670e36580a03ec0e105e6343c10883af0c02006c6238cc12396390c49f8b0d117a01f406083792b0204c467b8bf30ada1a94a74421180360b9c08482f300361f1c6608a55026233dc3b493ed17e608fc00d8ee104210b9e173801a85e70bcc00b80e1290e367c61642f3802e0cdc34780bb00350b9e1bc8db484831b4409c41998212006a04dc1730251006e04d876d033209043d980e1290e005c00d83d1063a05c4199811b2b1a08ec10c943d01ca0bcc1cf8cbb05ce3302179c2410f66066408d809b01c2006c10c80e50eda005ca1e948707a20c74199823b2b1a05c45f68bf305cf57dc52683ae8037521c07081991dfa0ad400d41998482026c07094870d5200a40cc42418482046e04d948702350b8627d85fd1bf20eca16dc6791189090604d80e1290e3bf483e807d045a09045ec8c2d0ee623b4bbc871d123a5c1c43085b48483026c03e86ed23a61fc4493409b81c2330ca43801718920bfc3bc88a704a2090458783a11be6456438e88870cce21e416d9707050e427c646809b263e2fd4157827c85b7005c0708cc304822c3c1d09159110e062c3b3871720c20ab41188d111a1651d467c4241a90e03846618241073e0e645fa82b519190906a438c49002e038466188a704a21de417f94cd1be617e438e866705b6006c18e8dfd05d2588c12042db81c2330ca438c49002e456444388790ef20bfc6f9871d299a17e445382512e0e0a1c84f8c8d063a37f414d958d149a090204dc09b0e322fd204dca590e2e026c0c542cf880e15e43a742c586523d1215bc78f0dae5cf2159cbd505fa31ea157c22d20f90ab62ee88f085571b3c4d98a6883974ca40e5406380c61522141c0e1053e407c070829f061a1c0c40e9487201e4dd41d841bf8cc23f7c4d9822d0d9e01aa095c1bf0255061e5c68fb08063061c6a08efd006108461bc8210830f2e7c018818719ae0bfc14191ed193e521c8ac83a1056a2c82141cb9f030e335c372871700621d9c4448885111e247c85691d304a20a0c14780df0742327c590948705690a0e2eb93871a7a18b4ac8913f18b100c60c38cd718120e7c0188d410e360bf45cf86e5045e0aac44388f510c25bd433e82b90bae100c04984c48063061c66b8c09073e00c417e871905060c342d5818719ae0de408481171ade347459085e321a900c6604803105070a0c12842ab973e061cab28cd6850741f4116876d173e061c66b86ed022100c66048187173e0c341bc8719030e335c17c828316420e7c6b782ab0d9e1a4401842ab830e335c17c8d3d20061bdc15542839a7a2e7c1418c591b860aae27783ae8507061c66b8d3d03ba47bc44290ad05f20e7ca668979088d061e16b818724aa34f20c3c9c1290e094468e857b26660a0c6a0907d0476090c0708a770f1a198402f8d3713960c840c389528507010412841bf9f0e2f3a02bd487004b00946668057199e30bc05d8b7080af015c3c78efd0505015e0128ccd17b61c64ad280e4804b0aac66780250546332a012cefd0556333c6178773004a32dc375879312461f8c3338bdb20fa06fc5b895a5045a23148fa871d048e015a155c025196e5f84153c4ef00050a2e3e283790d2909be32f86d90d8900961378025199d09be5b8826f20fa0a2c666871f141a08fc5ed428ba36a09be665802504dd0a0e665826f8546333a012c5ad004a3334080c6f50201009661788a716e10036012800c84cb00945634263804a49d212bc02510b9085e01294f28403009444f4185830a197c12241ef9bae0a2a0f4c4e72c91079ebc98250835306a407041e19dfa0c320efc0c3066244b47119150838708f419a41b99f1a4b5a0d4c5a904c90696256835c834743f410b931483431f142ce81e712a901d62d58e8b0f8a146452792411eca01d2084ca750211067e2fe860518a9064e00f800482d31b6c46241279a9a456c6a34113ab3a561c5ef410582ce204a07dc379041102ee12783790091) (ReplayFast.packedGroup 6 0x22e1a68eca80ef08bcb534075802e004c03a8ba9010a353c37480e119c2521c6318b2b00ee349c055952101160e0c60984032aca53dc20240ab80ee349c5d480c11826022e5448e291b5e5f4c01081671a722a1478d8d4a80ef2ea43b385e3246d01d600b8085016a04241bc8075011615bc2bc80ab00ee34d47458d4681572e647458ba280ef005c3748017080e0de410481310e2e01da045c3790212521c045801680eb0de40849487002e01d4045c08b0f0224bc153408b971e312c05d8d2480eb042400b80b500ea022c78e8bc4811701d41bc80e1290e005c05a808b15f22b648ac8973110e221447a90ad2c0e4a54562871d108218f2045c5e3002e01d405a8bc480eb0de40708085016a2c9c66e808b03ae07746a385ab00ea0582045c0e119ba521c62f8ba52e6a221c444888510f221cc856929522723294bbd963d041a3532042cefd002602d404580ab18262ea40428ecb1a4e1da46c991b504a102ae9d2808b81c2004c05a80ab01160394662810919c1039605a80130156022c0728bef1d95039605a80130156022c2eb9487002e1bbc0729387219604c451e813906ae111cb1c40e58de20a2c07e40ab81c2521c5d48b5516ea044c18187791be603945d3408b81c2005c00980b501162f7c670810900ae1da46c98cdf09de0a2c66d408b8026022c0558bef1a4d02ae070830d002e02ac5fc8d9f0846368c60840ab85f21bbc9f68d9f1aea35bc37887a31d6a3492045c013290e03843b4808b016a02ac5df81131b3e1de46f98c1101cb1c74378878104dd02ae3b493ec8117304c38c96028027004ca4380290471004ea1180e50026022c073876d016a476438b8719181e41f4121823b0cc246d420d86bd18220314453923b01562efc872834323750396009808b016a2d1438c94871ca600a40cd8ba501ca08e2009c25d043241f411d82430116039c11c94470cc2004c8da841b02621af470690e484332cb42d9853f0471022ea438efd01ce02d40148c5f194a2e940f487e501c2353410c871d01160c643b6887b1102247c439894726661e4c89f856b062a1b3c2fc8e551a6908663769230841b0a1c82140e784ba039a07ec79d0261039e11c80e7000a0832072cefd168a1c6407291b5174d039e11c876d0eca039c0f4907d1dfa08b4089821916ea2d1408893ed01fa3c7210cc1e9016a1bb48da821881cf08e412280e722590916122948716a909161229487186509163b6943d124e223c376907d045a198477e926d016a0444a6c8ac5177e07741a18ecf181908e63b68017290e0384375823918be30cc83e8efd045a04445df4239802e1bac070876d03d241f477e822d04722dd40888b44847303840f48efd022641f41168661002e1bac3b68765016a50f4493888f077e2be45ef843517de331210ece250d3d08668e98927111e47d41df96aa800b41f411d824306ba0014152420da25a56540f480e786d6317a05ac0e7016a08641d0820d2b2a3372106c0b5225a0974106821907420dd46704219841a2cac073825d164d0836a4382d70f1e083410c82050169083610682d716520e8466f420d85ae083410e8d9f15f1087616b820d01ce0e8466e821d0a7608b4b94421d914e30ca106cb7507422aca05ac553041a0e745b28c77043a32a464d80b515ce4074612421d841a0e740738ca50aa631dcb938028841b154c0738af9164e083412e8b2a841b2acc64d80b515ce2b641278b2881cf039c77e820d158a0e745e8420d87360e8c57440e7a6ee039c5628ab3073e2be44c28ad9043a0864595820d049e02d210ec0e715664ddc562839f15f2038417d87b301ca46d410640e7a6ee0e8c1d08bdf130a03845df821d182641f4731812f041a039ca2f86b717f2100c3068c02825f2d14127812e843b0e8c1d08bdf0f1e2b9c10683a30742304c5a28bdf193602d41278bbe843308641d183a118262b9c5ef4219958a2cac1cf8ae715f1083660883a3165107a619b8029029a07a466a820d00ae3c7c57e87730f2a183420195f722323372106c20d26ea00cc10c95090446091210cc337041a00cc0a6802903d2335451b877319ba57dc3ca856b11c508360a68337005207a466a8afd18f64c44671947519ba36fc26c40338cde00cc14d8329058a06449ee41e9866e00a40a683370f1e2de437692312e5e1c7467497930cce5e8a0a6d72f066e00a43b9878f041a08641d081e9029a44fca858e43266e24fc4a0894703ae21e4439888f2ed2142c182829f04725e4c10e8eaf2eee1bb41658b6884730a1c14b909f1e91053619b8029041a07a410c814d2e6a075c90585f9060a1cd4858821d8ad6192a0a6c773110a567c0a641e9866e08641d08773077e53346f9871d029b0cdc10c80290bf2221c1d087650dda05340f4421980520962106d72f066e00a43b987650f2648c48cf891d124e1c74447820d077e28bc57683a12e022cca106c20d04722ada106c5f90e3a0e84398915903d30ab41808ba483471db40f48c3715ba0e840d18bc3269e1d7c98f871d2462066c6f941a3834607a656e8dc50bc65cdc2838c4e834730dc56e87190eda0e846d386b283371cd439d8c3c83330eac803418b85225abc163408f8bd602a4255840f098501f6379945f068210440b996191f1a23ac9264023ad9206aa00dc31d072e058caf04019802e))) (q (ReplayFast.packedGroup 6 0xa1413f81e305b601b4123824f0e3a0e6c66f9707269631dc03e96b1063a005c341818521e63822035c2ff00321bb405294870026474c48e8923124e21843f1888f23da02cc61292a3177e0abc03540b385fe006437691d3124e223c4918855005a246c856801303124a5489f83c50e461c940dd863501690296a4380270166044c07f80a5174902cea4380ef016503fea4380ef8546006205ac0ef04c502cea438027003233745d28c5f2ef2249c44780a52b6a0efa052cc5f00325de4493888f123621bc48e88790ee6009c66e829f014a32943f282ca814b004c01382b480f3062c0ff4027ae4e03840138efd003201e45df8b55141a1c7c8da8c6080f303840098027014a01e452591b51a4901e6013801901c20294059807900261984a238efd236a329c60881f103c61c741dc841b22a902ce013801901c241f40099631077606245d18ba7047619cc5f08b98814b5cbc00c407981c2006400980271dfa01e48e9891d2c621984a23907d0bee069486791b5076a21e400987651496256409883d906d206b40b180a511e2471438c8bbe814b0e6c608812f177d01e66e5841b01c1009e29580128033004c0138d4f1dfa304c38c8a890cc200647ef91b5083606944d98ba9045a09448aa845d0d9e0bec38f87411212243c429888f04fe14f40468ca923da33841b489588033009c6a7866100263bf460985f7151201e434592b108ba1b3c00c8ca901c233848aa808d18c61de45e4871d048608ec42089be811b0c8c1b2839119ea0e4a00cc0e1004e353c77e837d1efa198403c868b25622a24046824304762564a4383b1003101e60138d4f15123b940138d4f00263bf400b8079014a58c42fb87ab096e41e203cc01700f24954052c4ef1a9501e60138d4f00262a2420a842706560ccc2fb823b290e26fa02cd2550261009e38b802711ea01646548079002e1b8c05284030cee19f432a822d025a213c60940a58026029476c8c12814b01e400b86e3004e23d438b8013025a04e433e407980b232a4009802710c22a24059915508ba02d476c8c1300f2024c05280ff19c207047d48287065608ccbf88365234103fe544801301fb0e9c09a407980262a2403c845d22aa17dc87284c30f961c241d39314816b004c02c8ca900f202cc22e9155151202d460980a921ca29b41d387ca816b004c02c8ca9016611748aa813500b232a403c801301664554013886115120d941d38c6319c21f2c12090e504a2024cbc98287038102ce02c8ca900f2004c01388f50e2e17dc5448403083a103c722832b0466094400780b31826049c07f829b071a02d438e92f1096e03f40d740b5883a009c47a84031c8a094454480591952103c195801304661c5c0598c13024e03fc14d8f4d1a721ddc3df89430fc602d207fc667002617dcbc983970e261ca40b984b712c21a8412f86ad1a2e57a47d180fe824f1c5c01388f5080608b4af4867c80b3009c47a87170026016400b86e3024e304c096867d080604e62038d2701c239ac2cf8a64825b19c41168282824f004c093822d0379049e042801280b3009c47a871700b2304c059c0130bee2a24af48085045a076c09c894d25961dba042d2970cf90166013886111ea1c5c54480130736433c5d495e9045e0bec4128e31080a0ae412882870806024cbc9915521ca297c3e581ed0165009eaf4801300b23b64609808519520e6c02c8907110e1c5c3b38671002617dc5d488c5045e18ac4128ce104a2495407387bb0cce1c140409141004e04c202cc0851952100c093828700b2304c1cd8ba9045e101447d8e3080b3049c143808519521c5c54480132ca212b414a812d0e3e094402c813983b617dc3dd863d07ae253202cc0132ca212b405484030bee2a241168059133a19f447991b90272318c18c9279070d04e64c78115036104b6093801305220a5448396510e1612b425480a9127e1c5c2fb8a89252a1d0463182ef03b601644a586a71a7206cc3bb81ff0259049e48387170026049c60980a9058e0bbc0738740824f241c0934085810a4dd2093c0e7016903f607e87cb217a341488e40fd83fa10c2073c71d0e3e079a042c01314ba004c4838671151202146098d8107520cac1cb81730d021c7405ac8f91751021638b8a89002602a414b91db07520bbc1958741269e1c744e24079a19e004a03ac407002d012e3b2891d1236249c47890ad111e394459e40358c5e42c42b087311b05004e0098379002601d4720801300ea3c8c0258013006a30cc5ba80bb19bd00d60098379006a004c03a80b5010a1dd438f8079045a0cbc3b0948b2fc204c43df90ad0591021601a871700961d9c0098075016a2e9c5948c6105fe58e486a90610bf23ff478a4079ae5200d2025d591002500d60098075010a2c9c01a8c9b06da33747208ba51b3e353201acba518be00d405d8d4c806b1a3c57386f5024e33749058f1b1c86221469a85f9215a1654a418e548027004c0259521010a353c3b38ba9016a00d4609871b045e08a412886672bd2020201ac013010a353c38b8013009654846a5803519c202d44e08d2701ce01e469c40e780262a2403a803519c203961ba80ab8cda18f2045c7c90395012e009803519c2185c03a403580262ea40428d4f165602d40258d4b2a42077401a404b802602146a78075016a16a4045804b1751) (q (ReplayFast.packedGroup 6 0x14c66a807d16e603ec0428ffd22b617e46f68030810b03ec943805319aa2dcc37287170ece01f40988911040623dc4298907010a2f744fc822f04fe091c077408599a62dcc372808501fe00c46f68e4526aa532a07fccd300fa28a437a86590c3a532c1bc905281f7014c66a8b730dca1c5c00b80fb19a603fc02b8131059d03fe084807c81f703ec03e405380fa4e9400b80ff06f2521c5b986ef00a6015c56987691dfa2f7418689f91b26400c378803080a730c45b9807d0dbe108c6d1805281ff01f477e80ff27120e3c669861d29960de418689f9200103fe77e807d14523df41bc895880fb336405c8b7301fe2f7403e8cd5236a55bc018407d8dc201f47d040ff9dfa010466a407191ea1b9438b894d0cca08b432b807081771b945ee89f9045e01f4428827f048e02ec03e890701df209447c80310e3a199c0078841206d021638b894d045a021203ec8f5045e377c038c0710061014e029803080e323d437287170cfa100c05d807122b6005c0d0840700ad01c63c088f50e2e19f46698071010a2f7418689f900fa334c02b8131080e14a400b8c750dea003c149831d210a532c81240718e2e199c3b38af70bc25ec4b918bdd18ea0c7498b934f049a2bec3b183ad00e102ee0208cd88173521c01640978532025a05bc1f70071014e6eb8052807717a4009402d807602945f7802c814b1bac00b402d80763bf4a23802d20fa090c38a8330805b474c48d90ad123a22f401d8efd20fa511c121823b065a19840708017016a004c01680570afa0ecc2018685014a00ec330868523a6248c42a907d0476090c11694471dfa03843c78017061a1c040c283df017202dc17d978681732f745db86050fcd02de17d8e08814b1e3c38081852bee2dca016c03b288e474c48d90ad016a004c77e907d048608ec196876d005a029202fcb4100be2d1a052d1d3123642b41168111167244fc7648605169606145a1402d8076511c8e9891b215a02d40098927111e248c42a907d065a1db411682ff0222201c142802d014a44fc1df824b0c0e17f430483c507420992052c03b1dfa02945dd40b5a0fa21ac9ac40a5802e15f448e88bd007641f411d82430cc23bf43c783b32bee100c5de8685149a1c02049c16f154100ee151802b814a03843c7881d005602d405b809325a200ec9d786470f95024e0f48add012627d40ee923118ca1c74b758ee90ec2041205bd26d063a0ad49ba816703d22b74049823703ba2a1463240b5805603843c7881d23a6249c44780b5144a02ea05ac02b01c21e3c40e80a524da02d40f48add01260774632859f0066238a05ac0e1014a05c489a815904b6285499b402b81c21e3c40e80a5186e07a40ac913519c600ac66a40a581c21e3c00b881d014a02d402b8c3716f215f43b991d3123621bc05b82b5216231ec38e83192c7a0cf467482470cce0d1c97840b7923621bc48e88790afa2de461b90b10e3a02dc63d8a252ef658f4143979319d102de0b8937500264ce467185f103f62a6479040b581c2005c3c7881d016a02dc05c87730f26249c44780bb9c9a0efa05cc0b701c21e3c00b881d014a02d49539798816f02dc1cf80e10f1e005c40e80a5016a1dcc3c9891b215a384451289d102e24dd494a8013105638b438e9339182a17c40fd95cf20ce1f5a05bc39901c21e3c00b881d014a0ad41d88c950afa1c0c819815320d502d60528c4f16b2474c2be8927111e42c4ab280b50e3a2f0c1cc8235185102d64f88189266e42c41e083bf2aca17e40dd871d09b6075c17780ed05a62f0c1318ee90bfa0af400940a583d22b7461b8c4f0bc60e8402591d2812707a43b68add030230da003c0072d4209f2035c61502f2061a013c661016e4e3ca2384af1b9e064410d80e31d824d2200cc4ef002d004e00c8093004e004c0358017271213bc66d409381c201ae00c9591003201ac013859529ce024c66e8013014a02d466f9297023d02d6052801301520064035859529ce1bd4333894d2ae6062c6fd40b3a26a04c2052c01900d61654a73802717be024c66e8b75104a040466f4093803202f4035c01900d6456c01385a729ce337c3e2914b16ea02ec619406b804e006430e806b19a2336c300810906f216b413a805680d73c8c00c4027803202940a4806b01262e94a438c5f004e303cac085f900260064509806b0126005c2778d46804f01ac0498ba505fe521c62f8779014a0eec01383992ee208346f940a5a90e01ac00c8379009202940498efb18bd024e00c83790776521c89c83b1012604ca052c3bb290e006489c83b106f204cc0358ba50127078411f81131ff501aea43806b0032024c89c8c248127521c03580a506fa004c3b3867107762d541d88bbf0e360be4117862b2c06221c2eb886128ee0c34049818d1f3d02961be80a480ef0bf400395810e4601da035c3bb066e006403583b10166044c0a24077873e0efc443886128ee222442988f50dca0844202807708de02e2059c0192272029600980a90bee029419081ea814b44dc00c407d86f20b8a035d1390031009e00982b51949006600c948700d62d543b9802716ea029477e907d02262d1411681112f0a1bac443888b002e21843f181be80d700640528661288e521c01380130dda01ac6199779123a248c43088550fc63bf483e8113061a2f7c11682430476) (ReplayFast.packedGroup 6 0xd41cc839b0ce62de45a48b9d009e433c009808500fa0f64ae74035802a010401a852b16f10196050801516c615ec999891b215a247446a88bd132600a40678064814300a40328efd01420e6c5a080150af64ccc48d90ad123a235445e8efd1312033e17080b5002502863b68efd20fa02e400a86290262106c6e586b323a60e0438c866100be004a032cefd002a18a40988aaf15522a942bd871900c900a6020818900522aa41ce8efd16d100a600a8629026201040148b6916c63bf42bd8f4f0e322cea014c041005202840418b92814300543148131008215ec05089af0172082c7a78035173a404c0728b78814300a4041d1b5017101e66fa801280cb511403285fe80530054314813100825cbc5d88b9500521db42bd84ea80b7292c0164015808202e4a43805b00f22de45d58b59029a310c0208b790eca2d24adc93ed17260054041407980b601e405c80a101775cbc8da802881431db405c935f0b5241f41168efd0e3202846e5945f23a6044448e805716f648ec2fc964f160e2aaa050c41b017101e683e805b0476090c77e80412fb202e43b28b77168e02849f6405ba90e02e40c980bb20fa3bf4121823b288e244c6e5805b168e1c644e081311ca6565403c405b86ea1f2410381a900b62a4205dc0b90082185c5d540b7848641f203cc39b0021016e18e819312da016c29c891308822b2416f953f309e01e2050c5d71a4204c2047c08f052a05d401c406b852a212a027c5d90af6013a00fc01f095e038c03590ed01422b3a059c5cd0025021e17f81f28107176c00940798b1e1252034d2870171009670b827b077e0092014cefd16950056098972f002a01a40b1807922a617e4837875d00521c741b18773213e5dc443d87351c2901e63b9893f1282251c43c8873111e1514165402986325cbc3da87730f7e48c4b078f2f127e1bb44248f96802b04c4014877300f248c442194230dd6005c0ba84af18ba3e740949651002901e638e80790e6a09a48cf40798f6a09a4a6640158f6a0acc00a945c80d31ed43b98087238a21ec43c891f110e020c3c940298bae1ed400e8177005217e4a96950a805305dc90e8e37298a0a640ff4023805207a461b401b826250fc15b86b28013008c659801b19d603845d9800900d20dd42cb972718da0c6403c844901661b0488f912f024a0342059c0e10b2e0dd43e4820700b607441f04069803633ac05b80091c3e004c00d8ceb004632cc4e08d310b7614ac59a40098166350c0118cb300d22cd4004801b032a33aa004c0091aa902ce00d8ceb016602deb938c6c81672ecc00d8ceb01660dd403c40b3804632cc18c801b19d603842868597292246f44344079866e041c128404594da0a5c38893c107b5008eaf3801b808a2cd4059801b063a044c9a7401b803602cc0228b3517660eec54e8cb3073245646cf888704a221e433380bb0152033c00780788037011459a802300260eec6aa86c10036350c30e94870eee13fc8e58c6d127e250443c88d528fa127c05b8cb307620e64bbd83191af60a1ca218900816f011459a80b30036350c0119525002657540b1948707760c74b6480ce81672ecc0118c1d01661b0407740b3983a011459a8bb3004602dc05981051c3e03beac095fe816f011459a80230026176c2bb8d3081670e7c2349504808b008c02286c11aaa390caff404583122ecc1dd8023008a03bc659831d290e2bec05b4037806e0082022cbb30046307423480451c66521c9f88c6d1c3e5602022c023002617741d080fe804702cc07d802300d22cd41d09475176634c4118804481ff54145d940fb80d20eec7f28d55166a0e841e08885215a472c6a1802320c244c471940b3877632cc72c80fb01fd01a65d9852b19d617ac05982ff020205dc99f831d00d20ac4199410199d632cc07d91ec80d3521c03440b38a5633ac6aa80b300364a9c6a1948707a601a465940b39aaa14ac60e8293016632ca042c0e1011e18f2011c22308d1006ea438c6d0036008c659401b803635541dd80b3183a040400985eb0a1a02142fc85cf02c6069a042d13f010a542a080cd55077602cc60e801b0bfa4a9ca85402398da006c6aa8101299a542c5d982f9254e307200dcd5507760e641cf8cb3183a0c7489a8d31290e31b403483330026578400d81632282008a089c173153a0a5c1d485c31e1104169f98e32820318a42fc86010d823a4c6a140ffa3da0bfc5d940fb910a42b425792e11a861ddc37f40ef81de1de4aff40ef80260df459a85dd04e24fc469884fb02ca03bc2fc95d281df0df40098b350bba09c467593f11a6203bc0ce859303ae192a077c1651766177426c83990232521c636877906325a5c2dd887710f621e43038873110e079419f8257077d02160eb893f10f2021205dcceb02c65a5caff40b79b3e0942059cceb073e18a45d982f92aca163444388851a8642b405b8719078623c40598b34816f1d0c71987c10a0a17e49a486c0810b521c13b8c6c80fb02a4070808f14124bacb2280b680e340f481c85b71e81014e5658aba8033014c03e801917ba0e6c89c8c748033006477e8cd480332dcc029801918ea27a41cd8bdd0bee01f49c4894d19a608f411b80710bf21be4a65407187362f74038893f00fa44fcac88c30803302ec03e97e119a6088ca658ded00620de4720801880a7)))) (q (q (ReplayFast.packedGroup 6 0x1160028b7c808300145ae403d800a2c8a016c00515bd00ae0028b96804b001458d4023a9ea004a00dc3230ec500560fd85f109da58a4ae7808f02523abc3eb400580363bf43c78025000a18a402287ca800b006c0028c430056008c00a80411aa600443f2948718c9009686780048037006c01294870056008c00a80411622306a00dc023290e1db400a943d124e223c48d90ad0056010401280050e3255bc6588c6b073644fc31580690bf233a4705801a804b521c01580050046511c33080252c6241f43d5849f0bee00b47be82ab0702433c8e98013123a23544ac83d9035a058c9858edd00050096a438005007a016c015802320fa1eac24f8661002a0aac1c091d30026247449388d5111e009401785f92c5202e201eca5b000900ae00280b90056511c83e803d0be258c405b823b034a106c22e9155011a26fa01ec0b900561e3c0029447219e106c22e915501fa1f2a015c005005600f4295830c807b00f4022c52b000900f602080230f1e5da48e9892310aa1bec01594870172115c002837d0312005400e850b063a0ba47de8333045a20ac142803d262a291c7f682ed059a084c146870f10b604a43f6835f228e3a3201ed141007a3a32015c297000a062401180150f1e5da437d942323a6248c42a802b06de58bc0258047063a4d3c022809b2101012e1168297053e0bbc18382c104fe0a1403783c9143e3fc2015d487056a0012014c26d00250016a4380b900520014015404581b2025a015c0291dfa008c3b6801500563214022804b021e2f92025c0291dfa008c0158c850172012c57f8a7923a61c6448e92872ed6015a025c0152aca222448f804f23a5011601580291dfa008c00a82fb05fe2f92015c02920fa08b401186610eda02e422b80150dba490c491891b10aa23f4437802b008a093c14080e900960bc411580132bee4cd4303821d0c122012025c0291dfa00ac05c907d00460054022824f0dba490c493888f045a248c42a828100da246c43790ad157e012c2d4977f2e6a0cec0eb80ae809700549218927111e246c85680232efe482c0434045805600540148efd2ade0bfc5db402b802a490c493888f0dba00a483e822d1dfa02e48fa96791c1e00ac0228bb724763624a6c4045aade0052015c0152486249c44780232ade383c0298bb70ed62f02014c015204e008c0208c6b03d200a492a8d52805301040118c6b03d22704314804100462ccc3c78d2f2e7a00a400980230f1e5da43ee402381060104a43802b0f1e4a1c045802303324ccc48e88d5008a125c97840458262127c2578013142a16e2011c0830082521c0458d3b010a017c00a8045253201f4020802b250e185cb148a25004616cc025943c80fb011494c808b001e189c06a80a0808b521c042800f0cce519c02f80150e3a1ca403e84af032237347dd916d008a17e412a861501b603cc13c9206808b01f40418041290e00ac2578dcd2232107402f85ef008a174203ec72901060104a43802b010a4a1c007866728ce029405a962900f902d62f7866728ce1f2484d864f03ea297a052c72901164e7c050c1cf01060104a43802b010a4a1c007866728ce4954847807c811702140418041290e00ac943800f0cce519c02f8787089215a439480a11afe17bc2c78289011601f40ff864b0796423a050c08500be1e1c0418041290e00ac22485690e3a4a1c00a80a1014a15ec1829230814b01045068bfc8143021402f878701060104a43802b0892125c2b44085ab2a0c7403280830082521c015928700be291c0428c41014217dc18b8332814301040f481a3189e315c0bd857114a2004a042c78f290e020c020802b00ca0c74174800f0cce519c02f801501b60edc9cc80850e3a023c0f48a0d1785023e2368fa90465021633392992c46164453289f680cb199ca3380c501aa0a64577405fa90e199c94d805f2e021ca414b8b1d148d017e00a86ed23a6246c856876d01060104a43802b00be11243c380350cce1efc85a871d1dd2098202fc06524aa020c020948700564a1c3c781992666246c856915301060104a43802b00ca495494d805f1429019603294870106010494d802b0f1e003c943803500fa433c3e58035001e4a6c0ff93ae80fb004c020802b03d2008c2d98c2915ba313c329822509b217e46328c57089204ea032d29b01060104a43802b00bf199c0c88ac3011e1962022d49d0ca100d63339467018a03541488aee805b4a1c0164015806a3bf400a40298af64ccc49288ef123a235445e90a4802b00d401480150c52011402f80130526257402791d3123642b405a405f806a00542fe805f00ca15fc00b9287236a48ec5ca4065a47e005202fd339002901160228035002a18a402791d300ca005c943841b0e32198402f9119002501962778014809f372c20d80a4808b00542f0876d006a011472994630d9e19844d98016808b00d41d180bb017100d600a8041008a4ccc48e88bd11aa00d455b804f002613bc1708ad4809f010401a8ab7005200543148292806b01040229333123a00d401480150eca5ec45a480b9250e2e4c99c8223002500d60229333008a0104493888f006a2de402087711b49011600a80410afe15ec56a4035923642b402089af005200548098223008a2fc4009402980d20054020802900ca26bc55b8b6917261db42bd8795123a) (q (ReplayFast.packedGroup 6 0x21c0888075022203a438c80870f621ecca4380692966456438e80e7110e4bc414388d5093e04ecbb893a302f200bc02740558e2e3bf400240398c0a00c2019d48700661dd41028112806701ac98b80a926ee0a5ca1180850fb6015401983a9065600e49a7880f15f60454086811b02c60bb4388870f093e12e425b87570f7644b43e5808f029e191c32280b50ac6346a047c009011e055432585f90b7a236c9c0408f93d602d2042c297148901ae98b961920f6476a032c769283d00be01780ff01d2044c18e926d00d61da4032871901f6021c330880900660c0c353806880d700bc08997d30056367c02b406581d203fc0898009125a245c85687e300ca1c7c3a092950d9e5da4520804080cb002407f89170fc64eaa017c31d005e197c486926d2bc621d49ba402f81f65f4c719831d0f0e199c486876301c600bc143912d06ea002407f80e900ca43540434065801203fc10a90c2805f0c74bf89759072d008601785bd02ca009200dc01120ee01ba00ad595290e003c18e833304765634a1185f714ca41e44df81fb002a027c3318841035a024c380400fab2a2994b18801b000a00841cf8045104a044c0329423001e07fc047401d8e3e044a00dc005003658c4010871b0ece15dc00e806b0bb60114114822f0dca044c333808080d758c405480e9000a006c010871b0ece00742ed90d48047176c932402180365654011802100d6433c323808502260194047c31d0152521c1998a472b9e3602042c0a92b2a011c6cf808680d7008401185a9063a008c05490cf0c8e565418680e90be2021419984ed0662164c0aa8875082a01aa010c0a9008e5654043802100eb367c08940218152008c0428065001e07fc010864b063a3e6496a40218152011c011808500ca003c0ff808f000a1b9407d8667063a565418680e927e6578c486808d00ea192c23685f902a2008203ac00506661c0ca7280752029023e18e80230be202a4042833309da045caf18874803b00ac054808d05f6023c08987750e3e0074b1881011be6015a047c02b2846008c2f8963100ae0c74199808f03f62a6427689b4811f02a40468719000f0c74a438333012e08b40034023ab2a299200ec003003617f4054808d0e3e43bc4a187e302d200aa00dc0fd01ca006c04880bf0192032c066801d011e58c44c5401b81ca1eec00d802301b61d841c9839705ca37a206dc0e5002619140d64023825e04e4047401b81ca008c00d8139011e051c2738ffe80470a641cb83950ebe5eba00dc0e5035a039400d808f0392494a00dc11901ca03dc16280db0186049c4b5832b00725864952802301ea1c2c00d9084824f21b49ba40db81b60a840e396ff002504660f6899881ef03dc09a8146821f049c094898a811f03f4072814880bb565418e83310f961eec01d80a900ba023c0878119008a17f4a85836b008101763e587bb007602a4936831d26ee0a5c02e934f01ce00141d497f1045a08f4bac87170dca426408a8113131e2bea054c5f70152170cb5c816d1cbd05e638c808280371e2c00d407388ae01ca067c457019d05de22b8436802f119400b417588de005a0b9c479002d05c6238801682df11dc00b41678866005a0acc5b10c45054e2d88182829b16c485940138b9e004a0a4c5d10025051e2e98012828b1754009413b895e004a09cc4b1002504d62598012825f184c009412d8b92004a094c6190025049e30d8012824b1844009411b82fa004a07ec177002503de289801281eb145400940e58bd6004a071c50d0025018e2b68062804f15b401340b58886046a035cdeb002d019e845846280c71ebc0c740278bbe2792010d4670831007e0ca80128013007c9439487004e003c94d80630012167c5f7947500d6019c6db8703002600842268c230bba0494050406b8b3e238a031d7d3003d009e00f9287002e044c0138db3028e001200fc0e50012007c0028027236a005c37781270f621ed492a806b0bc6018c02f406b8f621ed405a806385fe1a2200fc0fd0012175c76884af00c6088c54f801f014e373200fc06b095e00e4071801f0b9a00d42fc8ded0225018e33886e501fa12bc00485d70f6207540ca80e9061a018c88c8dcd096a10743ef80c501ea4a748a080f71bc21bec64092990c961c742fc87c281ef5074b9f8e730442199c3c48f6880c719c400480fd0dca175c381801703aa12bc99791191b9a12d4094834b1c5a3a0c07b806307ea21041758de0825311341619108824f376c07e40e5815e178c015402781ca2fbc07e8701004d03965f780fd08364462004c0e502624a1c0708e58800b001400440e7800a039a03fc00500fd04960028282823f0014b434119800a0a7204ac005012902660028098822700141284111800a389a087c005198d041e0029018820b00141934101800a3d7207fc0051d5503f60028eca81f7001423440f3800a117a077c00505a903a6002901e81cb0014a9040cf800a160a05dc00518b502e60028ca0816f001463f40b5800a333a057c005157102960028b3081430014566409b800a30ea04bc00518a5023e0028bae811b0014600408b800a3062043c00517cd021600289da810700145eb407d800a30aa037c005193101b60028a1880d300145e3405f800a2c0202dc00515e1014e0028b6c809f0014605404b800a2e82023c0051699) (ReplayFast.packedGroup 6 0x1200cc1570009005690f902a801f18142fe8b9a801300240028e83001e04cc527924103be06aa007c0d3000a3a0c05f80c5018603e403d800f0b3236d43dc8d990036005400285991d161e0ca43859b0662527c2af89530896006200dc0050186366474580c7017e056419880f712a50066a4380e100160ec4738974300010056a4380e100160ec47bf400f81f2003c03d80c3017e521c0ad8bf70281003e00280f901ba030c062800f0f3616ac5028015066200142d594870296042474180e100160ec43b090d9293e39c400c90312056135c00d8ab1155e2ad429b91cc8037000479f8f6f1e0a092c3e94019a90e038400583b115ae51bc56d40159d06031c8799301097d003e0028e83290e0384005939d130200543ad87a70f720cd40589241018a030c0638a0521b241cc002875b0f4e1ee43b08dd32302003a00ad1370009003e1d88013025600e4818400ba2720012004c3790009001e0b59742800b001c5f78007000a17cc0059200800b003c004800b000e4a1c2f997d3000a5f2c83980a71e05003e00580090066003a002c005103a1c0c8324009800e38a494380092fa6075440e844d000a002c0748703026d00260048577000d003ea4383b08013002c5324005800a0024007800b000e005407994870aee01a400397d30016021c00f80e929990016004800f000a002c00397d30042044c00d8019017215740254021800e002414f8e35288210b401094871b5e0ccc41580230e06308a011c29f000e4cf477b85011b0226d425b871280434a1c003401b800e4a1c0b340098012002c00a80ff004203ec00287670016001cbe9801b27da0062010c0fb000a1d9c00397d3009e006e3bb9385005246ca00ac015000e4a1c40e4015802a001c9438702802b10b400a81130016001c2f994870f7600dc40096eb0f9500560058033000e4a1cbe9868f02ce521c04c81ef076258ec05d400b9382001e003972700360df4005802301de005402a8025000a080c147890710ce00840348041012a23e471886e5089e1c741438c8e8043006c1be800b004603bc00a80251c660084089805501210096010811304e6001a010c71f0041008e003800b225e07e4a1187148043006c00a800b0eea008436d88a700d2025c1cd87691b41008600d801500160154023802b0736019200fc01f0115007606a913c8037006c00e401f8c02013a00ec00724aa00743b4801501c2002c02a8053010601b400882fb003e001441281130cce08bc04080ef00a6002c041801d000e495400882fb0a56007e00380e100aa46d41ae806b0226127c83b95a727550076037801bab2a001a00ac059000d002e0058efd1c65002e00380e10016127ca1189e10036005415f83a91609005600380e10016127c4f09423002a12fa00dd36f000d00562078b048017006c0108007002a007c01d800b0012508c77e813b000a5c9c03f801d0022014c011811f06ea064c31e90492e9603da011c07500f237b401a8112803b01541ce801c8043001c00a801f001600241dd8055004a02bc02d80a502765c9c01688a7003a044c01a92f100f21c741a7803d09f23c6430080272c26294c279804d1d4d0056005800701c2006c00a8617004a001c05285fd20ee236c4a2913f2e4e00b200dc00724aa017200ac00b000e49540048055002a000c03785fd073a43340104015800e015400a839d0022018c05c837501c2508c055401580aa24b401188d302ca006a005c3e3000f00540048055005e015c01582ff000e01bc03b80df23da1c743a38e33110e065cb834007805e015c01582ff002a00941d0800900660234005800702260c0c1b58096800f00bc02b802b0066023402a8667000d00be00a800900aa1da4017805f015e037c02d803327da0282017c0150012015403e802f020a1da405b9487003a026a017c0450ed20024019802f010e03fc07480191b26044c33387690eee507c38e9375045a0d8c861407d8ed20054004805500fa00cc723876927da011a03ec3a10ed20054004805504621edc4388887127e2204a43915927da014c0208ec90ef20b2a03bc057002a00941d0800900aa01bc01582ff02be037a036c053020e1b6c8da8112802b521c00a401d8ef2024400e941e802b062402a8085011e0054037807d0ed2014c17f806d01e6020c86a94b300ee176c38e800502764d2a036c055010a023c00a807d00a6229c08982ff00da028c090871d013d023e0428015016d02160428057013601143b4808f0125028e36786e51eae001204fc5f725e25e4cb9f907901460afc199894f0eb602b2049c8a702260df402a80911e0203ca048c779125a507c8dc813e811f011404d88a702260c643bc80570f6a176c09d866725e21c4c38e828717d1021602a8085012e01043b480df0bb601fa042c37d07620154042808f01d20c341ee408f8732015414f8efd000a38cc3bc8203051e24ec438888711020b2a042c131188603a41cc94b32ee20a1c073407980f2049401d813b00f21304087402f806600ba035c13b06b9015638b80051dfa015438b80050e32023403580e1236a0d74089849f220604ea03ac5f90bfa01e2035c0550c52299403540558e3201d402a808b0e3258c404385f7002a020c3d980e9077e221c43c948700d207ec13b407580aa01d438c9255011501d602a806b8e32))) (q (q (ReplayFast.packedGroup 5 0x99c00082d92e76539c00c8f8d076e115493781b5039a071c1fd814500e2003c826905320923dd424484d5001a1542007c00f033d007678690550a624142005c00529ce000c347826700020064ab487fd0372002a009c0050d1e004c2d6800500060064a73872b004e3e34273802880270014001868f0032004c00d94e7003a1ff401480268027001400985ad003b0014001868f04ce000400c94e70372009cab484e32c92200a009c68f0032004c00d8027003a18d431c904c803b0014a738003003e40d400e8f78803f0014a7380030d1e099c0008693003e12242678023005340c4318902e80470014a7380032c320edc18981b5038e424477382171ba9007e00190331eee00760e383b6803716b40024013800a000c347826700020064a6980272ad216b4002800129ce05fc31983b7038e3dc434c8f788007001400180071e46007a005c00102fe534c2988de2800f038400583b08007001406c80030012384c011902f0b3205d400b9029260240aa001c005003600640098a331ede16b4720902f000e000c0b04007800e035400c801d206218cc01385310a5e3c1481593b92e9a5cec0a24027806231544538b9a800700142d6902f021200644c0848f100640a4001851b1d8d004e0028007018a032c00c8335226e03943b0875b0ebe0c840099031003a26042cc902f0046009c8cd848f22460344200814311ce06b2013c005003200742cc902f004614b476383350196384c0ae803f0ab240ac00284cb01d60144039896f0fd20f9444d8176804700240b78e128027001489b875f0eb61d8400380e5066a17e40598013043e40a40118e41004b00240ba8e1280473b1c02685f90312008c9dc973b1e0a040c08e9175205620640ec4023800a44dc3ad87611d8e06242968599205e157c28d81232722089c0674007800a036406a80c5019600640ac8023002a0084818912d004a003c3c189811b6a16643dc902f000e0cd489b859b0ebe0c842af814d1272009a003c02501aa008489680d90032056481880150036008c51981531ede001c79f4025802a0122003c0050032003c2cc902f0c66001a00ac00500360424720800b00120cd41d88e1302ea05cc00b9029002a40ca007c00f049e00e2011c005004644a43c197d301aa036400c8159018a032c4c08db50b321ee400f9031205e009489c8335226e166c3af83210abe053490f8027a33621b48148e13135611040b84025800a16648178d7700325f4c0989129018a032c5198f6f0c66071461a93ed05fe367c5e08ffb18ce070c31e923905ba3764af1402381aa036400c8159033e40c4010c01b003f44b41d8401b85ae) (ReplayFast.packedGroup 4 0x3c0049028801f001c01240098012384c070816f02e6005c8179033205604f49808ed323a9003600280070012384c0b781b68017002c00380030d1e099c000800d206a55a4349939120664d2c37e400d8d1e0034272872a801b002470980172055002e00280030d1e099c0008019001614b4894945b2b8e1ee4006913b001e4e5481a956905b2111424492bd0ab205644c58e1320523c1406e979b099e38f43f48f3f112204b453e902c801f1a3c06b81b5039e074c0e492090e563cfc7828f6f1ff640d408580ed05a2133c100400d800a002c89492c1000a1a3c005800d0b2a571ca2d91290006099c0009035205e55a4818844509124af426d8e132052010c31882a91f4a02748f18704801b00142ca91290f0614b4001826700020184b9c872b01ae3e3422284e1205e40b48188ffb23c2157c31880f105a20a24071912d211a053479f400b800a1a3c00180130036539c005872b1f1a139c2728a928017001400d94e70026000c347826700020064005973b001e06e427186252c9240d4817902d24de06d47b782d90d261354814800d20661224709400f800a1a3c009801b00165ceca738003001e4ee43fe8f3f205a40c42db814502921d647a5400f8026006c00580030d1e099c000801d0d26003c8178f050a6240c2007c0050006)) (q (ReplayFast.packedGroup 3 0x4242d6902f001a15b47fd82ff00ad00460028f23000d000600280150016003c004800304ce000403080070032319c124824b1e46006467282ff1ff65ce49048ed30626083c18682bb206a189406e8f6f053e3fbc26788592061003e00280090006005413380011aee001c00580192fa644a405e8131001e022467287170182037c60b93170021003e00285952b8e44a4006809d0912200c0a180d1226d003610788028013001400a8d77000e002c00c8b5b175a0024be99129017a571c2ca813116f62ec481793ed0e2e09ac033931707322daa004c005003200540058bad000e00c408485ad27522e52003c00d000e) (ReplayFast.packedGroup 0 0x28379290e008419a8005002a002c00780310012001c00180010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41595 : (runProg 6 (evenMask 217) (s41595,get4 s41595 0) p41595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h40 h56 h63 h64 h74 h76 h84 h90 h94 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u104 := (R u40 Z2030 40)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R Z7694 u28 28),(R u1 Z4 1)⟩,⟨Z800,Z4374,Z800,Z800⟩,⟨Z1706,Z5275,Z1706,Z1706⟩,⟨(R u63 Z2407 63),Z6822,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z194,Z3596,Z7829,Z194⟩,⟨(R Z994 u28 28),Z4627,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1847,Z5522,Z1847,Z1847⟩,⟨Z2590,(R Z6973 u31 31),Z2590,Z2590⟩⟩,⟨⟨Z387,Z3789,Z387,Z387⟩,⟨(R u56 Z1201 56),Z4989,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u57 Z2097 57),Z5675,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7246,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z647,Z4114,Z647,Z647⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5129 u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2264 u12 12),Z6715,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3046 121),(R Z7459 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3430,Z7728,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4431,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,Z5418,Z1754,Z1754⟩,⟨(R Z2450 u127 127),(R Z6848 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3647,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1077,Z4703,Z1077,Z1077⟩,⟨(R (R Z1894 u38 38) u53 53),Z5557,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2638,(R Z7007 u31 31),Z2638,Z2638⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z3861,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5024,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2164,Z5761,Z2164,Z2164⟩,⟨(R u56 Z2832 56),Z7289,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z677,(R Z4154 u84 84),Z677,Z677⟩,⟨(R u62 Z1516 62),(R Z5163 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2282,(R (R Z6738 u28 28) u74 74),Z2282,Z2282⟩,⟨Z3115,Z7515,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z7750 u28 28),(R u1 Z38 1)⟩,⟨Z909,Z4474,Z909,Z909⟩,⟨Z1793,Z5446,Z1793,Z1793⟩,⟨Z2486,(R Z6885 u74 74),Z2486,Z2486⟩⟩,⟨⟨(R u71 Z319 71),Z3713,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,Z4925,Z1114,Z1114⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5593,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2659,(R (R Z7118 u28 28) u74 74),Z2659,Z2659⟩⟩,⟨⟨Z545,Z3883,Z545,Z545⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5063 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2216,Z5802,Z2216,Z2216⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7354 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4214,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5215,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2321 u61 61),Z6760,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7588 u28 28) u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3528,(R Z7778 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),Z4570,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1823 40),Z5483,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6908 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3753,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z4966,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5630,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2677 56),(R Z7179 u31 31),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z4062,(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1389,(R Z5103 u84 84),Z1389,Z1389⟩,⟨Z2237,Z6013,Z2237,Z2237⟩,⟨(R u121 Z2963 121),Z7428,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4321,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1655 u94 94),Z5240,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2364 62),Z6793,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,Z7627,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R Z7698 u31 31),(R u1 Z9 1)⟩,⟨Z804,Z4386,Z804,Z804⟩,⟨(R Z1734 u38 38),Z5280,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u63 Z2417 63),Z6832,(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3616,Z7842,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z4644,Z1044,Z1044⟩,⟨Z1854,Z5526,Z1854,Z1854⟩,⟨(R Z2610 u122 122),(R Z6983 u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u1 Z396 1),Z3828,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,Z4995,Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z5682,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2761 117),(R Z7254 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z652,(R Z4124 u84 84),Z652,Z652⟩,⟨Z1484,(R Z5133 u84 84),Z1484,Z1484⟩,⟨Z2270,Z6720,Z2270,Z2270⟩,⟨(R u121 Z3059 121),Z7465,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R (R Z7733 u28 28) u31 31),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4436,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5425,Z1758,Z1758⟩,⟨Z2454,Z6856,Z2454,Z2454⟩⟩,⟨⟨(R u102 Z293 102),Z3661,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1083,(R Z4907 u84 84),Z1083,Z1083⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5564,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2644,Z7033,Z2644,Z2644⟩⟩,⟨⟨Z509,Z3866,Z509,Z509⟩,⟨(R u121 Z1279 121),Z5031,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5768,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u117 Z2864 117),Z7300,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z693,(R Z4163 u84 84),Z693,Z693⟩,⟨Z1582,(R Z5170 u84 84),Z1582,Z1582⟩,⟨(R u76 Z2286 76),(R Z6742 u74 74),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3120 u122 122),(R Z7528 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7756 u28 28),(R u1 Z42 1)⟩,⟨Z919,Z4485,Z919,Z919⟩,⟨Z1799,Z5452,Z1799,Z1799⟩,⟨(R Z2501 u104 104),(R Z6889 u74 74),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u71 Z324 71),Z3725,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4931,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5610,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2663,(R (R Z7130 u28 28) u74 74),Z2663,Z2663⟩⟩,⟨⟨(R u76 Z580 76),Z3899,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,(R Z5067 u84 84),Z1373,Z1373⟩,⟨Z2221,Z5818,Z2221,Z2221⟩,⟨(R u57 Z2939 57),(R Z7361 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4223,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,Z5222,Z1637,Z1637⟩,⟨Z2336,(R Z6769 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3306 126),(R Z7593 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R Z7791 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z4590,Z969,Z969⟩,⟨Z1828,Z5492,Z1828,Z1828⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3758,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z4971,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u40 Z2035 40),Z5638,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2682,(R Z7193 u31 31),Z2682,Z2682⟩⟩,⟨⟨Z620,Z4074,Z620,Z620⟩,⟨(R u90 Z1421 90),(R Z5109 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2241,Z6357,Z2241,Z2241⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7441,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z784 u12 12),Z4334,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1666 1),Z5248,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6804,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3351,Z7631,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,Z7705,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4399,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1741,Z5287,Z1741,Z1741⟩,⟨Z2428,Z6837,Z2428,Z2428⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3620,Z7852,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),Z4655,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1864,Z5543,Z1864,Z1864⟩,⟨Z2619,(R (R Z6992 u28 28) u31 31),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z428 65),Z3833,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),Z5012,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2125 121),Z5691,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7263 u31 31),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z656,(R Z4135 u84 84),Z656,Z656⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5150 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2274,Z6728,Z2274,Z2274⟩,⟨(R Z3092 u64 64),Z7488,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R (R Z7738 u28 28) u31 31),(R u65 Z30 65)⟩,⟨(R Z885 u26 26),Z4443,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1770,Z5434,Z1770,Z1770⟩,⟨(R u40 Z2459 40),Z6865,(R u40 Z2459 40),(R u40 Z2459 40)⟩⟩,⟨⟨(R u7 Z306 7),Z3689,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1098,(R Z4912 u84 84),Z1098,Z1098⟩,⟨(R u117 Z1911 117),Z5572,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2648,(R (R Z7059 u31 31) u74 74),Z2648,Z2648⟩⟩,⟨⟨(R Z517 u12 12),Z3875,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5040,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2196,Z5777,Z2196,Z2196⟩,⟨(R u56 Z2882 56),Z7332,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4170 u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1601 u127 127),(R Z5178 u84 84),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2295,(R Z6747 u74 74),Z2295,Z2295⟩,⟨(R u62 Z3191 62),Z7571,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3509,(R Z7765 u28 28),(R u65 Z64 65)⟩,⟨Z928,Z4494,Z928,Z928⟩,⟨Z1815,Z5468,Z1815,Z1815⟩,⟨(R Z2505 u104 104),(R Z6893 u74 74),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u71 Z328 71),Z3732,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z4953,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5617,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2667 56),(R (R Z7138 u31 31) u74 74),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u76 Z590 76),Z3939,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1378,(R Z5090 u84 84),Z1378,Z1378⟩,⟨Z2226,Z5830,Z2226,Z2226⟩,⟨(R u57 Z2946 57),Z7377,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4232,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,Z5227,Z1641,Z1641⟩,⟨(R Z2345 u125 125),Z6780,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3319,(R Z7598 u31 31),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3574,(R Z7796 u31 31),(R Z162 u12 12)⟩,⟨Z976,Z4598,Z976,Z976⟩,⟨Z1833,Z5509,Z1833,Z1833⟩,⟨Z2560,(R Z6937 u31 31),Z2560,Z2560⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3763,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1183,Z4977,Z1183,Z1183⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5664,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z2694,(R Z7217 u28 28),Z2694,Z2694⟩⟩,⟨⟨Z629,Z4091,Z629,Z629⟩,⟨Z1427,(R Z5117 u84 84),Z1427,Z1427⟩,⟨Z2245,(R Z6497 u31 31),Z2245,Z2245⟩,⟨(R u57 Z3021 57),(R Z7446 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z790 76),Z4345,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),Z5252,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2390 126),(R Z6809 u31 31),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,(R Z7650 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z7715,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4416,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1749 102),Z5296,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2438,(R Z6842 u28 28),Z2438,Z2438⟩⟩,⟨⟨(R Z270 u38 38),Z3641,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u117 Z1064 117),Z4686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1868,Z5549,Z1868,Z1868⟩,⟨Z2632,(R Z7002 u31 31),Z2632,Z2632⟩⟩,⟨⟨Z447,Z3854,Z447,Z447⟩,⟨(R u57 Z1248 57),Z5016,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,Z5754,Z2138,Z2138⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7274,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z664,(R Z4142 u84 84),Z664,Z664⟩,⟨(R u62 Z1504 62),(R Z5157 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2278 76),(R Z6733 u74 74),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3103,Z7499,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,(R Z7742 u28 28),(R u65 Z34 65)⟩,⟨Z897,Z4450,Z897,Z897⟩,⟨Z1788,Z5438,Z1788,Z1788⟩,⟨(R u40 Z2472 40),Z6878,(R u40 Z2472 40),(R u40 Z2472 40)⟩⟩,⟨⟨(R u7 Z315 7),Z3696,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1102,(R Z4919 u84 84),Z1102,Z1102⟩,⟨(R u102 Z1959 102),Z5589,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2655,(R Z7088 u74 74),Z2655,Z2655⟩⟩,⟨⟨(R u76 Z523 76),Z3879,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1355,(R Z5058 u84 84),Z1355,Z1355⟩,⟨Z2208,Z5794,Z2208,Z2208⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z7343 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩⟩,⟨⟨(R u7 Z710 7),Z4195,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z5210,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2316 u61 61),Z6753,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3202 126),Z7584,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R Z7769 u31 31),(R u65 Z71 65)⟩,⟨Z940,Z4508,Z940,Z940⟩,⟨(R u40 Z1819 40),Z5476,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2515 57),(R Z6898 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3738,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z4958,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5623,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2672 56),(R Z7152 u74 74),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z4050 u84 84),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨Z1385,(R Z5096 u84 84),Z1385,Z1385⟩,⟨Z2233,Z5855,Z2233,Z2233⟩,⟨(R u121 Z2956 121),(R Z7413 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z761,Z4247,Z761,Z761⟩,⟨Z1651,Z5235,Z1651,Z1651⟩,⟨(R u62 Z2351 62),Z6786,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3324,Z7612,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3591,Z7812,(R Z166 u12 12)⟩,⟨Z983,Z4614,Z983,Z983⟩,⟨(R u40 Z1837 40),Z5514,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2582,Z6957,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z365 71),Z3780,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1193,Z4983,Z1193,Z1193⟩,⟨(R u57 Z2086 57),Z5670,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2713 u120 120),(R Z7239 u31 31),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z638,Z4096,Z638,Z638⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5121 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2253,(R Z6557 u28 28),Z2253,Z2253⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7452 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u76 Z796 76),Z4362,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1698 65),Z5269,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,⟨Z3375,Z7676,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R Z7695 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),Z4375,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1712,Z5277,Z1712,Z1712⟩,⟨Z2408,(R Z6829 u28 28),Z2408,Z2408⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3613,Z7830,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z995 u28 28),Z4631,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1848,Z5523,Z1848,Z1848⟩,⟨Z2602,Z6975,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z389 1),Z3823,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1202 56),Z4992,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2099 57),Z5678,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7247,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z649,Z4115,Z649,Z649⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5130 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R Z2266 u12 12),Z6716,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z3047 121),(R Z7460 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3441,Z7729,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4432,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1755 102),Z5419,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2451 u127 127),(R Z6849 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z290,Z3649,Z290,Z290⟩,⟨Z1078,Z4704,Z1078,Z1078⟩,⟨(R (R Z1895 u38 38) u53 53),Z5559,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z2640,Z7016,Z2640,Z2640⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z3862,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 Z1274 121),Z5027,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u122 122),Z5762,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7292,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z680,(R Z4155 u84 84),Z680,Z680⟩,⟨(R u62 Z1520 62),(R Z5165 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2283 76),(R (R Z6739 u31 31) u74 74),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3117,Z7520,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7751 u28 28),(R u1 Z39 1)⟩,⟨(R u90 Z910 90),Z4477,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1794,Z5447,Z1794,Z1794⟩,⟨Z2487,(R Z6886 u74 74),Z2487,Z2487⟩⟩,⟨⟨(R u71 Z320 71),Z3716,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z4928,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5596,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2660,(R (R Z7119 u31 31) u74 74),Z2660,Z2660⟩⟩,⟨⟨(R u76 Z577 76),Z3884,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1367 u31 31),(R Z5064 u84 84),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2217,Z5805,Z2217,Z2217⟩,⟨(R u57 Z2933 57),(R Z7355 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4215,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5216,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2330,Z6762,Z2330,Z2330⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7589 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3531,(R Z7779 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),Z4571,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1824 40),Z5486,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2541 121),Z6910,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3754,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z4967,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5632,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u56 Z2678 56),Z7181,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z599,Z4063,Z599,Z599⟩,⟨Z1390,(R Z5105 u84 84),Z1390,Z1390⟩,⟨Z2238,(R Z6029 u74 74),Z2238,Z2238⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7434 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z780 u12 12),Z4322,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1658 u94 94),Z5241,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2367 62),Z6795,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3335,Z7628,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R Z7699 u31 31),(R u1 Z11 1)⟩,⟨Z808,Z4391,Z808,Z808⟩,⟨(R Z1735 u38 38),Z5283,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2418 63),Z6833,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3617,Z7849,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),Z4650,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1858,Z5527,Z1858,Z1858⟩,⟨(R (R Z2611 u118 118) u122 122),Z6985,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z3829,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z4996,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z5685,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2764 117),(R Z7255 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z653,(R Z4130 u84 84),Z653,Z653⟩,⟨Z1485,(R Z5136 u84 84),Z1485,Z1485⟩,⟨Z2271,(R Z6721 u28 28),Z2271,Z2271⟩,⟨(R u121 Z3060 121),Z7472,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3449,(R (R Z7734 u28 28) u31 31),(R u65 Z27 65)⟩,⟨Z859,Z4438,Z859,Z859⟩,⟨Z1762,Z5429,Z1762,Z1762⟩,⟨Z2455,Z6859,Z2455,Z2455⟩⟩,⟨⟨Z294,Z3663,Z294,Z294⟩,⟨Z1088,(R Z4908 u84 84),Z1088,Z1088⟩,⟨(R u102 Z1902 102),Z5566,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2645,Z7036,Z2645,Z2645⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨(R u121 Z1280 121),Z5034,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2188 u74 74) u122 122),Z5769,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7306,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4166 u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1590,(R Z5172 u84 84),Z1590,Z1590⟩,⟨(R u76 Z2287 76),(R Z6744 u74 74),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3121 u122 122),(R Z7529 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7757 u28 28),(R u1 Z43 1)⟩,⟨Z922,Z4486,Z922,Z922⟩,⟨Z1805,Z5465,Z1805,Z1805⟩,⟨(R Z2502 u104 104),(R Z6890 u74 74),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u71 Z325 71),Z3726,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4932,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5611,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2664,(R (R Z7134 u28 28) u74 74),Z2664,Z2664⟩⟩,⟨⟨(R u76 Z581 76),(R Z3903 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1374,(R Z5068 u84 84),Z1374,Z1374⟩,⟨Z2222,Z5821,Z2222,Z2222⟩,⟨(R u57 Z2940 57),(R Z7366 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4226,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,Z5223,Z1638,Z1638⟩,⟨Z2339,Z6771,Z2339,Z2339⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7594 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3547,(R Z7792 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z4591,Z971,Z971⟩,⟨(R u40 Z1829 40),Z5494,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3759,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1174 71),Z4972,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5641,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u56 Z2683 56),Z7195,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z621,Z4082,Z621,Z621⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5110 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2242,(R Z6409 u28 28),Z2242,Z2242⟩,⟨Z3018,Z7442,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z785 76),Z4338,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1669 1),Z5249,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2384 126),Z6806,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3352,Z7636,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,Z7708,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4403,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1743 102),Z5290,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2429,(R (R Z6839 u28 28) u31 31),Z2429,Z2429⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨Z1054,Z4666,Z1054,Z1054⟩,⟨(R Z1865 u104 104),Z5544,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2620,(R Z6994 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z430 65),Z3835,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5013,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7264 u31 31),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z657,(R Z4136 u84 84),Z657,Z657⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5151 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u76 Z2275 76),Z6729,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7490,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7739 u28 28) u31 31),(R u65 Z31 65)⟩,⟨Z887,Z4446,Z887,Z887⟩,⟨Z1773,Z5435,Z1773,Z1773⟩,⟨Z2461,Z6866,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z308 7),Z3690,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1099,(R Z4913 u84 84),Z1099,Z1099⟩,⟨(R u117 Z1914 117),Z5575,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2649,(R (R Z7072 u28 28) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R Z518 u12 12),Z3876,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5042,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z7334 u31 31),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4171 u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1602 u127 127),(R Z5181 u84 84),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2299,Z6749,Z2299,Z2299⟩,⟨(R u62 Z3192 62),(R Z7578 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,(R Z7766 u28 28),(R u65 Z65 65)⟩,⟨Z932,Z4495,Z932,Z932⟩,⟨Z1816,Z5471,Z1816,Z1816⟩,⟨(R Z2506 u104 104),(R Z6894 u74 74),(R Z2506 u104 104),(R Z2506 u104 104)⟩⟩,⟨⟨(R u71 Z329 71),Z3733,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z4954,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2668,(R (R Z7141 u31 31) u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z591 76),Z3947,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1379,(R Z5092 u84 84),Z1379,Z1379⟩,⟨Z2228,Z5838,Z2228,Z2228⟩,⟨(R u57 Z2947 57),Z7396,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4235,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,Z5228,Z1642,Z1642⟩,⟨(R Z2346 u125 125),Z6782,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3320,(R Z7603 u31 31),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3575,Z7799,(R Z163 u12 12)⟩,⟨Z977,Z4602,Z977,Z977⟩,⟨Z1834,Z5511,Z1834,Z1834⟩,⟨Z2566,Z6939,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z361 71),Z3775,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1187,Z4979,Z1187,Z1187⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5665,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z2695,Z7220,Z2695,Z2695⟩⟩,⟨⟨Z631,Z4092,Z631,Z631⟩,⟨(R u76 Z1430 76),(R Z5118 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2247,Z6521,Z2247,Z2247⟩,⟨(R u57 Z3022 57),(R Z7449 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z791 76),Z4347,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1692 65),Z5253,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6810,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3359,(R Z7654 u31 31),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,Z7716,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z4422,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1750 102),Z5298,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2440,(R Z6844 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u102 Z286 102),Z3642,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u117 Z1067 117),Z4687,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1869 u104 104),Z5551,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2634,(R Z7003 u31 31),Z2634,Z2634⟩⟩,⟨⟨Z458,Z3858,Z458,Z458⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5019,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2151,Z5755,Z2151,Z2151⟩,⟨(R u62 Z2790 62),Z7276,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z665,(R Z4144 u84 84),Z665,Z665⟩,⟨(R u62 Z1509 62),(R Z5158 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2279,(R Z6734 u74 74),Z2279,Z2279⟩,⟨Z3105,Z7510,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3471,(R Z7744 u28 28),Z35⟩,⟨(R u90 Z899 90),Z4451,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1790,Z5441,Z1790,Z1790⟩,⟨(R Z2477 u64 64),Z6879,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3707,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z4922,Z1103,Z1103⟩,⟨(R u102 Z1968 102),Z5590,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2656,(R Z7096 u74 74),Z2656,Z2656⟩⟩,⟨⟨(R u76 Z526 76),Z3880,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5059 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2209,Z5796,Z2209,Z2209⟩,⟨(R u56 Z2891 56),Z7346,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z714 7),Z4199,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5212,Z1606,Z1606⟩,⟨(R Z2318 u61 61),(R Z6754 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z7585,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3521,(R Z7772 u31 31),Z88⟩,⟨Z942,Z4554,Z942,Z942⟩,⟨Z1820,Z5479,Z1820,Z1820⟩,⟨(R u57 Z2521 57),(R Z6899 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3739,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z4959,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z5625,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 Z2673 56),(R Z7154 u74 74),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R Z4051 u84 84),(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1386,(R Z5097 u84 84),Z1386,Z1386⟩,⟨Z2234,Z5961,Z2234,Z2234⟩,⟨(R u121 Z2957 121),Z7416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z768,Z4248,Z768,Z768⟩,⟨Z1652,Z5237,Z1652,Z1652⟩,⟨(R u62 Z2354 62),Z6787,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,Z7614,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3593,Z7813,(R u76 Z178 76)⟩,⟨Z986,Z4615,Z986,Z986⟩,⟨Z1838,Z5515,Z1838,Z1838⟩,⟨Z2584,(R Z6961 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u71 Z366 71),Z3783,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1195 56),Z4984,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2089 57),Z5672,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7240,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z641,Z4099,Z641,Z641⟩,⟨(R u76 Z1439 76),(R Z5122 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2254,(R Z6589 u31 31),Z2254,Z2254⟩,⟨(R u57 Z3032 57),(R Z7454 u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z797 76),Z4363,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1700 65),Z5270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z6815,Z2402,Z2402⟩,⟨Z3376,(R (R Z7688 u28 28) u31 31),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R Z7696 u28 28),(R u1 Z6 1)⟩,⟨(R u76 Z802 76),Z4382,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1720,Z5278,Z1720,Z1720⟩,⟨(R u63 Z2413 63),(R Z6830 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3614,Z7831,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z996 u28 28),Z4642,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1852,Z5524,Z1852,Z1852⟩,⟨(R (R Z2607 u118 118) u122 122),Z6976,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z3826,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,Z4993,Z1203,Z1203⟩,⟨(R u121 Z2112 121),Z5680,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2757 117),(R (R Z7248 u28 28) u31 31),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z650,(R Z4122 u84 84),Z650,Z650⟩,⟨(R Z1472 u61 61),(R Z5131 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2268 u12 12),Z6717,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u121 Z3048 121),Z7461,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,Z7730,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z4434,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1756 102),Z5423,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2452 u127 127),(R Z6852 u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3651,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1079,(R Z4904 u84 84),Z1079,Z1079⟩,⟨(R Z1897 u53 53),Z5560,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2642,Z7026,Z2642,Z2642⟩⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,⟨(R u121 Z1276 121),Z5029,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u74 74) u122 122),Z5763,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7295,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z682,(R Z4159 u84 84),Z682,Z682⟩,⟨Z1580,(R Z5166 u84 84),Z1580,Z1580⟩,⟨(R u76 Z2284 76),(R Z6740 u74 74),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3118 u122 122),(R (R Z7522 u28 28) u31 31),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R Z7752 u28 28),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),Z4478,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1796,Z5448,Z1796,Z1796⟩,⟨Z2490,(R Z6887 u74 74),Z2490,Z2490⟩⟩,⟨⟨(R u71 Z321 71),Z3719,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4929,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5608,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2661,(R Z7121 u74 74),Z2661,Z2661⟩⟩,⟨⟨(R u76 Z578 76),Z3885,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1369,(R Z5065 u84 84),Z1369,Z1369⟩,⟨Z2219,Z5809,Z2219,Z2219⟩,⟨(R u57 Z2936 57),(R Z7359 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4218,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5217,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2332,Z6764,Z2332,Z2332⟩,⟨(R u126 Z3302 126),(R Z7590 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3533,(R Z7780 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z4582,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1825 40),Z5488,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3756,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1169 71),Z4969,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5633,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u56 Z2679 56),Z7191,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z609,Z4067,Z609,Z609⟩,⟨Z1391,(R Z5107 u84 84),Z1391,Z1391⟩,⟨Z2239,Z6073,Z2239,Z2239⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7437,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z781 u12 12),Z4323,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1659,Z5242,Z1659,Z1659⟩,⟨(R u126 Z2377 126),(R Z6796 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3339,Z7629,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7701 u31 31),(R u1 Z12 1)⟩,⟨Z811,Z4394,Z811,Z811⟩,⟨(R Z1738 u38 38),Z5285,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u63 Z2420 63),Z6835,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3618,Z7850,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),Z4651,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1859,Z5530,Z1859,Z1859⟩,⟨(R (R Z2612 u118 118) u122 122),Z6990,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3830,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4997,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2121 121),Z5687,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7256 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z654,(R Z4131 u84 84),Z654,Z654⟩,⟨Z1487,(R Z5148 u84 84),Z1487,Z1487⟩,⟨(R u76 Z2272 76),Z6723,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3069 u127 127),Z7484,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R (R Z7735 u28 28) u31 31),(R u65 Z28 65)⟩,⟨Z864,Z4439,Z864,Z864⟩,⟨Z1765,Z5431,Z1765,Z1765⟩,⟨(R u40 Z2456 40),Z6861,(R u40 Z2456 40),(R u40 Z2456 40)⟩⟩,⟨⟨(R u7 Z304 7),Z3665,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1090,(R Z4909 u84 84),Z1090,Z1090⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5567,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2646,(R Z7042 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R Z514 u12 12),Z3873,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 Z1316 90),Z5036,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨(R u56 Z2879 56),(R Z7322 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4167 u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1591,(R Z5173 u84 84),Z1591,Z1591⟩,⟨(R u76 Z2288 76),(R Z6745 u74 74),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3123 u122 122),Z7548,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R Z7763 u28 28),(R u1 Z44 1)⟩,⟨Z924,Z4487,Z924,Z924⟩,⟨Z1813,Z5466,Z1813,Z1813⟩,⟨Z2503,(R (R Z6891 u28 28) u74 74),Z2503,Z2503⟩⟩,⟨⟨(R u71 Z326 71),Z3727,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z4935,Z1129,Z1129⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5612,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2665,(R (R Z7135 u28 28) u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u76 Z582 76),Z3923,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1375,(R Z5071 u84 84),Z1375,Z1375⟩,⟨Z2223,Z5823,Z2223,Z2223⟩,⟨(R u57 Z2941 57),(R Z7368 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4227,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,Z5225,Z1639,Z1639⟩,⟨(R Z2342 u125 125),Z6772,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,(R Z7595 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3550,(R Z7793 u31 31),Z141⟩,⟨Z973,Z4594,Z973,Z973⟩,⟨(R u40 Z1830 40),Z5497,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6929,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3760,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z4973,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5645,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u56 Z2684 56),Z7208,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z625,Z4086,Z625,Z625⟩,⟨(R u90 Z1424 90),(R Z5113 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2243,Z6441,Z2243,Z2243⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7443,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z787,Z4342,Z787,Z787⟩,⟨(R u1 Z1672 1),Z5250,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z6807,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z7641,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,Z7710,(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4414,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1744 102),Z5292,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2431,(R Z6840 u28 28),Z2431,Z2431⟩⟩,⟨⟨Z268,Z3633,Z268,Z268⟩,⟨(R u117 Z1056 117),Z4667,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1866 u104 104),Z5545,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2623,(R Z6998 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z431 65),Z3837,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5014,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7265,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z658,(R Z4138 u84 84),Z658,Z658⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5152 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2276,(R Z6731 u74 74),Z2276,Z2276⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7491 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7740 u28 28) u31 31),(R u65 Z32 65)⟩,⟨(R Z888 u26 26),Z4447,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1779,Z5436,Z1779,Z1779⟩,⟨(R u40 Z2463 40),Z6867,(R u40 Z2463 40),(R u40 Z2463 40)⟩⟩,⟨⟨(R u7 Z309 7),Z3691,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1100,(R Z4914 u84 84),Z1100,Z1100⟩,⟨(R u102 Z1955 102),Z5579,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2651,(R (R Z7073 u31 31) u74 74),Z2651,Z2651⟩⟩,⟨⟨Z519,Z3877,Z519,Z519⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5045,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2204,Z5790,Z2204,Z2204⟩,⟨(R u56 Z2885 56),Z7340,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z705,(R Z4182 u84 84),Z705,Z705⟩,⟨(R Z1603 u127 127),(R Z5185 u84 84),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2308,Z6750,Z2308,Z2308⟩,⟨(R u62 Z3193 62),(R Z7579 u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,(R Z7767 u28 28),(R u65 Z67 65)⟩,⟨Z935,Z4496,Z935,Z935⟩,⟨Z1817,Z5474,Z1817,Z1817⟩,⟨Z2507,(R Z6895 u74 74),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z330 71),Z3735,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z4956,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5619,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2670,(R (R Z7143 u31 31) u74 74),Z2670,Z2670⟩⟩,⟨⟨(R u76 Z592 76),Z3955,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1381,(R Z5094 u84 84),Z1381,Z1381⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R (R u57 Z2948 57) u61 61),Z7404,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z751 71),Z4245,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5229,Z1649,Z1649⟩,⟨(R Z2347 u125 125),(R Z6783 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,(R Z7604 u31 31),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z164,Z3579,Z7800,Z164⟩,⟨Z980,Z4603,Z980,Z980⟩,⟨(R u40 Z1835 40),Z5512,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2576,Z6945,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z362 71),Z3776,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1189 56),Z4981,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z5666,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2700,Z7232,Z2700,Z2700⟩⟩,⟨⟨Z632,Z4094,Z632,Z632⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5119 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2248,Z6525,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7450 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z794,Z4348,Z794,Z794⟩,⟨(R u65 Z1694 65),Z5256,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z6811,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,Z7667,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7717,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4424,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1751 102),Z5301,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2448 u127 127),(R Z6845 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨Z287,Z3644,Z287,Z287⟩,⟨Z1070,Z4688,Z1070,Z1070⟩,⟨(R Z1870 u104 104),Z5552,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2635,(R Z7005 u31 31),Z2635,Z2635⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3859,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5021,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2157,Z5756,Z2157,Z2157⟩,⟨Z2825,Z7277,Z2825,Z2825⟩⟩,⟨⟨Z675,(R Z4150 u84 84),Z675,Z675⟩,⟨(R u62 Z1510 62),(R Z5159 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2280,(R Z6735 u74 74),Z2280,Z2280⟩,⟨Z3107,(R Z7512 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,(R Z7745 u28 28),(R u1 Z36 1)⟩,⟨(R u90 Z907 90),Z4462,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1791,Z5444,Z1791,Z1791⟩,⟨Z2481,Z6881,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z317 7),Z3708,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z4923,Z1105,Z1105⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5591,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2657,(R (R Z7097 u28 28) u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u76 Z529 76),Z3881,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5060 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2210,Z5797,Z2210,Z2210⟩,⟨(R u56 (R u40 Z2894 40) 56),Z7350,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u7 Z716 7),Z4203,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1620,Z5213,Z1620,Z1620⟩,⟨(R Z2319 u61 61),Z6756,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7586,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,(R Z7774 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4562,Z943,Z943⟩,⟨Z1821,Z5481,Z1821,Z1821⟩,⟨(R u57 Z2522 57),(R Z6900 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z334,Z3741,Z334,Z334⟩,⟨(R u71 Z1161 71),Z4960,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2675,(R Z7156 u74 74),Z2675,Z2675⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R Z4052 u84 84),(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1387,(R Z5100 u84 84),Z1387,Z1387⟩,⟨Z2235,Z6001,Z2235,Z2235⟩,⟨(R u121 Z2961 121),Z7422,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z774,Z4315,Z774,Z774⟩,⟨(R Z1653 u94 94),Z5238,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2358 62),Z6790,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,Z7615,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3594,Z7827,(R u76 Z185 76)⟩,⟨Z989,Z4622,Z989,Z989⟩,⟨Z1842,Z5516,Z1842,Z1842⟩,⟨Z2586,Z6964,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z368 71),Z3784,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),Z4985,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2091 57),Z5673,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7241,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z644,Z4102,Z644,Z644⟩,⟨Z1447,(R Z5125 u84 84),Z1447,Z1447⟩,⟨Z2256,(R Z6713 u74 74),Z2256,Z2256⟩,⟨(R u57 Z3033 57),(R Z7457 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z798,Z4364,Z798,Z798⟩,⟨(R u65 Z1701 65),Z5271,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2404 63),Z6816,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3378,(R Z7690 u28 28),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3386,(R Z7697 u31 31),(R u1 Z7 1)⟩,⟨(R u76 Z803 76),Z4383,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1726,Z5279,Z1726,Z1726⟩,⟨(R u63 Z2415 63),Z6831,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3615,Z7832,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z4643,Z1023,Z1023⟩,⟨Z1853,Z5525,Z1853,Z1853⟩,⟨(R (R Z2608 u118 118) u122 122),Z6980,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u1 Z395 1),Z3827,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1210,Z4994,Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z5681,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2758 117),(R Z7250 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z651,(R Z4123 u84 84),Z651,Z651⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5132 u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2269,Z6718,Z2269,Z2269⟩,⟨(R u121 Z3058 121),Z7464,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,Z7732,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4435,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1757 102),Z5424,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2453 u127 127),(R Z6854 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3658,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1082,(R Z4906 u84 84),Z1082,Z1082⟩,⟨(R u102 Z1899 102),Z5561,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2643,Z7032,Z2643,Z2643⟩⟩,⟨⟨Z506,Z3864,Z506,Z506⟩,⟨(R u121 Z1277 121),Z5030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5766,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u117 Z2863 117),(R Z7298 u31 31),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z687,(R Z4162 u84 84),Z687,Z687⟩,⟨Z1581,(R Z5167 u84 84),Z1581,Z1581⟩,⟨Z2285,(R Z6741 u74 74),Z2285,Z2285⟩,⟨(R Z3119 u122 122),(R Z7524 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7753 u28 28),(R u1 Z41 1)⟩,⟨Z917,Z4480,Z917,Z917⟩,⟨Z1797,Z5449,Z1797,Z1797⟩,⟨Z2499,(R Z6888 u74 74),Z2499,Z2499⟩⟩,⟨⟨(R u71 Z322 71),Z3722,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4930,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1977,Z5609,Z1977,Z1977⟩,⟨Z2662,(R (R (R Z7128 u28 28) u31 31) u74 74),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z579 76),Z3886,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1372,(R Z5066 u84 84),Z1372,Z1372⟩,⟨Z2220,Z5817,Z2220,Z2220⟩,⟨(R u57 Z2937 57),(R Z7360 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4219,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5220,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2334,Z6766,Z2334,Z2334⟩,⟨(R u126 Z3303 126),(R Z7591 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3534,(R Z7781 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),Z4583,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1827,Z5489,Z1827,Z1827⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6923 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3757,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z4970,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2681,(R Z7192 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z615,Z4071,Z615,Z615⟩,⟨Z1392,(R Z5108 u84 84),Z1392,Z1392⟩,⟨Z2240,(R Z6309 u28 28),Z2240,Z2240⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7440,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z783 u12 12),Z4330,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),Z5245,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),(R Z6797 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3341,Z7630,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R Z7703 u31 31),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4396,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1739 102),Z5286,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2423,Z6836,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3619,Z7851,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z4654,Z1051,Z1051⟩,⟨Z1860,Z5542,Z1860,Z1860⟩,⟨Z2613,Z6991,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),Z3832,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5000,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),Z5688,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7261 u31 31),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z655,(R Z4134 u84 84),Z655,Z655⟩,⟨Z1490,(R Z5149 u84 84),Z1490,Z1490⟩,⟨Z2273,Z6724,Z2273,Z2273⟩,⟨Z3071,Z7485,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R (R Z7737 u28 28) u31 31),(R u65 Z29 65)⟩,⟨Z877,Z4442,Z877,Z877⟩,⟨Z1767,Z5433,Z1767,Z1767⟩,⟨Z2458,Z6863,Z2458,Z2458⟩⟩,⟨⟨(R u7 Z305 7),Z3670,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1097,(R Z4911 u84 84),Z1097,Z1097⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5570,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2647,(R Z7046 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z515 u12 12),Z3874,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5037,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2194,Z5774,Z2194,Z2194⟩,⟨(R u56 (R u40 Z2881 40) 56),Z7325,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4168 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1600,(R Z5176 u84 84),Z1600,Z1600⟩,⟨Z2289,(R Z6746 u74 74),Z2289,Z2289⟩,⟨(R u62 Z3190 62),(R Z7568 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R Z7764 u28 28),(R u65 Z62 65)⟩,⟨Z926,Z4490,Z926,Z926⟩,⟨Z1814,Z5467,Z1814,Z1814⟩,⟨(R Z2504 u104 104),(R (R Z6892 u31 31) u74 74),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u71 Z327 71),Z3729,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z4952,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5615,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2666,(R (R Z7136 u28 28) u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u76 Z589 76),Z3927,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1376,(R Z5089 u84 84),Z1376,Z1376⟩,⟨Z2224,Z5826,Z2224,Z2224⟩,⟨(R u57 Z2945 57),Z7370,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4231,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z5226,Z1640,Z1640⟩,⟨(R Z2344 u125 125),Z6779,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3318,(R Z7596 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3572,(R Z7794 u31 31),Z160⟩,⟨Z974,Z4595,Z974,Z974⟩,⟨(R u40 Z1831 40),Z5501,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6935,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3762,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1182,Z4974,Z1182,Z1182⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5663,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u56 Z2685 56),Z7216,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z628,Z4090,Z628,Z628⟩,⟨(R u76 Z1426 76),(R Z5115 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2244,(R Z6493 u28 28),Z2244,Z2244⟩,⟨(R u57 Z3020 57),(R (R Z7444 u28 28) u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z788,Z4343,Z788,Z788⟩,⟨(R u1 Z1675 1),Z5251,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6808 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3355,(R (R Z7643 u28 28) u31 31),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,Z7714,(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z4415,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,Z5293,Z1746,Z1746⟩,⟨Z2434,(R Z6841 u28 28),Z2434,Z2434⟩⟩,⟨⟨(R Z269 u38 38),Z3635,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u117 Z1058 117),Z4675,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1867 u104 104),Z5546,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2625,(R Z6999 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R Z436 u74 74),Z3840,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1235,Z5015,Z1235,Z1235⟩,⟨Z2136,Z5700,Z2136,Z2136⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7272,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z663,(R Z4139 u84 84),Z663,Z663⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5155 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u76 Z2277 76),(R Z6732 u74 74),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7494,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R Z7741 u28 28),(R u65 Z33 65)⟩,⟨(R u90 Z895 90),Z4448,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1787,Z5437,Z1787,Z1787⟩,⟨Z2467,Z6871,Z2467,Z2467⟩⟩,⟨⟨(R u7 Z314 7),Z3692,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1101,(R Z4915 u84 84),Z1101,Z1101⟩,⟨(R u102 Z1957 102),Z5588,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2652,(R Z7079 u74 74),Z2652,Z2652⟩⟩,⟨⟨(R u76 Z522 76),Z3878,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,Z5049,Z1341,Z1341⟩,⟨Z2207,Z5791,Z2207,Z2207⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7342,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4183 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),Z5209,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7581,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R Z7768 u28 28),(R u65 Z68 65)⟩,⟨Z938,Z4506,Z938,Z938⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨(R u57 Z2509 57),(R Z6897 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3737,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z4957,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5620,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2671 56),(R Z7145 u74 74),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z3967,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1384,(R Z5095 u84 84),Z1384,Z1384⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R u121 Z2955 121),Z7412,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z758,Z4246,Z758,Z758⟩,⟨Z1650,Z5233,Z1650,Z1650⟩,⟨Z2348,Z6785,Z2348,Z2348⟩,⟨Z3322,Z7605,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3589,Z7801,(R Z165 u12 12)⟩,⟨Z982,Z4604,Z982,Z982⟩,⟨(R u40 Z1836 40),Z5513,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2581,(R Z6950 u31 31),Z2581,Z2581⟩⟩,⟨⟨(R u71 Z363 71),Z3778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1191 56),Z4982,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨Z2706,(R Z7238 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z635,Z4095,Z635,Z635⟩,⟨(R u90 Z1433 90),(R Z5120 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2250,(R (R Z6533 u28 28) u31 31),Z2250,Z2250⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7451 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z795 76),Z4350,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),Z5268,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6812,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3373,Z7674,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7727,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z4430,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1752,Z5305,Z1752,Z1752⟩,⟨Z2449,(R Z6846 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u102 Z288 102),Z3645,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1076,Z4702,Z1076,Z1076⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨Z2637,(R Z7006 u31 31),Z2637,Z2637⟩⟩,⟨⟨(R Z462 u12 12),Z3860,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5022,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2159,Z5759,Z2159,Z2159⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7288,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z676,(R Z4151 u84 84),Z676,Z676⟩,⟨(R u62 Z1515 62),(R Z5160 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2281 76),(R Z6737 u74 74),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3114,(R Z7513 u31 31),Z3114,Z3114⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3475,(R Z7746 u28 28),(R u1 Z37 1)⟩,⟨(R u90 Z908 90),Z4463,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1792,Z5445,Z1792,Z1792⟩,⟨Z2484,(R Z6884 u74 74),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z318 71),Z3710,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,Z4924,Z1108,Z1108⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5592,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2658,(R Z7100 u74 74),Z2658,Z2658⟩⟩,⟨⟨Z535,Z3882,Z535,Z535⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5061 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2212,Z5800,Z2212,Z2212⟩,⟨(R u56 (R u40 Z2897 40) 56),(R (R Z7353 u28 28) u31 31),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u7 Z720 7),Z4206,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5214,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2320 u61 61),Z6757,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7587,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3527,(R Z7776 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4566,Z958,Z958⟩,⟨Z1822,Z5482,Z1822,Z1822⟩,⟨(R u121 Z2535 121),(R Z6907 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3752,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z4964,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5627,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2676,(R Z7178 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R u76 Z597 76),Z4055,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1388,(R Z5102 u84 84),Z1388,Z1388⟩,⟨Z2236,Z6005,Z2236,Z2236⟩,⟨(R u121 Z2962 121),Z7427,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z778,Z4319,Z778,Z778⟩,⟨(R Z1654 u94 94),Z5239,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2360 62),Z6791,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,Z7616,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3595,Z7828,(R Z190 u84 84)⟩,⟨(R Z992 u28 28),Z4623,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1846,Z5519,Z1846,Z1846⟩,⟨Z2589,Z6965,Z2589,Z2589⟩⟩,⟨⟨(R Z386 u104 104),Z3787,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u56 Z1200 56),Z4986,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2095 57),Z5674,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2716 u84 84),Z7244,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z646,Z4103,Z646,Z646⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5128 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2259,Z6714,Z2259,Z2259⟩,⟨(R u57 Z3034 57),(R Z7458 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z799,Z4371,Z799,Z799⟩,⟨(R u65 Z1704 65),Z5272,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2406,Z6821,Z2406,Z2406⟩,⟨Z3380,(R Z7693 u28 28),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41595 ok41595)
