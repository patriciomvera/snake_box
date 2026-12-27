import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s16170 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8486529200181396406336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 132504104607917) (lf 8781541985277836836906) (lf 132504104607917) (lf 132504104607917)) (lf 57181383442500) (lf 125353654517844)) (node (node (lf 1433739) (lf 128649974775894) (lf 1433739) (lf 1433739)) (lf 12550758555) (lf 62129789796400) (lf 109956934729756)) (node (node (lf 972878685320429704) (lf 7305631303900850290696) (lf 972878685320429704) (lf 972878685320429704)) (lf 48933703852103) (lf 3227927) (lf 9150404814656219037748)) (node (node (lf 11208532105) (lf 7305793440084505690132) (lf 11208532105) (lf 11208532105)) (lf 14027399313) (lf 98965375320116) (lf 1116992771199762486))) (node (node (node (lf 2483134469) (lf 1053952271081717832) (lf 2483134469) (lf 2483134469)) (node (lf 12282388643) (lf 972888582535184458) (lf 12282388643) (lf 12282388643)) (lf 1108016365720846534) (lf 9328918618)) (node (node (lf 5436088337) (lf 1117019159478976602) (lf 5436088337) (lf 5436088337)) (lf 532512) (lf 2023651) (lf 136347495612444)) (node (node (lf 2214846487) (lf 8781415865796572561416) (lf 2214846487) (lf 2214846487)) (lf 119310502125765) (lf 3178821) (lf 98962489638964)) (node (node (lf 58827831877675) (lf 7305631313796454940698) (lf 58827831877675) (lf 58827831877675)) (lf 48384216432660) (lf 100064886964278) (lf 8855473083357955145782))) (node (node (node (lf 1122439) (lf 8855464086054305038408) (lf 1122439) (lf 1122439)) (node (lf 64874877435942) (lf 972886378143219782) (lf 64874877435942) (lf 64874877435942)) (lf 13282196226605860028488) (lf 1053968765970890854)) (node (node (lf 14161191059) (lf 9150666049822886068324) (lf 14161191059) (lf 14161191059)) (lf 15235342531) (lf 2023607) (lf 9150395803058917769260)) (node (node (lf 12953329809) (lf 7969885227341442498568) (lf 12953329809) (lf 12953329809)) (lf 14027415749) (lf 3252619) (lf 1080962874132398132)) (node (node (lf 97318390292645) (lf 7674737335355692335136) (lf 97318390292645) (lf 97318390292645)) (lf 16644776136) (lf 1116994970222804999) (lf 1035930175722389562))) (node (node (node (lf 1269899) (lf 125351037239380) (lf 1269899) (lf 1269899)) (lf 12953526453) (lf 16175194343) (lf 1080962874132037660)) (node (node (lf 12282159251) (lf 7305577260705321746440) (lf 12282159251) (lf 12282159251)) (lf 56630687899719) (lf 3318163) (lf 94564443144236)) (node (node (lf 12148121765) (lf 7969732107153134878732) (lf 12148121765) (lf 12148121765)) (lf 16040730831) (lf 136348770959388) (lf 8633941017687197483062)) (node (node (lf 1433771) (lf 8781415882289246978086) (lf 1433771) (lf 1433771)) (lf 7181475939) (lf 109960491696200) (lf 900825485033406528)))) (node (node (node (node (lf 1335431) (lf 9150639008433912496192) (lf 1335431) (lf 1335431)) (node (lf 132504104607889) (lf 8781560002974881234992) (lf 132504104607889) (lf 132504104607889)) (lf 125909316706469) (lf 136348770959444)) (node (node (lf 1695879) (lf 1053967664244621398) (lf 1695879) (lf 1695879)) (lf 1581243) (lf 16175186128) (lf 1035937872303685660)) (node (node (lf 837756402512576650) (lf 8781388844198808289288) (lf 837756402512576650) (lf 837756402512576650)) (lf 48933166964745) (lf 3162395) (lf 864790090139303988)) (node (node (lf 12416589989) (lf 7969885233938512265236) (lf 12416589989) (lf 12416589989)) (lf 1728595) (lf 98965375369268) (lf 1053942375477067830))) (node (node (node (lf 10000343173) (lf 1026930672914874440) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 118759604682840) (lf 1482805) (lf 1482805)) (lf 1108016365720617126) (lf 131950724382810)) (node (node (lf 11879456909) (lf 1053967664244621408) (lf 11879456909) (lf 11879456909)) (lf 12953460897) (lf 135255098540210) (lf 126450683084828)) (node (node (lf 14966595743) (lf 882806691161735176) (lf 14966595743) (lf 14966595743)) (lf 972888033719779464) (lf 3227975) (lf 1116991671688134708)) (node (node (lf 6862972516324592599178) (lf 972878684917268506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1777753) (lf 1035927979182309430) (lf 7379562422871689527354))) (node (node (node (lf 1122313) (lf 9150620998433449492552) (lf 1122313) (lf 1122313)) (lf 12282290327) (lf 60480320978986) (lf 1117019160754192486)) (node (node (lf 14161240211) (lf 5682227753418909384712) (lf 14161240211) (lf 14161240211)) (lf 1613893) (lf 8121139304) (lf 9150404810258172526636)) (node (node (lf 11208532131) (lf 7969930263337716285448) (lf 11208532131) (lf 11208532131)) (lf 13624713357) (lf 94567328481308) (lf 9150620987438333214772)) (node (node (lf 792728653582860428) (lf 828753601907441700) (lf 792728653582860428) (lf 792728653582860428)) (lf 50033282596890) (lf 105562176667712) (lf 1026922976333447226))) (node (node (node (lf 80999653353768227677749252) (lf 136347495694420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16711622837) (lf 16040943847) (lf 100061195714588)) (node (node (lf 10805747849) (lf 6124994647185017716744) (lf 10805747849) (lf 10805747849)) (lf 127007083520195) (lf 3293449) (lf 1026915279752134700)) (node (node (lf 15369281669) (lf 8781442889593360089100) (lf 15369281669) (lf 15369281669)) (lf 14966972615) (lf 864785695783780396) (lf 900819987072614454)) (node (node (lf 1450033) (lf 1071957877524906022) (lf 1450033) (lf 1450033)) (lf 15772459235) (lf 1035937874786959432) (lf 9150485886046581620800)))) (node (node (node (node (lf 1335443) (lf 1026930672914825288) (lf 1335443) (lf 1335443)) (node (lf 3557187619) (lf 972885284000301124) (lf 3557187619) (lf 3557187619)) (lf 125909249589412) (lf 125353654517846)) (node (node (lf 7600842271574581133446) (lf 1080990361923141718) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1532087) (lf 16174940336) (lf 5772050460)) (node (node (lf 18143888236557) (lf 7453232278088559411208) (lf 18143888236557) (lf 18143888236557)) (lf 57730333745221) (lf 3260711) (lf 900818887292551220)) (node (node (lf 101166882275492) (lf 8781442895090918227990) (lf 101166882275492) (lf 101166882275492)) (lf 5839151171) (lf 1080962875944468532) (lf 1026920777310273590))) (node (node (node (lf 11074183301) (lf 1117002666804461640) (lf 11074183301) (lf 11074183301)) (node (lf 3557064724) (lf 7969885260326791331908) (lf 3557064724) (lf 3557064724)) (lf 66528037642343) (lf 126453166162016)) (node (node (lf 14027071633) (lf 1080990361923141728) (lf 14027071633) (lf 14027071633)) (lf 6644342851) (lf 8121147447) (lf 1080989262411497500)) (node (node (lf 1318945) (lf 972878683709308936) (lf 1318945) (lf 1318945)) (lf 58829979607107) (lf 3244363) (lf 1053941275965440052)) (node (node (lf 1417261) (lf 891797395594592282) (lf 1417261) (lf 1417261)) (lf 53332287348809) (lf 900822189384204346) (lf 900822186095870010))) (node (node (node (lf 1187977) (lf 6040502356) (lf 1187977) (lf 1187977)) (lf 12416639157) (lf 129207784521898) (lf 1117024658312331376)) (node (node (lf 46732801187861) (lf 6493884492663606050824) (lf 46732801187861) (lf 46732801187861)) (lf 11953940559313576148996) (lf 16712122552) (lf 8412616112101741101100)) (node (node (lf 12013887651) (lf 6272559594774731063308) (lf 12013887651) (lf 12013887651)) (lf 1613965) (lf 9060401180) (lf 837769591886659638)) (node (node (lf 3288719403) (lf 7969759141945038684196) (lf 3288719403) (lf 3288719403)) (lf 14966964382) (lf 1053947874981527616) (lf 1035930175722487866))) (node (node (node (lf 11610988677) (lf 1080990361923141716) (lf 11610988677) (lf 11610988677)) (lf 16711688377) (lf 16040943791) (lf 1080963973643681820)) (node (node (lf 14563844233) (lf 5903651732698609958920) (lf 14563844233) (lf 14563844233)) (lf 1035937878814244998) (lf 3244301) (lf 9150638997438796218412)) (node (node (lf 56628540137507) (lf 7969885229540465754124) (lf 56628540137507) (lf 56628540137507)) (lf 53331750412361) (lf 94567328858156) (lf 8855337975369133785142)) (node (node (lf 11216124826914795126800) (lf 7305703380186586021930) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15504007363) (lf 1117002668079775816) (lf 1035933474257272896)))) (node (node (node (node (lf 872488965) (lf 1117002666804412488) (lf 872488965) (lf 872488965)) (node (lf 12550840499) (lf 972886383511928902) (lf 12550840499) (lf 12550840499)) (lf 61029942616103) (lf 131950724382806)) (node (node (lf 5435957261) (lf 1117024657037197398) (lf 5435957261) (lf 5435957261)) (lf 1499295) (lf 811091) (lf 136347495596060)) (node (node (lf 17594132414476) (lf 828755799051681800) (lf 17594132414476) (lf 17594132414476)) (lf 48933703852041) (lf 3244331) (lf 8486403092794760036404)) (node (node (lf 101166882259080) (lf 7969876227838769135638) (lf 101166882259080) (lf 101166882259080)) (lf 48933972254741) (lf 864791193073483830) (lf 1116992771199860790))) (node (node (node (lf 73735) (lf 1080973869248675912) (lf 73735) (lf 73735)) (node (lf 828761849185206420) (lf 972885278631592004) (lf 828761849185206420) (lf 828761849185206420)) (lf 62129454227529) (lf 1035953267949748324)) (node (node (lf 5570224147) (lf 8855473108646722584676) (lf 5570224147) (lf 5570224147)) (lf 14161584323) (lf 2040055) (lf 1117021358502264860)) (node (node (lf 53330676293649) (lf 7305793433487435923464) (lf 53330676293649) (lf 53330676293649)) (lf 15772278987) (lf 3228009) (lf 1116991671688183860)) (node (node (lf 26941055082509) (lf 7305676353091263610912) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769429) (lf 102263910301754) (lf 8855337977568157040698))) (node (node (node (lf 221195) (lf 128649974693972) (lf 221195) (lf 221195)) (lf 136902151184567) (lf 13503516619794991923246) (lf 1080958476085461020)) (node (node (lf 98966046916740) (lf 8781280757807751200776) (lf 98966046916740) (lf 98966046916740)) (lf 15369576645) (lf 16510730462) (lf 94563772039212)) (node (node (lf 55528894275589) (lf 7453178237092054122508) (lf 55528894275589) (lf 55528894275589)) (lf 5302214727) (lf 125353654517788) (lf 9150422830154240180278)) (node (node (lf 11879702699) (lf 7674737337554715590692) (lf 11879702699) (lf 11879702699)) (lf 53332622901280) (lf 109960491597896) (lf 9150666026733141884986))) (node (node (node (lf 1187975) (lf 6443188310) (lf 1187975) (lf 1187975)) (lf 3959832602) (lf 62129856913489) (lf 1116994970222805020)) (node (node (lf 14564139145) (lf 6493947543058389352456) (lf 14564139145) (lf 14564139145)) (lf 44535120453701) (lf 3260687) (lf 819754094670823476)) (node (node (lf 15503646887) (lf 7305604288900155785236) (lf 15503646887) (lf 15503646887)) (lf 14027448521) (lf 1116987274916986924) (lf 100062001266742)) (node (node (lf 12953460909) (lf 972878685991010346) (lf 12953460909) (lf 12953460909)) (lf 8634112179769926238370) (lf 6040485899) (lf 1035933474257289280))))) (node (node (node (node (node (lf 1106053) (lf 8855464081656258527296) (lf 1106053) (lf 1106053)) (node (lf 12953460881) (lf 972870984980430890) (lf 12953460881) (lf 12953460881)) (lf 57181383442468) (lf 126453166162004)) (node (node (lf 1695883) (lf 131948912312406) (lf 1695883) (lf 1695883)) (lf 102816283967642) (lf 62129789599792) (lf 109957203165212)) (node (node (lf 972878685320413320) (lf 6272631650169745866760) (lf 972878685320413320) (lf 972878685320413320)) (lf 57729796874311) (lf 3277079) (lf 7379535397975390371892)) (node (node (lf 12416589991) (lf 7969876226739257507860) (lf 12416589991) (lf 12416589991)) (lf 16174948497) (lf 98965106901044) (lf 100062001283126))) (node (node (node (lf 4630683653) (lf 1080973869248593992) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 111063023288394) (lf 12282388627) (lf 12282388627)) (lf 1108016365720846502) (lf 125353654517850)) (node (node (lf 5436219409) (lf 1117021358502264922) (lf 5436219409) (lf 5436219409)) (lf 4362469408) (lf 2023603) (lf 6443188252)) (node (node (lf 2080595991) (lf 7305703361494888349704) (lf 2080595991) (lf 2080595991)) (lf 114912455614601) (lf 3227973) (lf 1026919677798547508)) (node (node (lf 90067113590792198824411146) (lf 8781442897289941483546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48934106587159) (lf 100064886997046) (lf 9150620988537844842550))) (node (node (node (lf 1237127) (lf 9150611991234194735176) (lf 1237127) (lf 1237127)) (node (lf 64874877435926) (lf 999907975907491910) (lf 64874877435926) (lf 64874877435926)) (lf 1925227) (lf 1080990363466727526)) (node (node (lf 12013723795) (lf 9150639029324633423974) (lf 12013723795) (lf 12013723795)) (lf 14161633475) (lf 16577781943) (lf 819749695819005996)) (node (node (lf 105563922088080) (lf 8191246156226359771144) (lf 105563922088080) (lf 105563922088080)) (lf 1712331) (lf 3187075) (lf 1116991671688233012)) (node (node (lf 97318390292621) (lf 7969885240535582031904) (lf 97318390292621) (lf 97318390292621)) (lf 52232909840411) (lf 1116994971229945914) (lf 1080966172667183162))) (node (node (node (lf 1400971) (lf 126450683084884) (lf 1400971) (lf 1400971)) (lf 12953526453) (lf 132507192058031) (lf 1116991671687872540)) (node (node (lf 819742003734659206) (lf 7674512142180183867400) (lf 819742003734659206) (lf 819742003734659206)) (lf 98530627489893313900199942) (lf 3178761) (lf 1026915279752052780)) (node (node (lf 15369347237) (lf 828755799320117260) (lf 15369347237) (lf 15369347237)) (lf 13893198023) (lf 810742500255236140) (lf 9150449851752004452406)) (node (node (lf 16040452267) (lf 8781442903887011250214) (lf 16040452267) (lf 16040452267)) (lf 7181492323) (lf 1026930672914726919) (lf 8412616123096857378880)))) (node (node (node (node (lf 1204363) (lf 109956934828104) (lf 1204363) (lf 1204363)) (node (lf 8855301943827497320592) (lf 7969930285327948841008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15369781444) (lf 9060434006)) (node (node (lf 1433759) (lf 1080989262411497558) (lf 1433759) (lf 1433759)) (lf 1581239) (lf 16175186096) (lf 1053952271081603100)) (node (node (lf 86871821664394) (lf 6272640657369000624136) (lf 86871821664394) (lf 86871821664394)) (lf 57729259986953) (lf 3244321) (lf 8486367063997741006900)) (node (node (lf 11879620745) (lf 891794097059708948) (lf 11879620745) (lf 11879620745)) (lf 5839167571) (lf 98965375418420) (lf 1080963973643943990))) (node (node (node (lf 11074084997) (lf 1035937872303833160) (lf 11074084997) (lf 11074084997)) (node (lf 3557179428) (lf 1071975470918910040) (lf 3557179428) (lf 3557179428)) (lf 62129454243941) (lf 136348770959450)) (node (node (lf 14026940557) (lf 1080989262411497568) (lf 14026940557) (lf 14026940557)) (lf 106115221553312) (lf 2023543) (lf 131948912312348)) (node (node (lf 1302683) (lf 891813890416492552) (lf 1302683) (lf 1302683)) (lf 972891882211819656) (lf 3293511) (lf 98962489655348)) (node (node (lf 8633859947400709554314) (lf 7305793443383040573466) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332287348821) (lf 1116992772206690358) (lf 9150449853951027707962))) (node (node (node (lf 1188959098322862084) (lf 8855491107652069310536) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16577388711) (lf 130857656139978) (lf 1080992562758418538)) (node (node (lf 1220629) (lf 5903588682303826657288) (lf 1220629) (lf 1220629)) (lf 55531042021443) (lf 8121139288) (lf 9150422824656682041388)) (node (node (lf 11476967587) (lf 936823496263729160) (lf 11476967587) (lf 11476967587)) (lf 1712325) (lf 100064886702108) (lf 9150639001836842729524)) (node (node (lf 96768634470540) (lf 828755800930730020) (lf 96768634470540) (lf 96768634470540)) (lf 1826911) (lf 1026926277217255488) (lf 1080966172667199546))) (node (node (node (lf 9887580933094851559428) (lf 1035953265466703956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 16711622837) (lf 131407411994831) (lf 1026920777309929500)) (node (node (lf 12416458901) (lf 6272568599774962565128) (lf 12416458901) (lf 12416458901)) (lf 127007486189767) (lf 3326217) (lf 1035922479141093420)) (node (node (lf 125906229502117) (lf 101164465848332) (lf 125906229502117) (lf 125906229502117)) (lf 16040714439) (lf 900814492802809900) (lf 900819987475267638)) (node (node (lf 62126769446957) (lf 7674737338654227218470) (lf 62126769446957) (lf 62126769446957)) (lf 15369789635) (lf 1053952273296474184) (lf 105558888316992)))) (node (node (node (node (lf 1597587) (lf 1035937872303784008) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 107764488405060) (lf 3557187603) (lf 3557187603)) (lf 15369535652) (lf 126453166162006)) (node (node (lf 1140957193) (lf 1117019159478976598) (lf 1140957193) (lf 1140957193)) (lf 1532079) (lf 974947) (lf 6443139100)) (node (node (lf 15944730714125) (lf 8191102041038283653128) (lf 15944730714125) (lf 15944730714125)) (lf 48933166948361) (lf 3309863) (lf 900818887560986676)) (node (node (lf 96768164659336) (lf 936849887629803542) (lf 96768164659336) (lf 96768164659336)) (lf 14161559698) (lf 1116991672695062580) (lf 1035927976699232310))) (node (node (node (lf 13221666949) (lf 1026930672914923592) (lf 13221666949) (lf 13221666949)) (node (lf 99517816152213) (lf 891820485338775620) (lf 99517816152213) (lf 99517816152213)) (lf 62129454243913) (lf 128652189450336)) (node (node (lf 14027202705) (lf 1117019159478976608) (lf 14027202705) (lf 14027202705)) (lf 5033746499) (lf 7986798679) (lf 1117018059967332380)) (node (node (lf 53330676293663) (lf 999900281473581064) (lf 53330676293663) (lf 53330676293663)) (lf 12175256455500754599946) (lf 3244369) (lf 1080962874132316212)) (node (node (lf 26941055131685) (lf 972862188887408666) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769431) (lf 102263910203450) (lf 900822186498523194))) (node (node (node (lf 13490069641) (lf 6443155540) (lf 13490069641) (lf 13490069641)) (lf 12416639157) (lf 1071985919098699946) (lf 819749693805658140)) (node (node (lf 10182981046450943836164) (lf 7305541231908302716936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 13490495683) (lf 136905708208312) (lf 8633977040986658373676)) (node (node (lf 15235113123) (lf 7305577262904345001996) (lf 15235113123) (lf 15235113123)) (lf 114362766885004) (lf 6040027147) (lf 837769592020877366)) (node (node (lf 3288719399) (lf 7453277329477995986980) (lf 3288719399) (lf 3288719399)) (lf 53332690018337) (lf 1080969472745799744) (lf 1116994970223116346))) (node (node (node (lf 774698310208405636) (lf 1117019159478976596) (lf 774698310208405636) (lf 774698310208405636)) (lf 2039993) (lf 16040911055) (lf 1116992771199516700)) (node (node (lf 14564139157) (lf 6051225685288554807304) (lf 14564139157) (lf 14564139157)) (lf 1035941177416278150) (lf 3260685) (lf 6863008549512073887796)) (node (node (lf 10847144907794593103878) (lf 891789699013197836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62127843434569) (lf 94567328907308) (lf 9150485880549023481910)) (node (node (lf 11879702701) (lf 7969786166841337839658) (lf 11879702701) (lf 11879702701)) (lf 15504007331) (lf 9060401236) (lf 1116998268757901376)))) (node (node (node (node (lf 1409359877) (lf 109957203279944) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 108864000032838) (lf 12148170915) (lf 12148170915)) (lf 57731273252903) (lf 136348502523990)) (node (node (lf 2214731785) (lf 136347495694426) (lf 2214731785) (lf 2214731785)) (lf 864793395251757214) (lf 811059) (lf 6443155484)) (node (node (lf 15944663597068) (lf 7305676339897124077576) (lf 15944663597068) (lf 15944663597068)) (lf 57729796874249) (lf 3244337) (lf 8855337974269622157364)) (node (node (lf 1400875) (lf 891795196571336726) (lf 1400875) (lf 1400875)) (lf 48384216547396) (lf 900819990360948790) (lf 8486529194683838267446))) (node (node (node (lf 188423) (lf 1117002666804510792) (lf 188423) (lf 188423)) (node (lf 99517749035156) (lf 7969930297422576746566) (lf 99517749035156) (lf 99517749035156)) (lf 66527500738633) (lf 1053967666459263076)) (node (node (lf 10134659219) (lf 9150621013826612281444) (lf 10134659219) (lf 10134659219)) (lf 15235326147) (lf 16712130791) (lf 1117024657037197340)) (node (node (lf 10625612834976808796176) (lf 7969876220142187741192) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15772246211) (lf 3342697) (lf 1026919677798645812)) (node (node (lf 26391299309604) (lf 7305703374689027883040) (lf 26391299309604) (lf 26391299309604)) (lf 66526426865737) (lf 1026922978950807610) (lf 9150485882748046737466))) (node (node (node (lf 352267) (lf 131948912230484) (lf 352267) (lf 352267)) (lf 1515703) (lf 132507192090855) (lf 1116987273641295900)) (node (node (lf 10256632915856606773254) (lf 5903624711100845686792) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 125907571875973) (lf 3162371) (lf 94564443127852)) (node (node (lf 12148056227) (lf 6272613637970259607564) (lf 12148056227) (lf 12148056227)) (lf 14027448523) (lf 126453166161948) (lf 864791189650931766)) (node (node (lf 11879702695) (lf 972867686445547556) (lf 11879702695) (lf 11879702695)) (lf 53332220182560) (lf 109960223178824) (lf 900825484228100160))) (node (node (node (lf 1302673) (lf 136347495645270) (lf 1302673) (lf 1302673)) (lf 3959767066) (lf 62129856913457) (lf 900825483422728220)) (node (node (lf 828750302433935496) (lf 828747002958528520) (lf 828750302433935496) (lf 828750302433935496)) (lf 48933166964805) (lf 3178773) (lf 8412535051706494795828)) (node (node (lf 8486322024707295297670) (lf 6272613642368306118676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16174948559) (lf 900818890849321012) (lf 1026920777310175286)) (node (node (lf 11879686289) (lf 101166479114282) (lf 11879686289) (lf 11879686289)) (lf 1876069) (lf 9328869460) (lf 1116998268757917760))))) (node (node (node (node (node (lf 1138821) (lf 8855473088855513284672) (lf 1138821) (lf 1138821)) (node (lf 16174817457) (lf 7674737344151785357360) (lf 16174817457) (lf 16174817457)) (lf 55531914428452) (lf 131950724382804)) (node (node (lf 1302663) (lf 136347495694422) (lf 1302663) (lf 1302663)) (lf 12953542839) (lf 62129386946608) (lf 109957605818396)) (node (node (lf 50031738724379) (lf 6493992579054663139336) (lf 50031738724379) (lf 50031738724379)) (lf 44535120453641) (lf 3293463) (lf 8855274923874838855732)) (node (node (lf 11879637129) (lf 882786897804951572) (lf 11879637129) (lf 11879637129)) (lf 132505178546321) (lf 98965375336500) (lf 1026920777310191670))) (node (node (node (lf 4630814725) (lf 1117002666804428872) (lf 4630814725) (lf 4630814725)) (node (lf 12550824099) (lf 972891881070067792) (lf 12550824099) (lf 12550824099)) (lf 1071983720075411622) (lf 126453166162010)) (node (node (lf 9731940489) (lf 1117024657037197402) (lf 9731940489) (lf 9731940489)) (lf 4362469408) (lf 1859763) (lf 136347495645212)) (node (node (lf 6375596055) (lf 8191147077034557440008) (lf 6375596055) (lf 6375596055)) (lf 7969930299079227113608) (lf 3162439) (lf 1035926877187506228)) (node (node (lf 129204227498147) (lf 891813891624452122) (lf 129204227498147) (lf 129204227498147)) (lf 52232641372183) (lf 100064887046198) (lf 9150639002936354357302))) (node (node (node (lf 1368199) (lf 8634112164368642523208) (lf 1368199) (lf 1368199)) (node (lf 531454995955236886) (lf 972891875701358672) (lf 531454995955236886) (lf 531454995955236886)) (lf 61030076604459) (lf 1080990363735162982)) (node (node (lf 14161207443) (lf 9150666050922397696102) (lf 14161207443) (lf 14161207443)) (lf 15235375299) (lf 2039929) (lf 819749695953223724)) (node (node (lf 2617548835) (lf 891787499989942280) (lf 2617548835) (lf 2617548835)) (lf 14027415693) (lf 3219847) (lf 9150611980239078457396)) (node (node (lf 97318390243469) (lf 891800694129475616) (lf 97318390243469) (lf 97318390243469)) (lf 51683154083914) (lf 1116994971498381370) (lf 1116994970223018042))) (node (node (node (lf 1663115) (lf 128649974775892) (lf 1663115) (lf 1663115)) (lf 136902151184565) (lf 16175194319) (lf 837769590141796380)) (node (node (lf 10134659209) (lf 7969660047360073564168) (lf 10134659209) (lf 10134659209)) (lf 98531217785703672605851654) (lf 3211529) (lf 1080958476085805100)) (node (node (lf 12148056197) (lf 7969759128750899150860) (lf 12148056197) (lf 12148056197)) (lf 14966972619) (lf 819749699509993516) (lf 900819986669961270)) (node (node (lf 1433767) (lf 891813892429758502) (lf 1433767) (lf 1433767)) (lf 6913024035) (lf 1026930672914726923) (lf 8486403099391829803072)))) (node (node (node (node (lf 1335435) (lf 109957203263560) (lf 1335435) (lf 1335435)) (node (lf 3691421747) (lf 8781623053369664536624) (lf 3691421747) (lf 3691421747)) (lf 15369781412) (lf 9060483158)) (node (node (lf 1695903) (lf 1117018059967332438) (lf 1695903) (lf 1695903)) (lf 1581231) (lf 132507124760752) (lf 1080973869248479260)) (node (node (lf 102264984453258) (lf 828753600028393480) (lf 102264984453258) (lf 102264984453258)) (lf 48933703852101) (lf 3277089) (lf 9150449850652492824628)) (node (node (lf 12416589961) (lf 7969930269934786052116) (lf 12416589961) (lf 12416589961)) (lf 6107603027) (lf 1026919680415924276) (lf 1116992771199778870))) (node (node (node (lf 10000375941) (lf 1053952271081750600) (lf 10000375941) (lf 10000375941)) (node (lf 3557179412) (lf 130854232637544) (lf 3557179412) (lf 3557179412)) (lf 66527500755045) (lf 125353654517856)) (node (node (lf 11879456905) (lf 1117018059967332448) (lf 11879456905) (lf 11879456905)) (lf 1597507) (lf 8121147495) (lf 136347495694364)) (node (node (lf 1302679) (lf 909828288926007304) (lf 1302679) (lf 1302679)) (lf 972891882211803272) (lf 3162443) (lf 1026919677798563892)) (node (node (lf 8633913991695816810634) (lf 7674737332057157451802) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 48934106603593) (lf 1116992772475125814) (lf 900822185693216826))) (node (node (node (lf 9740205138888510980100) (lf 9150639012831959007304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9076626847213796245654) (lf 130857656139946) (lf 1117021359777448042)) (node (node (lf 46731190509587) (lf 6051162634893771505672) (lf 46731190509587) (lf 46731190509587)) (lf 55531042054213) (lf 8121024600) (lf 9150449846254446313516)) (node (node (lf 15235063971) (lf 972852293282758664) (lf 15235063971) (lf 15235063971)) (lf 14027366541) (lf 109960491499548) (lf 9150666023434607001652)) (node (node (lf 95119165653132) (lf 7305676355290286866468) (lf 95119165653132) (lf 95119165653132)) (lf 53332690034775) (lf 1026926277485690944) (lf 1116994970223034426))) (node (node (node (lf 9887652990688889487364) (lf 1080989262411497556) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1581241) (lf 131407411994799) (lf 1035927976698888220)) (node (node (lf 14563942549) (lf 7305586267904576503816) (lf 14563942549) (lf 14563942549)) (lf 927851487757353094) (lf 3178765) (lf 1116987273641721900)) (node (node (lf 8412526040113556504708) (lf 7305793435686459179020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040845519) (lf 94567328809004) (lf 8412616117599299239990)) (node (node (lf 62126769446929) (lf 972868785957175334) (lf 62126769446929) (lf 62126769446929)) (lf 15369789603) (lf 1080973871060746312) (lf 105559559405632)))) (node (node (node (node (lf 1597603) (lf 1053952271081701448) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 909835988728627270) (lf 3959873587) (lf 3959873587)) (lf 1892455) (lf 128652189450326)) (node (node (lf 2214731789) (lf 1080992560946430038) (lf 2214731789) (lf 2214731789)) (lf 1532063) (lf 974931) (lf 126450682986524)) (node (node (lf 18143888187405) (lf 8781397851398063046664) (lf 18143888187405) (lf 18143888187405)) (lf 57729259970569) (lf 3162411) (lf 900818887963639860)) (node (node (lf 101166211170440) (lf 101165136936982) (lf 101166211170440) (lf 101166211170440)) (lf 48933972369477) (lf 1116991672963498036) (lf 1053942375477149750))) (node (node (node (lf 13221798021) (lf 1035937872303882312) (lf 13221798021) (lf 13221798021)) (node (lf 101167217918116) (lf 7969930296323065118788) (lf 101167217918116) (lf 101167217918116)) (lf 66527500755017) (lf 136348502524000)) (node (node (lf 1543675923) (lf 1117021358502264928) (lf 1543675923) (lf 1543675923)) (lf 13356277955) (lf 7986798647) (lf 1080990361923141660)) (node (node (lf 35736342732817) (lf 101164197412872) (lf 35736342732817) (lf 35736342732817)) (lf 12175328513094792527882) (lf 3211615) (lf 1116991671688151092)) (node (node (lf 26941055131661) (lf 7305649331493499338784) (lf 26941055131661) (lf 26941055131661)) (lf 66526426882121) (lf 102263910219834) (lf 8412616119798322495546))) (node (node (node (lf 1646729) (lf 125351037157460) (lf 1646729) (lf 1646729)) (lf 136901614297269) (lf 1957999) (lf 900814488306286620)) (node (node (lf 12147925139) (lf 7453115184498247565320) (lf 12147925139) (lf 12147925139)) (lf 125907571876035) (lf 16577847519) (lf 8855337969871575646252)) (node (node (lf 1351717) (lf 6272586616372495335436) (lf 1351717) (lf 1351717)) (lf 5436465227) (lf 9328869404) (lf 837769592691966006)) (node (node (lf 3154468903) (lf 7969786163542802956324) (lf 3154468903) (lf 3154468903)) (lf 53332689952801) (lf 1116998269764829248) (lf 9150611983537613340730))) (node (node (node (lf 81605370723245044590002182) (lf 1117021358502264916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1531963) (lf 8855513644349823500462) (lf 900822184887795740)) (node (node (lf 12416458889) (lf 6125012661583527231496) (lf 12416458889) (lf 12416458889)) (lf 1035941177349128326) (lf 3211535) (lf 7379517383576880857140)) (node (node (lf 12282290339) (lf 972854492306014220) (lf 12282290339) (lf 12282290339)) (lf 62128917192777) (lf 1026915282369413164) (lf 100061330178102)) (node (node (lf 12953460911) (lf 8781442906086034505770) (lf 12953460911) (lf 12953460911)) (lf 15772442819) (lf 5772050443) (lf 105559559422016)))) (node (node (node (node (lf 2483101701) (lf 109957605933128) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 1071965575314260038) (lf 12148170899) (lf 12148170899)) (lf 61029808136231) (lf 136348770959446)) (node (node (lf 3288473609) (lf 1117018059967332442) (lf 3288473609) (lf 3288473609)) (lf 1581121) (lf 679987) (lf 125351037157404)) (node (node (lf 17594132365324) (lf 7453250292487068925960) (lf 17594132365324) (lf 17594132365324)) (lf 57730333745161) (lf 3309873) (lf 9150485879449511854132)) (node (node (lf 58827026571307) (lf 972859989864153110) (lf 58827026571307) (lf 58827026571307)) (lf 48384216547348) (lf 100064886947894) (lf 8855464076158700388406))) (node (node (node (lf 319495) (lf 8486529204579442917448) (lf 319495) (lf 319495)) (node (lf 101167217803412) (lf 936857581124190278) (lf 101167217803412) (lf 101167217803412)) (lf 66528037642313) (lf 1117018060974129252)) (node (node (lf 10403094675) (lf 8855491123045232099428) (lf 10403094675) (lf 10403094675)) (lf 13624729795) (lf 16712130743) (lf 7379508371979579588652)) (node (node (lf 10625756950164884652048) (lf 7453376393276635529224) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 129206509461699) (lf 3244399) (lf 1035926877187604532)) (node (node (lf 26391299309580) (lf 891813892027105312) (lf 26391299309580) (lf 26391299309580)) (lf 66526963769417) (lf 1035930178205564986) (lf 102260353433658))) (node (node (node (lf 614411) (lf 136347495612500) (lf 614411) (lf 614411)) (lf 16711622839) (lf 16175194347) (lf 900818886352863260)) (node (node (lf 10256777031044682629126) (lf 828743704423596040) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 15369543813) (lf 3195139) (lf 1080958476085788716)) (node (node (lf 15369281699) (lf 7305631306099873546252) (lf 15369281699) (lf 15369281699)) (lf 14027448519) (lf 128652189450268) (lf 864791189785149494)) (node (node (lf 1450159) (lf 828755801064947750) (lf 1450159) (lf 1450159)) (lf 1859683) (lf 109960491647048) (lf 900825484362317888))) (node (node (node (lf 1695889) (lf 125351037239382) (lf 1695889) (lf 1695889)) (lf 32438948806682) (lf 62129454063665) (lf 1116998268757737500)) (node (node (lf 972865490509791368) (lf 7305604282303086018568) (lf 972865490509791368) (lf 972865490509791368)) (lf 57729259987013) (lf 3162391) (lf 8486322028001467220020)) (node (node (lf 11879637157) (lf 7305631310497920057364) (lf 11879637157) (lf 11879637157)) (lf 132505178595529) (lf 98965106884660) (lf 1035927976699134006)) (node (node (lf 16174686381) (lf 7674737340853250474026) (lf 16174686381) (lf 16174686381)) (lf 57731139264581) (lf 9060483156) (lf 1116998268757950528))))) (node (node (node (node (node (lf 1204359) (lf 9150620994035402981440) (lf 1204359) (lf 1204359)) (node (lf 16174686353) (lf 8781541988576371720240) (lf 16174686353) (lf 16174686353)) (lf 57181383196708) (lf 136348502523988)) (node (node (lf 1433735) (lf 1035953265466703958) (lf 1433735) (lf 1433735)) (lf 12953542815) (lf 132507191877809) (lf 1026930672914726940)) (node (node (lf 85231410240267290920763402) (lf 8191093033839028895752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 57730333745223) (lf 3326231) (lf 9150422829054728552500)) (node (node (lf 12416508041) (lf 7674737328758622568468) (lf 12416508041) (lf 12416508041)) (lf 1080978823360086160) (lf 98962086723595) (lf 1035927976699150390))) (node (node (node (lf 9463472261) (lf 109957605965896) (lf 9463472261) (lf 9463472261)) (node (lf 12550824083) (lf 114361558171728) (lf 12550824083) (lf 12550824083)) (lf 1108012517094375590) (lf 128652189450330)) (node (node (lf 10805715085) (lf 1035953265466703968) (lf 10805715085) (lf 10805715085)) (lf 12953526433) (lf 1728691) (lf 125351037239324)) (node (node (lf 1319071) (lf 8781442887394336833544) (lf 1319071) (lf 1319071)) (lf 936859236700815496) (lf 3211591) (lf 1080962874132299828)) (node (node (lf 129205167038635) (lf 936849887898239002) (lf 129205167038635) (lf 129205167038635)) (lf 4353854988144777773126) (lf 1026920779927552054) (lf 9150666024534118629430))) (node (node (node (lf 1630343) (lf 8855473093253559795784) (lf 1630343) (lf 1630343)) (node (lf 12282388631) (lf 8781623070961850581072) (lf 12282388631) (lf 12282388631)) (lf 60480320979018) (lf 1117019160485757030)) (node (node (lf 12013756563) (lf 9150666053121420951658) (lf 12013756563) (lf 12013756563)) (lf 8338874188302428700867) (lf 66528373178456) (lf 8855256905078282829868)) (node (node (lf 2886000675) (lf 8781541966586139164680) (lf 2886000675) (lf 2886000675)) (lf 1663173) (lf 9060483083) (lf 8855473082258443518004)) (node (node (lf 96768634470564) (lf 972865487422292000) (lf 96768634470564) (lf 96768634470564)) (lf 51683154083866) (lf 900825487650652224) (lf 102261024538682))) (node (node (node (lf 1155085) (lf 131948912312404) (lf 1155085) (lf 1155085)) (lf 1515701) (lf 16175194287) (lf 900819985864507420)) (node (node (lf 14563860629) (lf 666607518621007880) (lf 14563860629) (lf 14563860629)) (lf 113812943986883) (lf 3227913) (lf 1116987273641639980)) (node (node (lf 15369412773) (lf 7969786150348663422988) (lf 15369412773) (lf 15369412773)) (lf 16040714443) (lf 864785695515344940) (lf 900819986804178998)) (node (node (lf 1958063) (lf 101166210678822) (lf 1958063) (lf 1958063)) (lf 15504023779) (lf 1026930675532202056) (lf 8855337980866691924032)))) (node (node (node (node (lf 1597579) (lf 109957605916744) (lf 1597579) (lf 1597579)) (node (lf 3959857203) (lf 891820490707484740) (lf 3959857203) (lf 3959857203)) (lf 125909249589412) (lf 9328918614)) (node (node (lf 1695919) (lf 1053968763756265558) (lf 1695919) (lf 1695919)) (lf 1581215) (lf 132507124760752) (lf 1117002666804314140)) (node (node (lf 18143888236565) (lf 7305658325498614562824) (lf 18143888236565) (lf 18143888236565)) (lf 57729796874309) (lf 3211559) (lf 900818887158333492)) (node (node (lf 828759099600830600) (lf 747680008495218710) (lf 828759099600830600) (lf 828759099600830600)) (lf 6107619411) (lf 1035926879670681652) (lf 1116992771199811638))) (node (node (node (lf 11074117765) (lf 1080973869248626760) (lf 11074117765) (lf 11074117765)) (node (lf 29140413874196) (lf 7674737355146901635140) (lf 29140413874196) (lf 29140413874196)) (lf 57731273498697) (lf 126452897726560)) (node (node (lf 14026940553) (lf 1053968763756265568) (lf 14026940553) (lf 14026940553)) (lf 5033730115) (lf 8121147479) (lf 1035953265466703900)) (node (node (lf 1826975) (lf 936849886690279432) (lf 1826975) (lf 1826975)) (lf 1663051) (lf 3195211) (lf 1035926877187522612)) (node (node (lf 8633913991695749628042) (lf 7969885237237047148570) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 66526426882133) (lf 864793392096739386) (lf 900822185827434554))) (node (node (node (lf 13490004101) (lf 9150666034429723279432) (lf 13490004101) (lf 13490004101)) (lf 106115288719541) (lf 130857655943338) (lf 1117024658043895920)) (node (node (lf 46731190509573) (lf 6272523563778688778248) (lf 46731190509573) (lf 46731190509573)) (lf 11953868501719538221060) (lf 16712122584) (lf 900814489917128748)) (node (node (lf 11476983971) (lf 999873891047030792) (lf 11476983971) (lf 11476983971)) (lf 1712269) (lf 5637373963) (lf 7379535399074901999670)) (node (node (lf 96768634421388) (lf 7453250307880231714852) (lf 96768634421388) (lf 96768634421388)) (lf 12913148743045081579550) (lf 1035933476472012864) (lf 1026922976333529146))) (node (node (node (lf 11611021453) (lf 1117018059967332436) (lf 11611021453) (lf 11611021453)) (lf 16711688377) (lf 16040943823) (lf 1053942375476805660)) (node (node (lf 12416360585) (lf 7969669054559328321544) (lf 12416360585) (lf 12416360585)) (lf 8486430125394151096454) (lf 3195149) (lf 9150620983040286703660)) (node (node (lf 1368103) (lf 7674737324360576057356) (lf 1368103) (lf 1368103)) (lf 1712209) (lf 94567328825388) (lf 8486403093894271664182)) (node (node (lf 11215908654132681342992) (lf 828759099868315690) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15772475619) (lf 1117002667811340360) (lf 1026926274868314176)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080973869248577608) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 936857586492899398) (lf 12282405043) (lf 12282405043)) (lf 61029942616135) (lf 131950455947350)) (node (node (lf 3288473613) (lf 1117021358502264918) (lf 3288473613) (lf 3288473613)) (lf 1499311) (lf 974899) (lf 131948912214044)) (node (node (lf 17594132414484) (lf 6494019600652427411464) (lf 17594132414484) (lf 17594132414484)) (lf 57730333810761) (lf 3195179) (lf 8412616116499787612212)) (node (node (lf 101166882275464) (lf 7305793441184017317910) (lf 101166882275464) (lf 101166882275464)) (lf 48933972369429) (lf 837769595577647158) (lf 1080963973644025910))) (node (node (node (lf 1105927) (lf 1053952271081799752) (lf 1105927) (lf 1105927)) (node (lf 101167217918100) (lf 936856481612562500) (lf 101167217918100) (lf 101167217918100)) (lf 66528037642341) (lf 136348770959456)) (node (node (lf 1812127763) (lf 1117024657037197408) (lf 1812127763) (lf 1812127763)) (lf 13624713411) (lf 7986667575) (lf 1117019159478976540)) (node (node (lf 53330676293661) (lf 1071957875511640072) (lf 53330676293661) (lf 53330676293661)) (lf 13893198019) (lf 3342687) (lf 1080962874132348980)) (node (node (lf 24741897609229) (lf 7305658338692754096160) (lf 24741897609229) (lf 24741897609229)) (lf 53332287332425) (lf 102263910252602) (lf 8486403096093294919738))) (node (node (node (lf 106507) (lf 126450683002964) (lf 106507) (lf 106507)) (lf 12953526455) (lf 62129856929895) (lf 1026915279751708700)) (node (node (lf 12147925125) (lf 8190984947447971807240) (lf 12147925125) (lf 12147925125)) (lf 15369543875) (lf 1958111) (lf 9150485875051465343020)) (node (node (lf 55528894341157) (lf 7305604284502109274124) (lf 55528894341157) (lf 55528894341157)) (lf 6376005711) (lf 9328918556) (lf 8855274924974350483510)) (node (node (lf 7449468971) (lf 909828290805055524) (lf 7449468971) (lf 7449468971)) (lf 53332622901328) (lf 1116998270033264704) (lf 9150620990736868098106))) (node (node (node (lf 1187979) (lf 1117024657037197396) (lf 1187979) (lf 1187979)) (lf 3959832618) (lf 1974385) (lf 1080966172666970140)) (node (node (lf 14564139169) (lf 6272586614173472079880) (lf 14564139169) (lf 14564139169)) (lf 1646665) (lf 3244303) (lf 819754093999734836)) (node (node (lf 12282355879) (lf 6272586620770541846548) (lf 12282355879) (lf 12282355879)) (lf 12396716465226540187664) (lf 1035922481624170540) (lf 100061598613558)) (node (node (lf 16174686383) (lf 891813892698193962) (lf 16174686383) (lf 16174686383)) (lf 15772442787) (lf 9328836692) (lf 1026926274868330560)))) (node (node (node (node (lf 1409392645) (lf 1026930672914841672) (lf 1409392645) (lf 1409392645)) (node (lf 12550856883) (lf 936859785516154954) (lf 12550856883) (lf 12550856883)) (lf 4353927054535982596166) (lf 9060483162)) (node (node (lf 3288604689) (lf 1080990361923141722) (lf 3288604689) (lf 3288604689)) (lf 532528) (lf 64877763379250) (lf 126450683002908)) (node (node (lf 2214846491) (lf 8191120055436793167880) (lf 2214846491) (lf 2214846491)) (lf 114912455614661) (lf 3350935) (lf 98961818550324)) (node (node (lf 58826892337187) (lf 6272613645666841002010) (lf 58826892337187) (lf 58826892337187)) (lf 46734747664404) (lf 100064618528822) (lf 9150611981338590085174))) (node (node (node (lf 581639) (lf 8634103157169387765832) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 8191327255104513048646) (lf 1499191) (lf 1499191)) (lf 13282160193960349040712) (lf 1117018061242564708)) (node (node (lf 12013707411) (lf 9150639028225121796196) (lf 12013707411) (lf 12013707411)) (lf 14161600707) (lf 2023655) (lf 810742496564248620)) (node (node (lf 12953329823) (lf 7674737322161552801800) (lf 12953329823) (lf 12953329823)) (lf 1053955576127045770) (lf 3285391) (lf 1053941275965521972)) (node (node (lf 26391299260428) (lf 7305793446681575456800) (lf 26391299260428) (lf 26391299260428)) (lf 16711885001) (lf 1080966174479351866) (lf 102261024522298))) (node (node (node (lf 1155211) (lf 136347495645268) (lf 1155211) (lf 1155211)) (lf 16711622839) (lf 132507192090831) (lf 1035926877187244060)) (node (node (lf 84023517546408279781031942) (lf 7231790284410349322248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1026930679425286276) (lf 3227907) (lf 1116987273641623596)) (node (node (lf 125905692565667) (lf 7453223273088327909388) (lf 125905692565667) (lf 125905692565667)) (lf 14966989007) (lf 136348502523932) (lf 8412580088802280210486)) (node (node (lf 11745452199) (lf 7305676356389798494246) (lf 11745452199) (lf 11745452199)) (lf 6913040483) (lf 109960223260744) (lf 900825484630753344))) (node (node (node (lf 1302667) (lf 126450683084886) (lf 1302667) (lf 1302667)) (lf 12550824091) (lf 62129789796432) (lf 109956800512028)) (node (node (lf 972878684649324680) (lf 828750301493461000) (lf 972878684649324680) (lf 972878684649324680)) (lf 40136939708425) (lf 3211543) (lf 8855256909476329340980)) (node (node (lf 12416508069) (lf 891813891221798932) (lf 12416508069) (lf 12416508069)) (lf 16174948553) (lf 98961684070411) (lf 1080963973643927606)) (node (node (lf 106114751766673) (lf 891806191687614506) (lf 106114751766673) (lf 106114751766673)) (lf 57731139018789) (lf 9328918612) (lf 1116998268757999680))))))
set_option maxRecDepth 524288 in
private def p16170 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18ce201849309910b6e1f3840a85ab0b5416d80168c4301940318aa48b6b152c02f806303f205840e4459782c208f22a5c54b150e17142da85968b7310c426445b5896216e426583b30b69155e02a81988a97155c54385790a96085430486210c662c443264963896a0f8c24f463380ca018c22883dd07de127c25a86488c430e3431545a5964219322d0c1b912c515ce25d84d08acb12e4268454b8b46152c08285a10b49155e2b985a50aca15cc10a84b100ca018c2ab85ff0c420e340828b2d0c662c4c2284b2d842a09f22b9c573165a16722d0c1a30b412cb62b98a53076617da2b9c3b914a60ee426584af0b4115be0b3840c8acb159425884cb0ae60ecc2b74b2b8196267a594c4b109912c9e0b181c8964b017c0318201039525ee106822c92b7055c548495587c2100a4a8c06312aa2544088811312f525464aa805f00c62544087895a933f0ee4567497787960f1a13ec1a104f9255602f806300c225544cf811512ed2c8e10a8278964301940318aa8963f05840e64b1d83160aaa13cc10504f12c6e2fd83b90c412c66005807f01c52c5e1dc8a52962b0e341ce4b1387ba127a588c1a104ed05460a8815309512c3e06b823c850304ac1408108824f049c04842f386d60bca0e0c1d903822c360a581a8908f10ec21b8846908310c421a842d10812c2e1c683c6880b0f842024b07960e02440308282961307ac14f4b0780c607840484b05889a29a227bc03b09ed146628c80a8960706d4580c14701512bfe01a801695fb0fc426184a883ff07fc03781ca95cf0d8c5734afb87160eac1ce4af987be127a57bc3df08052bd60fc82aa95e709a411b4af182c208d2577c0bd02112bb616c840a95d70b241cd4ae985920e82573c2bd05dd2b96252841095c708641414ae182ce08e256fc20509152b761dc84ca95b7085c11c4ad9886e132256bc3af07392b561f4844a95a701541964ad1840a0aaa567c39d159b12542654acb89261002564c3ed07d6005a563c3af14a52b162338090958712bc265411b81a2046a560c1a708992afe1f4840c957b11742444abb841e09f255cc26104792ade25584ca823304dc08c4ab5871a0f22190c2b506420bb254ec0b1028504a609480b115392ace1f7844a95430fdc55042c183ba082a15fc2c1057e12a21aec35d05dd2ac623284d8955f085c11a4aad808604b40484aab87d2102a554c45d089d13ee04984fa954f04bc14d4a9f83ba04bc54f4aa587de114254bc53f05bd2a3e1b482f4928b0fa42284509951e04f227ec2b506d20bb227dc019009513ce107827689db085413c44df81ba13f427d40df874a037a09dc12f07a1047e15a82f4820f0dfc24840db816e047c27884ed09e6140428484df01b6041c09d823f04ea151614e829a8a8713c4273c4e70095150628c804a8a7f0aec15c84a88a770834115453980ae2a5a172c3191289013601c804c820f0164083406d80ae01b201fc03f05c901a602b8068866b017419a42e3807e0b8a06fc03b01bd037601d80dc81b700ec06d433380ba0cca035c05700d500062a080008a6f150429c44db8a86136a296c5430a59147e28f853a8a1b147c29b44df8a7e143226ec54509b9000626f800089bb137400044db89b60002537c06314dd29c60318a708647011c191417b808a05ea0d7c063035d06a603181a88357018c0d541ad80c606b2177c04705dd038e02180e280e7017c03940c980c20322085c061021504260308108821b018408642f1808e0bc2179c04705e5297e15e8a5e949701145254aa3896a127a550c3f5002d14a604e852885eb011c17a45098a86142227cc20f093d05ce01e817280eb13e403a4a9f81662a761af8090952b000454a84f0953707dc04845118a22138a025c039009514be2a2852e89ef01d427b80dc867f019419f4a99896e127a54bc01900d914662738518952b150426f401d8072007402544f5800201d427a84dc8a47150429141c589ce13c20d1c38f079a0f1a054c05b034500be02f80a9038a00ba549c20f0459029e21684c8805b0aac053802c814b083c13c4027814a009a548c20f045514562a18514951f142c273c54109cd14a601e801b009513be2a284ee805f00bc03945178a8a145a28ec03d0a39009e02f802700e514962a085288a3b051c0b945018a82140227bc5010a8213da270c4e10a3900b602f802c89fb150c27e45118a86149227ac54509e9140e281853f0a212a2e0318a8a8a2713842894a8d87c2111a545c1e1035900b601680729513059c5334a8789722a1613784d0822f041408b4a83819603f2540c1e9053d29fe1d984ca94fb0e2c1ce4a7b89660b841d34a79842e08da53bc137054129d602a832a94e70e0c2464a7183c206a2537c1df035529b61c5839a94d70a0c031814b03c206aa534c06506c60af419f4a6784c208d24a4ca6712920c0c4a04a67928a252c183893e80f701ec03e83d0928b0c5c180894485db011c1764a658a7e140a531c219046929860418089002d297e023836305d9297603c80850285296e25c84d294b30d7c1c34a5782ce104a191c35d06460bb2064c0c90215295652a8867075e220a52ac3b30772216a529c4b1099529462658a4f892e08aa526c21504ed292e0a781df02f51f861e6838f07891f763ee83b3076a1f823eec7dd077a1fd2524c1eb0375) (q (ReplayFast.packedGroup 6 0x145402d809512ba255c1408109137209d4581409581d6007c00e8047008a26dc29484e909c2074c04e8079000601cc0d882a103dd01d618d831513820d344df405b808e01144db852909ca13bc04e801b00b6270403a89bf062a271203ac047069a01ac4ae405b808e0c6c4e2401d80b601d400f831b003a03ac04d801b012a011c021899a80b7016c0238a1705ee0c4c5a5401d80b6007c075809b010a01e40238045000e000c08a810f014227ac4b789ad00e604240d8827501a600bc0e189d913fa00740a281d50a31034e0038085021209d4023804513d62814069852909c614541408b0113f90286075801f06362d0c05040d3808e001c0e981d5050227c2050c10f008e26c204ac1210851016e00f80eb0136006c0428047000e0d3c1a5810b12ae016c18a80a109e202544b940a18136027e00d84e680b7021c0428047008625b44cb89ab01b6025200fc041008e010c47680eb125603cc0698901024202d406e85010a16141427084ff05ee007c49f80a100ea04f408a805b11a501d61ea85de80b702840208047008623b409080b501ba14142708a65008a243c03c8037000601cc0d8805b1236027c0e1837506e6248c2a381d300e9016e0508041008e010c4768121016a0374280850b09fe145c022890f010a001c02d81d5028e13dc054837104ea04f4084810f11f9007e02080471202022403c838708ee09c400f802311a60d3449c427189de0104023804311da02d4022890f006e0254469834d12720d1404f893d12360abc089409f80f2000c03981b1008a011c020890f0386248c0e9809f03e1025608a80948227016c0a384dc812b025403540d3808e010406980f71281034e042807901a60edc1dd8113028609c431a40d38082011c06988d3008e01041a78351127e0c3449c41138082010c1d48a8281a70104023804311da02d45a188fd0246137c00f811301a503ce17b8041008e24ac0798313128103ce1d883b5167618d2075c2ff0612011c02080eb0c8624aa075c2ff01d6011c020850901e62382284c30905fe03ac284804105fa03cc46f4509808203cc47344298a12012a17fc543062a0bfc2868429008e262a286c3090a19182e0dc806c8a87011c18482ff141e03ac07989808a1b011c30b42ff8612011c30b80eb06120bfc18580f31309141e2868506885303cc075431983422932184c0eb05ee0c24189c27307810c26075862f008e0d2c1a38b4306260c244bf8a17142a26941e180ed0c3e0f544de431380822d0c1a3834b125e237449688fb078603b430f83d511fd0c265a18347069618bc02183051326287c4d383a50786182a075c31901d610a41a5804700820c244958313141d0c2618482fb125110a60758319008e01044988a1906960bfc50840eb8632010c020834b01d610a42a180fd04e22972214c047008223944c482ff130503ae18c8b43069e0d2c1b7862f00860104003800301d6036413582630a8610a447183a511de0bfc4cc48e38c1a15442e485db826e0f6a2a1c2f70bb62d342f94429808e01044a089c312e226bc04d85428633001c0018a130852011c471898d13120c644c3498d86120c144c648e3808e010447188e09427011c5098b5506120c145124b5594320c6450b431d96aa28c418e8a3296ab0c4c5aa4b5185fe0c2c1848a389697011c0208b5105ca2d6c5a5893e96b70c1c184894a96a32d6c5a88b4a96b7011c020894912992d661848b5186160c14522451d83aa14725a6c3b5075a181a5a5c04716a5284e0238041125624c4180892e934301145a6493b928224ec17e894c8c5f2d2c3174643926a0bf4494462f9426190c5a8830506162d644d0862e96a3190c59d863500822d6c317843516a225325adcb3b0c6a0bdc0448079008e010430683b5129a2cfc1c3894896b30b843064b55862a2902509c64314260dbc59d8635008e01042fe83bb168a2d52509c643167618d417b85fd07760f0417b8b3b0c6a011c5208a13086a18ba5abc49704592d463218b3b16a218d25aac94116a72d4c18c831b14812d4e51d831d14792d461da860c8a8704442a148e391ca0c0447146439676190c2ef83d6969f0f9c2064b4d8082064a5a3c55f026e17524d0c2f7011201e418489a11489284e0448079008e28ec4d0cb3f070d10a613380d8884b10a425084248c2f185c18a82ff1435185e507830b1425150e00c854300d5177e30b82f71676177c1e08b4692af255c4d0811312b9255e08a810f12ad2d1e18d8319008e290230bcb3b0c2e190e1de83b10c35185e2ef8041008e0bdc59d83c11281177e1ba8b470bbe0114023861705c2190c25f84d708512d2e17b8b4996760f025a3c5df06de135c2444b3f897e2cfa5a2c2f707812d0e0428007021523c61c6839a91972d0c465811311e12d0e08a810f1191290e023804112560c0c49a425d84ba15924a7c2010555096625e825909a1177e02380410bbe290c18d89428bbf0c14181894e8bb7177c1d583b70bb5177e2ef83ad0c192d060f48192967f011c022846108512cf60228043042e093259dc4b90a6309cc268452387ce109a1aac38b14f50b3e1aa8333059e148c29842ef86d60bba229c3ef08a50b1616284a896730ff42634b37820a0f1a59ac4b9099d2cce2308b31897e1362597c4ad098d2cb61668b1387c21002543c4950739) (ReplayFast.packedGroup 6 0x87400b4221844220721dbc6d70dda0edc36f481d8446005a3ffc81d0f0103063ee87e90fe60edc3ff40bf817e0304254481b90a20eec1d7881a90a321441da880c96e310b421b874696df1d3421c871c96db10bc4624b6b84c22b425a9cb53098d2da65ae82348a13115c2844b6787c200da4e0c38d1381239648088e496cb0ea452940a187e202825b1c15708050fce1f980168e3f2cec1d982cf0e3d1b661d983b90db12d8602a8b5f84b606525aec15b02ca005a5adc4c302f20fc4174842696b3294c56187849683090414f816f16812d5e1dc8a5111e20ffc2664b5588c22ccc2458a9f09112d4e249840296a3059411d4b4d88aa1122509c29114252d2e2308992968b081c1c2848e9533083454c4b4382ae05ca581c3e108912c061d58a6c91df0de4477426984d2159256bc2bf05e92a761708a409537059c1338a6284cb09942b2440f82ce103a542c457150707ac2404a7f94a61bfa4c4c36f07960f5a290c46506fa122226dc98912c50b4626d852105a129be1e58b3294cb132c24a839a94bb05a42094a1f877a218a50cc4b1095a1df240ec799076e1dca18ac77907761daa079c81d062a03cc50c481d94ba207450f4a5d90a621a41da880e94870bb42124a2f9586294c2cf4a1f90760eb44424a1990ba0ec440c4a1587c6115c2244719896212bc37b4715887a1c62113c715087a1d02112c225044e005a509c4cb0ebb12c4257875c942307640d54a0f811e0f42502c17f09a127c6261817907ce108a4d6c4af135927ae213842306d60bb208ac1eb0229120e0f58482917b0f9c207484b909610dc21e883e909722f421d884a93b312bc26449c5896e15021f9c4c307e612a237ac28303c206aa18bca530de90c4618b8311060e28ba1f6c3ed02ba10320afc3ed02be10324e1c2c9080921661d9885893830e3c42e49bf871a26f61c5887a87fb0ff424f49bb859a0e6a4dbc15714a126d61a184889363128c2528420935f127411749ad876a132a4d5c4b9099f0efc26749a7895a1bf20dfc3b90e79045615281bf022a08c24d2c8e510c1267e261824c903b0ebc1dd881c92db0f9c261896c933708140834999846208b424e8497073e0ffc264499794a61bf24cac2071535264e1bf8488931b0ebc395498b82ae08aa4c4c3970459261e1d78784858b055c29d42c385860b124c2c155169d1a461d98690930708344ae498183d2071a4bfc3b912e712b4265497192f61e624b7c42d165d25b60bc8426927f07f449f42e581a20b924aec155045525361ad83670919252e1b78490929301540c942e585ca0e7a471c8e3115925060688ace927f058c0e3469b875e1a6a49cc1fd039524c603381189253016402b811a8bfb04dc2fe4923886e10ec38d468d886e10ec346490f886e10e442645c7877a294a00dc01b0b8d24061d783b910f923fe21b8b2891df0e04048448586de1212476c1310541239e0f482a491cb0ecc42a48e387562232470c1790849237e0688a9291bb0ed442d48d3875e2202423c431165d190e1dc83bb107118be16c82da8c3f0e6c30bc2c90815182e05883868bfb0f341ec45df8772151e21b84cc8a872d5c264454187be00da29cc38d09c914b616c8428823b04dc08e452987be10ac200451981a20e341cf451783f20dca28ac3df041a2a8a079c3b3077a202a06dc0db01e5143e09b83d889eb0e2c27a450d833613ca285c4af14fd1426170841e8a0b03444cf44ff85b2104227bc3af158513d60688ad689d30edc1d5882089cf03444bd44e581a20e72271c37f05b20c9a24cc4990735138635d80d110ed137e068822c89bb0344118442982c6104a1eac16308190dce0b181ce86e309b40cb434f826e0cd61ba83da863b0dd424241df876221620a7c14f03be06ba18ac3b707720eac412431381a20e82184c1fb039d0bfe1ce82e5893a08b2167c3b907561cd2157c215054f0e2c4b14281885a01aa138c2af059d09ae010860a822700f408941ef96a20c720e9c42d108d05ce2158af68293024c29c414780aa0c9a09ec4bb15090486252842681fb10e4219843d117503de1f3842081b7036c4a440f381b6252c172894c81d71c5c40880d10d0d036e5ac8b5281a710ac21c8437109102a64218841107902861f98016813f053c537409d84d6134204dc3f50676112a04ac14902f502160d381c680eb016405b812309e901ae25684c88097012c2fe83b30be5012e1dc83af0c1900de106849e803f143c0b9401b96762d1400d401d872612a200dc0eb0196010c02080fd00360a9c52e401b8082006c00e8a43125d0076020801b003a0d2c321401b803a011c182830b0036024c30b8a27069a25aa00dc0eb0036012c00e830b060a03ac00d8087008e011402180370012138c272852d09de185c4f38995144e02d41a0834d144625ac1ac82b3066a01b40898443036206ac4fd401d808e007c00e8617003e011c00e8a1b06360d2c50b401d80d6007400f804716a602141538a9c80d703dc00e405b83d60a9200ec01f01d6011c00e89bd00b626ec035804700ea2712035c047003625740498095013613c4035409b808e2574049809e812b011c4ae801b12ae001c042810904ea011c14089b9012a06dc0c489b4812b011402389b7028e075404985410151016e0758047003a01144db801f010a001c29481d309c6))) (q (ReplayFast.packedGroup 6 0x15e43248bad0c9a018c0be818b036e109e0d082910b890dce12e8649010201dc105865102c610cc20982d90be106e60318061043e0a0a07cc9dd083627da07ac0ef12da00fa077c03f01de03d45a7817d09ad03d607c80f5078506de48d841b121503d659d80ef036e10740dc818901ea16b432485950bae12d4183c20d168106e607780f5010200340bd85650c92243420d892a836f0f3c07740f9807e020403f805f00c6018428b83d5094a0a0c14d40f5831a07a41e78565053e175a077c03f036e0dcc0dc81cb083a2cec040800d02f616b42ca85791306017c0318061129206442f880f901de03d44b083070ac2255c4a941cb80be018c0e54373807e06dc0dc841d010200340bd819302aa2cec22c85ac8373017c1b983c2836f00fc0db84d7087206e41e182890bae15a42b2817f036906e61f38181081906de01f83e7097e10842138461087206dc0c385650ca22c242bc41b7807e020403f829d07ce12fc210846108720a6c20e84ef0a0106d602f8063037206d446681b311a106d60da81b71209140602f80630b5a1654328857903d6245c46881b70a7513be1f384bb084e28145a744d787ce12fc21344598a76165221cc05f00c62c9a199c9e30836281a01fc333007d0f3e14481f90a950f0e040807f079d0cce1e1863f0666192402a85f1087219442308425030a122a1e7c54b05350486251812087872cd407c8564874b06042d04333885e01542f841d78c7e10ac328842f0be2025e1bf8b99091100fe01f8291007e025c280806303ae106c20b825d0c7e1714217842b0be21944590864d06660e9406f890a874b017c03181a1127215e206fc23f00ca018c48e892106b2092426b88eb123e02dc09183a507860f3c28380de8667018c03088f703422eac2bc41d784ba192201fc0970a020204006817b00ca018c199851312162444277891506b20acc20b81d708b218e4320853d155214943228439007d0cce199851388362cec3244333801601fc040800d02f60ccc07188e886670204006817b0666135c489433380c223d4091806512220acc1ac83a507860f3c29a852f066513be48584451229111e0318918812f0db404b85650c9a01940318919125a111c2228936888f025c032892d00c223ec2b284d7117618aa20ec06300c22b8a04bc27306da140431f864d07c2107422a84610ca210e4223836d0c9a107426b862b082a017c1ac82b3007e149c29584ef0a26188428e88c90786235c489817f0306241c04b89249193017c03088f5119205fc0c188f3012e23e2310c06300c2188447b441d80be018c212817f030607242bc841d119611140dcc8cf120606e448b48cb91b2249c0dc8908883b019402f806311aa107448e436d897e0fbc1b646218c5601fc03b805f0016001403086370ac204142e2828912ca175c0a18219026e232c06c88da8a0301940318061127a246c47e8baf167618843268445128e135c280862a975f2ebc59d863f085e10ac2f8865117620dfc1934bb185920dfc304832b075223c43154baf8c9209cc4954bad80c601944a241c582c2071a0a4c1c50291144624d822a835b14440d64bab83fa041a0b7c16f03252ea65948764974f03443474ba58d5a03444344ba390de21dc2158872974305545484b9f886210dc435446790da10b443841f783ee119c2454b9d870a12425cdc3ef08d211324c0ca4d053e066c4c04b9988aa2c0a524c1a114912e5e05f8016972b05e45c9c46907de12fc2114b9182ae18ca1b6c46908410d961b68365156514262198508971f10dc3574b53877223c24b3c3ef12cd25f61288aae809b024c026497983c606ba12bc25702f206424a9c95312fa04444bc49438c7e15e40ab859481bb02dc06e493382a206a245dc3c3126514064a183c312790e462578766806b102401a42bd914e21ac1dc88ba82270d8c15e82f4803f044c00f40b58a0200041c880b4806b00d40b642bb84ce0aea4a6c81d002e035411b425584aa12f4268469b886e2d4a15dc16707da295c2068239057600cc06a801688bf253422f844a8d271a6c349424f849e29e25bec24f155d257e1f08b7d080513f601a82b6883b066c0db895e85c7107420c8a1a835b0d6415982e282a70c7c27e4125835a06a40a9844a81bf049406f4b8d87d211325c5ca8109192e2622e848a970f11742264b85808a01040ca4b8382da064a5c0c3ef158118d659d85d48b93142c2e441a3820a068a306c26d0201012e3068b3b0c6a012c5614b7f842a09025becb0302aa066c0e34afd88ba2b52135c2010915025e04b826a958b0fc41764a5d82c62d3a4f9c0e3043a08da4f7c465158924ee147828d012115be1f3856e83df07bc49d49d581c20932231c1f708c6123a4e9c2dd14b91ffe2618426862b0c543ff49d1842e2bf24e7c38b0e69259e22d844c92cb0184031828292bf257c4e981b5139d16864f785a113950ade03282b692c325844f98967036e27524b0c961036606e44b2496192c206d44e841d983b206a25bdc219046d06ee0d081ba96ef068455d42b7856e005a5bacb750f660eec3df4b7587722dda05ac0b501b91dae5ba86c0862b0c541de876a937b27044de885e8ed71d943b583b90ee52de61078b1096ef0ef43d640c5849a03142544b758e0e06843a54b7386060c6c4954851881a129411a481d8436) (q (ReplayFast.packedGroup 6 0x95401c8061036e019402f801f0b020dfc1a982c9049229b42c2401f833a26da002c005001a00fc12a816d0072002c03081b7087610b4032806302a615ac2bd8967058a055c2f5859b045608c4202825b02f2084410980231392272c4eb81d50662007a12ac255083a00e403081b7085a095c5a585bc812f068404b425780c200e40058b21036e10b412b855d0c82041430a8b33071e25da12bc039007e06dc216806104ae115458181a108c215da12bc0611326095620e8039007e06dc21d80610106003c03181530ad616c44b385eb03422c0c52684550b3605e4521403f807e01820dbc061007e001400681b702da163412a85cd0072095c02a82b30b4e12c418342b384b62a040cc42578072179c4d6861084ab06dc0308039000a0034592826d040a05b40cc805502a6179c12b85a70b8e18b20dbc061001610742dd81b50aea15640828b210c76068413d4093810201dc0ca8093032d0186030803904aa10dc0db84f70c21095601c861909ee18120dec039037303444cc419f92ba2d3a0c6c179032d01865d6803900c2192c12a843d037901860318061033e06e42f682d9031a102c2df84a5050506e6302800b007210d41dd864511e20f9c30b418d833e00e40058605071a18bc16c864514ae12b41f184f90319067e0cf800b007210f421882b306360ccc20e8965031a129420582d9037217a2199c5b10c5e16f218dc039087a10c418d8155034206ec23d844909362c4218dc413169e0b642f442b3807210c421e82b30aed06e61f381b90c5e102c2ec82c90a310ace317856a853b15dc2ad858f0b7a04145bb419f8a5a067a12ac0390c9610c4320419f8072067c2f6843114ba17a20cfc039086a10f452e864482ff094c56d400b86360acc065817f0016107401c8063053a188c21682550c4a00fc4b3819e86372c6c01c42b38072019402f817f0bf60a74311843b0bba0dfc5748352853b002c01c80df0bba10d42b78624849309242c041538072054c2f384350c7103d60bc8194801703d4005800501b106760ce83af0772183a0cec5f7076617fa07ac0f5007216240bf8b1b04aa188c06f85dd086a18940ce8b4e84ab00e403f8077087617744cd8142833b0554528417f807205fc314843d08621774317862481eb00e42c4855512a206740bf8629175a10c431283e707aa15c407a82550522168a12ac97b01a217ea0cec039033a188c21d842d0bba2d2c312419d8b1215540ce85fa84930ebc2c241d783fa10e20cec0d1033906f631785ea837318bc2a641b78072181421b8600836b017c0318b1e833f15542b880f512a1037e1bf80de833b08b424e820f041a08c40aa841305920e7c2d982910b39063601c8591086e10f4218858d0af618bc2c7417f807218a421b862282a700e421d842d0bd100e601c862b00721824032805f02a60d4c16480390c6e2c0430e4153807218dc1b7861d075603be1e683d681bf019402f82d906a5012616d8153091100e601c8083001e0bd401c8083001e0124176409382c2082a024c4bb099d00fe0fe81ca807300e40bf8255007e037c0bf403f807205fc128821715e203bc20e806500c609542e286490af200fc31f842b0ca22aa432681a103ad00fe01f803901de05fc14e82550c6e10742e28251042e2bc42bc804900fe01dc03183fb175a059c3268199034207a41b98561028606f423b813701260c2c4dc417f8072061c0bf82690bad061e20e85b482ff020401c841d00fe1512077c03904d203ba07cc06500c6114a077c03f009200e4077841d00be018c58f83c281df10742e28251042e05e457887ff032e06542bc83ef03d205540dd864c80732cec077803901bf0a2c2eb407587c60684224403981de2cec2ca805f00c600e403a81b903fa03e42e2407581de00fc0248005001a01d426181790a4605b45af4075807e2cec2bc803908ee03bc0318649030e0fec5d6807502fe19340f482910b8a068406f81bd090e024c185831b13f9061e59d8039000a003431f894302da169459d857901de018c14885c50342273420b8b0282ff2cec2bc80ef07f62eb4326807503d2060c213803908ee00fc03181bd01260c2c4fb409380321104026851f09d501d659d8649175a19341f1803901de0a442e281a1169a122a01cc29d01de00fc59d80390092020c040807700ca017c03180610ca205fc2bc820b03d6061c324842b0c7e2eb4326847508ae282450389f5134625a41998359056606740cf8093003201d41248990830f001400684c302f2148c5c1417f967603bc0dc85c50b2a017c031829f152207a40aa81c881f32e840e440ef967603bc2eb863714ee1582077c26d01de0aa40e582890a9503be1e782aa807f03bc12e803e81eb16dc0d0862681bf063420c841713bd00fe01f80df087203d40778bad00c61934324857902fe061c2e281a104b603e20c3c29101dd05fe01f80df087215e45d6864d01de0a442e281a1030e06d40bf8446830f017c0318187074906360c68a0081bf03d4077803f175a020c040806301be0964142820503f2193432485c508ea19442bc81a108ae24845008185031b106c4f040df81ea03bc01f8bad00c6018412e864d0c920dcc0fe857908b2103425282830b8a068406f8185031a03e206fc06300c206dc47b891b082e037a22cc03f01de097407a837303fa) (ReplayFast.packedGroup 6 0xee441a816d020a1a121dfc01b06922bdc0aa8281109e1fa408dc11b06e313041c684d907962cdc347411b88aa2a0c24086d703d2073c34780670492041408d871c869713641e58b370d010d261c68349069629340cd8b29173621221a5c76f084e11a419783c507962cc21a4c38d07be0d2410a8aa286931dcc256816b898e0ebc3b3401b8f721eec00d85468243048426340db9052036c41e8427065e0e340b583c481b7210c42080da866b0854258849e83ab000c22e848917122c8454f81d4865707f45c4432984de210a142c00309822a7c26c426f875e207a117c597033203a4155416d961605ae1e5800682430ebc3d740db895a207c42183af098d02260018aa0810f1d9c388868109ce202a03ccba71031012e06a8044808f11a45c0404580062da2021c46906da297c559404196661eda01ac45d15bd006e3d783af0f59001e2348b308007001c001826f0aca000a004c3e30a11000e01a800704da011402081950006059c2c981550012032c11783cf041a170c14285aa8013006c003826d0082010c15480fa800700d400d8007040a193c0fc826d008a01040ca8155008e000c004863d02da021c1d4804b0bde01e4303838b073a032c0b982370242191a025c00704da010c020804b01f6032c1a486068097006c00382050c9e04c419a804a810f001c01a8041003608140448047010e17bc05980da810f011c020832b06960ca201ac0350036001c02180410552183203ac16b10a100d61d48007051628ba00dc007008a01041b84007800e096c00d815500ea00d400382670a7615f200dc01b1502268203cc3bf0c3501d601a80750aa2001c13384e70b0501d603a8ac7006901d601a80750abe001c13384e70b2501d61398006806b167c025800704e6142c2d54007800e00d4025850b0be500d600385650c0d001e2b2804b0036001c5a382a0800f012c01a83b9000e01d459e84ab15b901d65618582800f006c00380410086032c47680fa806b135c56e40078aca00d41148043000d00d61d48acf0c362bec025401b8036174c01a85cf09d6021c03c80450082138c0cb81550416058c0b985ca806b006c2e984eb010e01e40238045008601040908197041629742e585650baa23fc4cf85988037138c0aa801b00ea173c2718045008e109422d85d109d6010401a819702ce121c2e589c3064d00d600d80750b9e138c31a8045008e10942758041032e121c0fe832b064e00d41d487ff14a61662271c4eb170901d631a8075085a172c00d80470082138a03ac4eb00ea011c02282e280eb011402084eb032e07f42b384ef0b321154148845d0b5e01d42e844ef803618d42758047008a01040cb848716ca0caa275c04b0b9209cc2ea44d7895e12c42cf420384da080a269c83f16221b42267c44b08a2078c499414d83c2053225ec32f058d11ee0aa833e88f31b6437083af0db511d645481a10f9d116623c847d1419111e42588bf121e231a1dbc3c101e628a217ec447076d002e17e800a88a728e452082f91489015e02b805d12b10f1e2658495078e143c12a43f785d226c21b3c3af108d049e0938367158109fe52a88b711320eac43b41a587ee06942264039825609fc01c444787760ee4367403d807600f44c74029808200a45cb42e3945a0b8c4f34441948e11ec50540b381660e1a1e9c4a3094a108a1b2c36507a10ec61d8838f079a29ea0f3c37503cd045e1c6810516160e741e9811688730b64555442788d22aca1f9c2d903ad0f960b181fd082612441a681ce81b3017c0e440078006001c02080d8853b11b455942778de61994068875081b3036407f425f815228a20dec7c308621f020a8c92316dd053625184a70379043634686b081bb13b413b80dd0a061472061c0c301c5034e25284a3094e05440a789790845031e063810c816302c4069404d84be0a7201ac14d0069006600c804c818b088c0624123967e2d52030c061032d037609180dc865b0cc4599428396760a0c3a542d187be0f9416842838e7e142c398426b84d60fcc141411f865a047c19540d386c2034a1f9c36115a202c406943cf841e08ba1d2c1e502f50dce08783d884070504101436b8d8a097437343598a22100a1a4c2cd0741080e10182aa81df0ec4077433f85b2104a199c2bf05d90cc60f28aa6806700cc54b431b867e0d4a03fc07700fe050a183c21713a20fca05ec0bd02150bc615f82f081fb11441a481cc815302a407e8307087610d445c430781fa23041fd80fd16d90ace0d381cc853b0efc25e84d2850708042484257903a08ea129c21704a6035c11c4255895e21e2124c16112f9079e22b843308fd074e106895d157d049e0d3845081a7079c09340a98152074c069884e83e3086411d41d187660ee43f541b383a206ca0ebc3e90821075626c84a1089506f60a881ae825b0dac17a40e3825a038a0dbc53f15fd06ce0d981f082a702444f78ab106be1232084c207092202bc0cc40df83fa0712030c095033101263f9867d01a21c3201fc12b050500e6063810880170c3c51d400580c2001406f8061000a00e400580230bc217a44bf85d8801700e421a8061000a075c5d6800b004619043188603077a23c452982c90b52295c148829c80470f9c2308b33097e0124210401f840a0662002c1b7007e0954002856d0ac606f42a44005800a)))) (q (q (ReplayFast.packedGroup 6 0x1414399432980a610dc262827f15850c1e3a0850b0e650bf60bc8005009f013c0ca42d580a610dc261817904b60b440028b5b00aa0654094866102aa0a44548867684fb130c0bc825b05a2094c13e42d18446275215dc3cb074d014e148805305fa1a9a029c053057622ac21888a685770b44029c05302d70aec4554053887a006c0bc84c316b6014c3e782d50e76085c12883070499014e1458a770a161fda027c32916b605e4261804f00a605ac126829715590ca6175847311c10c1e002805504a605d4070801682eb05d40ad819484a7059412942fd8a161a7216aca9102aa2d82168c2bb0862142c44342bb8a16222a15bcb110dad09be1378810850311ac2368090819b03345994209841229ca13cc20f04f107ee599812f06c9036e09b85db08fa0a92066c12f141e0a6a060c1f303f60242058c405088d006e00d828901820ea459a80b11022033440c85d90502048c40940c19676006c058881914a60a443b240b1967602c400d87e90182284a058cb3b01b5000e00180b08563000c4ca42578006095a050c003014109f60018306836f000c0db427b800613f20a9c00302a509ae0018ac884ab000c49d423b80060aea117c0031299089600189ee8443000c15b4201800620720b5c0030441052e00188ee8253000c5ae41218006089208dc00305a904660018b06821b000c09440eb80062a7a048c0030121005e001801681b703cc00d80eb01e6043407980db003503ae41280db89ee294c1488766819b033459d80da819b2cec06640cf8432099c57840cd81e6033c06680eb0fd20436347883b0bfa20c2075c4f70199033e07987e3103e20cc34385fd105103364128547104501e6148877280cf2b0c4114041842e0cca00dcb3b003620343d6880f0cfe068c405401b81e6019c090801b00ce01040b580cd00f2006c033804102d603341c680eb019e04641c682150962131c1fe88f0819f19544ad865c819b0a2c06686d70d1e1dcc08282150236000c131828b0a96117404d81d514ce08dc06b80d5129a02240a58b86819b0a2c066810d019d0756252821b02a329c45c3410d871a05b4086411984d62cdc22e83cb12de0542067c38d051623c4333833509622ce2066c6871066179c145876d096208542f285e3071a045c478849f019e033415882d1023101e642186d700f21c72075c0eb162904864188a53024105ae3dd828b02d50106033801b04aa03cc020880d0f5a204440c867f159a09aa020c01b00ce03cc100804103aa20a4418882712de20ac2308b33131212320eac1d50d1e08ec29c871c83ab08bc0ea426b851604320eac32903a909560018b2504021174246838306f624ea117c38d051605b4086822e8477098c0dd410d966e0f2c4b78b330ede0434422422f8cce043434541d590861a1c0dd826312821c5a0ddc003164a09aa020c01b00ce1ec43dd8b750f760e343d986750f6a01041ce813101a2253c131870280cf006c03387ad0fb619fc079880d020a20644b983c714de204a0a8cb3309b213043b74119824620f2033c15100ce006a06ec1e1035d019e06e806710621f7c4138683077204dc1ec83cb12de2ccc415406781e60e340dd87e90d1e20ec08285db11e20dbc16483c900ce04620ddc1bb0cf6041458583cb166625bc3f241bb871a23c4164896f03760dbc0ea8b370bb60f2c599883483ab1a143448a6f07ad06ee0dd8105166e0f241e5832f16660d4c498883483771a242308b8a82db11744da81d481bb20a44198687020a0374585415180361ed43dd81510f5105ae529874e82a32dd43d98675026e01061ec83cb12de010206ec3cd103d006e59d801a8087055c1ac401b8036010c40b8819102210dc40c828b1751010e00d80dd008620c43dd828b05fa1dca08dc27d1099010e054811b008610dc1458771086e190c529404380861c5c10784df0d0d010e145876d042a054402184d282a309840fc8161045d046e3da84370f71037606e811b02a101e60ab8079079d0546418868f1076041458583cd1049046e08d801a82430a2c3b4411b85162ca41c8816a821b0f8419a40dd8f76048425787ae8037006c06dc8171022206421b84c9095e202a00dc0db003620a44178831105a10dc594876906e22554389815501b9019e033832f06a5037610b823b1656209a00dc01b01b60e340b6811b088e02a41a483e101ba213c17e877302f2043436b81eb034206ec224815507fe055c22a839f0e3a0f4c0658251047104361c6824902a22a441ff8079073d03760548415086e03743b8825502a2092436a81a104f60414086425596ae20e208dc0db003605b412a884f109a25540aa87e905fa046c3b942fd89da0414347425582da09543f387dd0a8d095622d801b01b605b412a82fd09820e342a383af06950bf61b88455150612040f482fd0506257c35e437186e20efe56584c885fb115424081e90a8e0efc4aa8b0302aa066c0e382fc877f09243694255965209521b8c5430732151a12ac3150a8d05b642183291586207a06ec21509622dfc27b80dd0485006e00d87b481b7036c0b6882f106210dc1b885df04a90dc640d84c682db036c00d816d01520db45c983ef084e11a45828179033629343b884370ee50d263f384370fd105b606d801b06920efc0b6884908d20dc20b6c16d08b7190c266416d8a8e) (q (ReplayFast.packedGroup 6 0x12c40df84ca82572c5c37d40db869210dc21880db010e131415d812b0962132c1d482bd05b22b4a095c2bb069210c4029812b02ed0aee043862f0695091612282bb0ef109161dc838282df1ad421686b082d705bc12240db821205ac06d83a7037e10c418b40db82d6021c1c0837906de001406d836908621cf432f85db04aa1c2a1b4c10900a629fa0b5c08700a613141cf83a706d210c421b82bd067e05540b543698212021c029838d08f60da21d3c087021218bc185439f81b605de043805302ee10c421b8a5302d611ec3cd41778212021c0298177071a294c2168155067e1e7206dc08706f20e0431780db000a09521c2c71f070a1c821c1c3b30ee90d26084805306920e0c37f43498212014c1a48a5514a50e46029879d085a1e820b5c53b0cda1df4095816a871b0e3434b86ab162e19c21c6c53b0f2e1dfc1dc816a870b0ee44c643838e4e2c5c3a043498f2e0d243bf436982120c2a1a5c10906160da421b805306950df61af836109b10d2e529834a86d3042418583328207040c216835686cb261c3bd435790da0ebc445434b8f221dec37d85050cd50c5e3a083b90e4d036e0298317086e132c25887910ebe036c33543178212014c26584b1062e1bfc3cb83498a0a19c2199c10900a60cb62658323895e12c43c5410391220ecc45840bb820602ec080431b841a1d5a18bc0530efe10dc3bd430b94aa10dc15c42fd896212b43cd42eb8772216215dc3af0f0504260438109022714841bf833f05b22bb4083802f07d60c6a084c10905760ae421683490226218a15dc10900a6088c26542b992022692151c4b1134d088e256822283cb1a9c430879109ce1cea0dfc1bf0e4904ae3c983b90ef902561028199032e079404a4039807204ac577823685372ccc0978461097e0cb414d8423084a077423183f10646065a142c6f90a161bda0b4c2eb07a1025e1bf835314d2051a043c169012e021c00d423b81be05840fe8a4b04ce0642111c4af09621e1a0dec167081a129411d4087810e05a404bc00513a60fb415d821d0475021e043843b086a025a0b4c169036f1314079417794a61e820b4c16914a6021c02989730edd05a60438435066610d4043805302d2265c21a808700a6294c3be8a5114ca0554164841282d310d421d805314a61e6a0aecb73125e0c2c50b408782ba15bc043817700a61d94387898302d105de0848087087a014c3bf88dd14a5021e043815d02ce05a65a7815c810f05740b4805302ee0ebc043416982d2014c084843d077629fa0b4c3bb02ba05a45284177862e05dc0b4c15502d105de529866702d703444d784e482d322f41648a6482bb006c21e843b02d60426002812281a70ed41dd8854818b0584067826701be034c11a407d94a61e72029c053098a001403e83e9157e2aac1ea83ed07d2130406280bf04b60384168818101fe0b641e040c587d206da03ec05304f6096c06284c100a6042402a828502aa058c0b4815d05720a2c151822301c20a4403e82c9081202fc25480ff07120ea45288283073606f435f872714921c2203ec2a30446130412d829905a205dc02980c502120a140b4816300aa01f2096c12d151e136203ec00500f90a8e029828502d200141b2800505450ae6260800506ae0b440be832909210a16084833f00a504260628053098a0f040798109050a055452882b8850b014c06284c50782042420982c906d1042612d84c1000a0a14084816905fa09ac07082d102fa0604248800302010bf6084816907da096c26082bb04460d2a084c28508ca0a5c12d800502120ad614c8090818b001402982fd07ce13040bc825b018a0d9429182b508150bf602984c102f222f41bb825b05f90dde1f38523056a27aa142c00509120a142454371840e2e7215cc2b908621c5215cc71b086a1d1a13dc253000a059c0bf840d01aa09aa03ec14b00f9044e1d7887e80fb0c9c0898ad706a601f4039421f82ce25f20dbc36504f606dc15c821f099d0da61b48431087a20d44158b5310250da61b4882f10722d4c40b4369886a22c4438889f077a23c21b2c16902ba005a1acc4a105a209aa1abc005023609ac205434d8f7a0ecc3df41d183a21fd41d787ec869703841268181017e03fa199c3bb143d0c3e1a6848e8577001400b82a384d606e616b840a82870e0c1bd8090825301f40468142812f025c41e40a38736215a04bc9ad110d014e04b84c100a604a405188a70d4e218421a84ad00360d6445483e310fa240427a838b0e760924374829108ea112422a841705761362051c0a3095a025c47284ca8147025c1458053025211dc26288010d5e21ac15e8137037210fc29b853307b20f6c15180a306ae0dda0dcc88707160f6c187839a812f04a421683330d52218c216812900a610ec00d8359115e06e439e82490dd60a4404b87d086670ccc0948053085a10ec00d834b0d2a13dc34f4359800a11741948488869704dc473810686930ecc19ac3b910ad0cce1458129085a1fc41dc8ac30ff10ca614c829706fa0e1404842ed852e024216ac42508460da4562412980a605e4261800508c22ccc14c8297084610941f8836905da2d14048405380a610b421b81291122142c458412980a610ec00d82d5098600140bc8b5b04b6015416881950252014c21b832911061d0427a88668653014c21b832910b6) (ReplayFast.packedGroup 6 0x1144019844a805b15e40d085c480070a2c001401f937e0e72001c1bf030e0b64001820304c200b40b0807305a60234251823704aa023c00f408d84aa0df419b8352805b000c53384a7094a0954173802c803f023419b801e815b129401a8200813f101454682c909790276508809f032d007e169801e8083067430486370756187201ac33b08a1007e0a5801f06a500b61698337058d00ae0d0867880532b9c1778ad4804f297c1798ad4803f00bc0164003806a0984001823d046a129400f84a316fa03a40568187043600a4013833d04a9009e0138261000608d4252801f0946298c25384ce804f0984001823d006a03a457a4003806a05840138167003e000c00d401380ca0cec16c40038006059c0fa809d0152098407983c100a205840ad802b017203b416f801307ea01040f081a905aa2dea076ca4514720d4c17c8a5f148102e61c3808306c2026c16c409d84c201440b0815b030200ac127818705b20fbc19d809b053a11441408287035100e601c84190836287201cc9e5082e27a201ac03504c200e40cc40418442114201ac01f006a056c0df8261003e00e40cb809d078203cc02081b7030e050409f82d9074a0a0404d404184c2056c04e8167031a010204ec259027a097a01cc2a90071010605482ba807309845a4824c8067078c0d44031889a113c0328088803f00e4131801f03be000e131818b05aa0aac0288a79027e061c0018225091d000e0018ade803f098c01c801f0072027406a8263006208cc5448b6b040a056c076819714b603cc05c825f0496010401981ef003502e61318205031a043204ec263046e128c04e80b9027e0f040bd40b984c602e20efc23d01d22b420bdca79060900e60bd81f504c600e40ef83c100a20c2c5be8a67047a061c07482ab030a0adc1578a29118e213421988c283eb098c52d84d101e2128c579417b84c200e40ef8b3b06162df4533823d0332065410d80cb03ea05ec0498308861700e40ef8b3b0782059c22382ba86130c2444b430593e603fa126c28b01c5039e073824c8577098451442b784c6021c26283b6836f098c15d403984c60adc5578039010e131407981b685770f0407142b782ce00e40aa8263010e0adc514895501010ade01c84c507810abe05083d2849f093c10b84c301ca0932132c3e308ae107a056c0ad0555010610b8041057e298205cc237017203ea12fc3a5032d05760ae8935144e0c1450d412583421b7a059c6b300eb1f543cf8b23113900e61328125078203cc13182890166289403a86ad0fa600e44d48105113501d6145828904c6097c1ba801b0f761dcc10a8075056d02ce15d80b284bf0a241e080f304c61aec3ec803913520414452412584c60f04079825f05120a2c0928a25055e20ec4598885001222da157c30b06ea1eec412881910920abc3b9412584c602cc03a808f06b60d840928a21145611144fc430b918a1e9c44c8877055e1f62059c0b30c160aaa184ca7d10e9077e0ef8821102a0eac41b41df83be13a41d6888083bf077c43242d581d22c7215ec2cd0932100214dc4bb013909be54384c6809f05e402742519666118416a424782ce2b9408d41f3862e07ca105c223099107ce12282bc83b7018c02f81cc8237099c57040d390b60ed440b408181a609ba03bc16704ce015408d819900ea01dc040820a837312bc08441b7812605320c7c167067d05fe0ed817a82eb0b844ff414d8446131a025c21900950326128817481870fac0dc405780b2015a05cc247018502d605c80b4801312cc00440c58d260ee43484093810e024c124826702c20534062859701ae06d416c80cb14ba05fc06480550aae0ba416981e9090a0c9a0a6c26715e2033c0b081f9029a071a064c0870036063c0438333019106be03783088217073c0e681f3035d024e2b78092814311cc12a40938216130c12881790126021c12982d108c22ccc21182d507ba028402a819502aa067426384af08061842085c093021604360c38205021a2daa085c267036e107410c810a836f024c133829a831f13145948314821b1184599828d021a123a019c03316a22a5a049c093031e0a440438a55098e125c25786e50f962c4444a418f812605fe19181088193131c24a84b1073a1dfa049c0c9042e12fc128817905220934049801b036e0944043830b098e055424a84af02fe032c072839d031e214c0f4831c8617021c34d84c7092e12bc3e486e316222222064c4bf0616107410c829504ce012c53183f114d603242544333810e131c258833306922cb43bc875b069e19a21a4c7950cde0d3c3b043338f2219ac1a7875e81270ccc261825102f22d6c145805504a60b440ba8093002d0cce199830a82330a5414981188667086420e82670217012c009821914c629ac14a810a85b3099c10082d8862f021c594430b810e132424b84af09621b143c48b110ea50af604384cc8213021c26440db88b21102043c053057a10c406d80870efa13dc3c34087810e18bc06d82bd086e014c3c283651585036e0848a5301b60c2a16cc22f0022011206dc005010e036c08dc1670236099c11a411b894a086c10e811b081d0406401842d1009038e08080bb01c5012e133804b16f50af60848a5506650aee1af8361166106fe0b280d7157105be0b78431171d036e1a4843100a6036c15d81778dfa))) (q (q (ReplayFast.packedGroup 6 0x1b9c1d586ec8027004c3c0402f91c621ba009c0130f19007600e878d09661e8a00ec4b5096e224a00bc8d310c9005644b88b5075621d2009c3ab0f31004622e8aa908961284022400d8d5a1a641d586a080172aac04340038016000c10c841d04ce033c0258b7b002a040405e400380160a6c0068267001612fc001817905a2004c06580a3002e0074008827d01e62d6c1c940138006099c53c400384ce00340018597019601da001c003001a002c0668267005e004c05980fb00ee032c03a805b011e08f40aa806900aa01f403f820080fb129425383f705a60ba422a8327013e0dbc3788483101101a600d82cd0161016e00680770196099c11b402f8016000c0bf40138ade002e134800b0522004c11d800b0026086420e802f00b602f400a804a80b7086420e8b7b03e2056c0c4808b03ee00f60a18490805f05b4009c00b019e002c10c8267046a055411b80cb001a004c0018099075203cc13f805500e605cc07188070dde04c402d40139536002a008c01f00d1002e13380110016058457880df03fa129410d80dd0026073a005c267002200bc260803d042e0a5c006808d01aa035c4be815b027a01f414c800b020e0dfc0be80e714e9002e54b801b0782002c0548143000a0af4304408d84ce004401784c1042e00340c782f100fa0f040de827b0c3a192454e85f0807b099c53c802f815a000c0088267001a050401e80fb016e041c02a807f011a056c0b2802f012e0b4c11740b7801a26fc05980f31376006a054c0b90fa9004613380110b2e032c12480a8802f1874304804114f9004600b84c1001a02fc06580d50022031c0aa80b7013202e405d817304fd031e4be80168023003412982170006059c13d801107d209ac32685790c92175c54286508023004420840bf84ce29e400b40bb8d6e224c45081a3116502e6359889d111a068c45640b78fae1f540b987d8802f005c056c0cb0153003403bc01d00ee028e34c86a115f61ab203bc06900ee045c08284ed0f3101de43d8afb113501a642e885f034621a200ec7c50f9a2bec3e94017801a005c03b815500ea01a400e80a280eb1aec3ec87a71646229200ec17300ea0072051c06901462bdc359407784ce01da051c06915ee01d203bc23904360e94001808d032201441604017802e032c0018077001a03cc00f81250fe61a64434834f1031005e08d82470436087416b82dd002d011654581e10089026600f887310de05cc43b409390ba21cc1708818808b11740224073911a21bc57d88ac80d31f5c35b88a116461e8a02bc89310e60eac459403d8b2e075406982388043114422584711619007635b842b0d65005e1e1801680271174246834508950036006824902c207cc0da801308d2007411a85970136035c100401d801a09240f9801308d206941f784bf036a058404d8b930306073c0388257017e005a009c00d049207cc0da81610362131400e81af0146099c53182350b2e086c06b82d9002602b406382ad1496024c0e1805700e6015407480e501e202a405c803d01e6276c4e389ed136625d44ce8a45028a008404c811100d202dc54a409384ce024a051c00d049205b40f94093801a09240b0819114960712022caa709b10076006824903e6058455f400d801a087c0068167157e07ca008c53f00390036006801103f6024a008c00d0022099c262804500fb0ea400180f304a60dfc02a8ad30192047c169812901762982022c07d00220114029801b098e2cbc257888f10ae2cb4443407d8022003402a80c906fe011410b84c10a422b5c0a382c905a60fe4254838900a6131c59784af014501160068011098200c622e8b2109b212240758b88802300340f98b2104ce00c4008801504360112018c267001a07cc018800d03e601f4069c45d0912056c22e837b14e22e1c250813b09b100c6531845d01a608e406b80d5006207645c440d3894a0542044c053099100360bd800d172a024a019c64301a50036133817b030e0ea426080e1042e00cc044800d001e0fe400e408982f6094c044801505b102260bd800304ce061c1d484c101c2094c10b8053002e14fc15f808881c3085c06a80e1047100ce019829102f5022626283a903a203cc52a847900aa07ac24283248067099c0bd818704a625f40ad8a7901aa05542608053042e00cc0078089072612a41ee840306ae18041b386108067130401940e181c20b440c080fe8113180c1d786128067022400b82c30065061e0bd8053099905fe25f846907de05fa0bdc17b097e000c0f9846907de01f40bfc4230662001a0bdc22309960ae456c8a5482970d341d783b90f8d01f603e8295083a0a4c22e8143091104de0c48b8882030fd425f8469057e108203ec2670202298c0aa807d026e295419641378d3610dc594824480fb0ae403e82a1053e07ac37481370cad04061338a6302aa000c20e804b0eba07440bd869b098e10ec0a5810082f71d7440184c7086210f4400814b80360ba41b640bd8dea02f4045c08b035600fa07dc8750dbe1f1418c878080ff2c6403f80fa8283059c20684a5047102360468238827b0afc5308ad6824b21dc53e8898821b21d409287c48017002c188810d146e0c04519400b88a6002c51a83031461043618682fb147903b62338876816302c4203408f82ca2c3a046c21b00e706640bf81948067) (ReplayFast.packedGroup 6 0xf0417b85210046015412d83ed06e20a4404e82b5001e017c0328005025a288c49a89fb143625ac00c81b9005900f60298291011202dc079803d00c602b4265403d853213040408297056200f2044c2910a420a5c0298a8b009e02241b882b481130014020802d14050206232837d0911014e22e8afd07d2102c1a08488809f022425784ad000602fc027872f01861cb2027c08900a6133425684af009e0cd443f404f817e014c26680c30102014c266801708d203e40628155009d030e02984cd098a18bc07940bf817e02242578053099a005c00184ad172a1cba05fc053099a005c5ca8053099a022425684af092e124c11684010732215a02cc003018618240aa872901ce048c0fb8819017e01640a1829501b90166248818b0312057201dc0590075000602c800081d715cc0c184b904a103a627286a481cf10e408940e581a2217a071c4d5089502ee05d84dc81c3260c1f9405d810e005c26640598006016402e80e10b0e2ad407140e181ca24a42fc80e10191039602c805d0aa62ad42a740e3800615fa070c05900ba2ad43f085f481af035c00540df92e2002a06eca910f89036e0e4814f0325036604380d8802f005c15c8003098a01fc079808708f6031200bc1f3002e000c262807f01e6021c4aa8b13037213242a18155095a0e6404b885681b3031414140958006025206bca93009903560768b9f1745029e21b8056814702940878a928013115c4b18529151a11fc1c5838f001209c204dc29f152207a40aa850d038d025e12d80a2803b088c00e4095860e1d32028c4b10a76055403e84c880730fb40b18429127e07f40858979061d00a604a805115a204fc112400b80162cec3a1400b814e0354005873d095a035c06c83e90e7a117404b829115da026c5258029081a04dc01c40d781aa002c39e84ad01ae03662dc874081af117404b8ad506860d1c24881c103ad029e005873d095a029c39d400b8b16048c005873b01ae1be42588ad90e81035e5ca80d48017035c3a083e7098a12fc06a842708d203dc1b180d900fa002c1138423063e0c840be807f01b5036606c8b290df101de144807681b3035423489f081af162c09140d5810e1324257872a81a7055c08a404d81a601343aa80d714a6035206bc14b16761f4a06ac9ab0fa5013606a87d3009a034a06ac05313b21f1a069c7b316761f4c4d687c6819f000c38e40cd811a1c0201cc03905c501de14680768117058c0454071852e01c4246407787ce01dc586840c802b005c00a40c99676000c39080cf0ef2033436d80d301920354430898301150356067804b10d103263df80030e42033c3bc88690096218459480c91521034e43480cf062e1de2067c86900a613242578852819b2cec0018721019a21a40f98779058a074c43040cd819a0a443df40cd819a21940678a9102aa055c55f8860819f000c39040cd90a6110c12e81b910d101fe1c2807e803306b400c40c982aa01f2035c16308260d440e6819b157e057c08580c903b60b741ea84a107ca297400181b100d614c402b8291019a285414187a510ea139c35c40cd90ee1d343d384e70d7501ae55f807d03e6096c1ac818500d5032e3e6885d11be1cd2064c351039d026654881551301015e06488730132224c02b8a7c8193000c3a4408d8ce603443c04067811a1b02019cb3b109e00cc59d8067109d031652784c881170fa404581d6801b031400640bf85de0d74244408381061e0205ec26d15e9020e1d5878c80f701ec52c40638106003c17a800500c6192430e85f102ea00b6016864c81730f341aa40b789860b6c0bc837681631ae40688874813321cc06886b6811b1b7c068865a80ff1d0c167872880e30a640a1406f80c60362035c93500fe25aa00bc2eb002d016e147828d04aa054c250845e8097000c02581f300d601bc02d89830069016e037806b00b601c421b82c50cb21b9427a86dc80df016c03880b880d707cc02d804b00e20fec21b8285072201ac02386c680d710dc0ab838c809701ac037805b009607cc038817f086e13141fd816f12f60344076407180b610ec1fd801b018e07ca037c05b08760fec00d8437009607cc063817f072101ae02d843b07f6006c21b81f300de0a14063806a80df07cc063866080d71c1404684ec80b72ca40588b9103e602dc035863302aa00d404c80bc806b069c159807100de00d402f8121007e046402d8339089d02f65c886c280d707cc329804700d619b205bc0b7016202f406481f30a86034413b8777020a132455d80bf143103262a183bf0a8e0e6433440bd817a19c426f877e817f066c5cd40bb82aa02ea05bc1f303f6082a025c003016e0fec21b80870876006c063804b020602fa025c46907de012a063c45d132502fe216843716e2227c35a853910e102de59484c5099a18cc1d4831502aa02da05ec20f063502ee5408084809f096c02740b9886e0c1a05bc26d00aa155c15480e2816b0f7c5b140b384da06ea058c719099100d61fa8034807700ec05a408f8776023a056c4af095a184a054c38b09f1028e02a80f4813f130c0bc8377117902660688542812f11745c6408f81a209ba046c1050e6d022e0d380fc80ff052427d407d957e021a03bc469171901d614c82ec80d31f4c3e283ab0f99016e238846f0121012e25f8b31084204bc0b440458dbe)) (q (ReplayFast.packedGroup 6 0x374058803715220a7c150817102b204e40998243149a06cc01d851a80b3000c00e80c8803300e400e80030032016404840198056015c1f18003041e026425a8b790126006204ccb7900c1024e04280b1072e127a01cc01d000600ac02b809300d201e410680df007e006426d8066803b07f400e8033820e006a00ec02b003a110c01c803f00ae038404c821500662be204cc42f165a019a019c02b00ae00fc07080b30006038c05380990065038e1c7802081c310bc596808681bf0b1403440dd80f2083c120806081930244049805986320162058c05912f60182015c123005608140f48b4b01d60a7c058402b88c2122a011c0230191003e14a8009001d008e0118a77009d005e00b802a81b3005c5d2403f802e00fa018c0170061011600b804481ab005c06f408d802e023202bc01700ad032e00b80ca819f005c3b540cd802e1382063c0170219031600b836a8093005c02440c3802e2702060c0170b2902fe00b85ac8173005c2b040b7802e1822058c0170bad02b600b878c8153005c3e640a7802e1cd2051c0170f55027600b865a8127005c3834091802e1c02047c0170e51022600b8762810f005c3c04085802e1b7a041c0170dd901f600b86cc80f7005c2bc4079802e1b2a039c0170fb101a600b875880cf005c3e24065802e1712031c0170b81018600b86c880bf005c3d3405d802e19e202cc0170d81015600b866280a7005c3504051802e19ca027c0170d31004e00b8003050622d400988748097005c106898b007d00ae033810d0ed6034401580b080830eb400d403f80061d14359886f01a201ca019cb3b002e1fea018c00b0cc61c1c0d18734805f10cc00d402d859a006a010cb3b004200b4001802f1136002c35180c909ea21e2017c01714ee1a92016c0170ff900861458b3b00421a94001873901ca2cec010878f000625ec39c40278856029a00fc0a30541006e59d8017019e1a3c00f820f0035007e3dd8079041a006e26f8818802f017400b801b0012000c0278031003e012c0f2401f898a007c032816f0a0a035200fc04b02561c8a00bc04f157e0554001801b00a610e426280f30446294400b85b90059006e004801b00ba11a456a862f14be03da00dc05d172a018a00bca51060d002600b8009156d005e25c84bf00ae006c0138033002e0024260802f0f02023400f403387be0f8c45f402f802e12e44de820d0956127a013c4b9003626f400484a115da009c30f8818804f12e44de84bf00ae002425584a1005e009c206840b15d60162017c433005e221445a82e104c900be01781e7112d00be0f388750172228a013c8b711320ec4452401b897212fc02b8009094200bc00d8aed0782009c0298899114a00cc45b82e109420f343f0832f01c628fa00dc02f097226f400b84bf00ae130400d87a711322714460401b807e12e44de80090942031c22e801b08960cbc0288041137622b2028c9bb111901063f089bb113900fe01784b9097e015c064885d10ee217c06383b1003500be25c89bd002e12fc02b8009098212ac250802f0f02083401f8af910dd00fe064885d10be0f3423b8aed07822064049802706ea28fc03d8a3a805f12e400b84c1005e1e3427386a0805f12e44de8017097e015c00484c1095600bc01f84e50d6500fe25584b90982002425f8057002e26f401784a115da010407483cd06aa00fc273868e808312fc2508aed004e12e41e08057001220ec2198a9c807f1e7c5768772805f13942a08672802f12e4004800300161cd439480030cc61ce400ac3cd16160dcc53e4013912e02c457d40098972014402a801700fa011425f805704fe017c017842b000601fc2608013041a0104030802310ba05cc0aa81590012005401f898100d100fe25084a3010a069c01f81270181018625c8051002e017c01784bf00ae09fc29484b9002e017c017800300fe1304009820d097e015c255839515f1015625c801700fa01140798055098212fc136806080fb12e4028827f002e017c017800300fe12fc5a18056802f12e4001807f01e6130400b804b048a038415c40518982014400b804b00a60ae2028c4b9000601fc26080510106083407984ab00aa017c017807d002a2d9c4bd822b072e05540ab885d0dbe0e8c0fe816a80fb12e406380f280bf12e407984a115d9014625c80f30942014457688ac80a3032425c8885071613043cc84bf00ae000c28a807e80430224035804f01120084144808700be2614028402185160a24044802100fa000c03b83e909fe132425884ad14320a8c336808f0edd008604483e900420d1c5558089809e018e02582b900c501860fc828d00c1019602582fd0991018e0258b5880bf005c0a6402984da048c0148ade80a3042400184af09621c6406c875316f21b1201ec4b3015100b602781768047008c016804f0fe500b612e8023804600b43ad800300a21c22016c7ef0096008e59d87f28033014c00281f30006015c00c87810f1a033453e401980460064164840b0942020420981550006014c00281f30a76002c141870d0b2a1cd41c58963042a1c1c14a86630562252c2ed40238006014c00281f30e5221d410689bd12c50066029800503e6008c1d083130031008e0018053000a07cc4e7839a8033083435082a70161003e0408091044a0774245400584ba0a5c2608053007a) (ReplayFast.packedGroup 5 0x609cc00040038aca0006001800505120002002c005009a00740334005841e001406c822c800b001c1e58001000a00840618b37001a00bc1ec40058042001c1e5800501860f1459b832f013a083c2798b110336004c55289450031001e0008009000a083c26c8455014a001c01f806b0042041404e8b11002601dc21c8057002200aa003c00109e6066c00381f9000207fc0048005038e072c01381550035001e000828b04ea002c00980070042015c06185150029002e27982750452110c5bc8017018e027408b8020800b00140054001800a0004005c095019a2a4c4bd80730522017a000c003045200040248a9301460a4401440018002002c584809c8017003c005801f0069002e000800301360172000c00f0006002c11480d105ca2a4c164823109be0bfc0aa80250426084401b81d7007e034c16580450176018c00084f100da0474018400b8006003c005802302aa00d40428157157e00fa011c00b000614ec1488086803f011c045815500ae05cc01f400b8006013c00f80668007000c005400f8006002c009800f07c200fc1f180570936067a007c023001e12741c5822d01a2014a007c00f01a2014c54c808d052200cc02e8155007a015c04b809f008200fc016839a801f0e74006800312f6003c06582910159003e0018afb0062000c57d8291001d00de0f681350549007600e8afb015100ce548801d046100c606c80d6805f04c405e402b805e11fa014c97b0111009e05084d8803b01740688066803705cc02b4019807e009c021401580a209e4034401186ea006a005c021011e002c053807f002a0152007c0d501b2002a002c00f0022097400e800f0056015c002803f005200640188079016a10bc0194031801e0044002803f0052006400e8021047e256c04181070922006c1b780ef018900660018029001e05b40678011000a0064009802b00ae0f8c00e844908aa01c2014c003001e0084018800f002200740148491098202040b68013000a00fc015805700ea0ca405580af003610bc4aa815501b500160078005002100a60378ba100c900760078011000a003c008825d03fa081c0078019001e0044260808100e90066001803f00f601944ad80c0800b0f94002400f803a0a4424882070032003a00ec2950526050c148801980062cec06080bf016e139c05c4011967600640098b2108ba0044102820900b5004600c8013157a007400c80130686004200ec0190656004a00cc01d0032152c0144019803a00e400c803f00b2083c01b898b00c100de01c80590006006401f801d0056015c1f18477009601f404184b5041e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16170 : (runProg 6 (evenMask 217) (s16170,get4 s16170 0) p16170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h95 h102 h107 h110 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16170 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5638,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1223,Z7672,Z1223,Z1223⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4568 u106 106)⟩,⟨⟨(R u71 Z325 71),(R (R Z5798 u107 107) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u95 Z1487 95),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4993 u78 78) u107 107)⟩,⟨⟨(R u76 Z597 76),Z6786,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1823,Z3425,Z5325⟩,⟨⟨(R u84 Z999 84),Z7145,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u102 Z2069 102),(R Z4276 u106 106),(R Z5471 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5676 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1276 121),(R Z7755 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2660 u116 116),(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u7 Z343 7),(R Z5830 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u121 Z2955 121),(R (R Z5027 u78 78) u107 107)⟩,⟨⟨(R u7 Z710 7),Z6828,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1846,Z3632,(R (R Z5375 u106 106) u112 112)⟩,⟨⟨Z1032,Z7300,Z1032,Z1032⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z4336 u107 107),Z5500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5695,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z7828 u116 116),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,(R Z2692 u20 20),Z4696⟩,⟨⟨(R u65 Z422 65),Z5860,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1701 65),(R u127 (R u121 Z3057 121) 127),Z5206⟩,⟨⟨(R u76 Z801 76),Z6865,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u102 Z1951 102),Z3854,(R Z5400 u112 112)⟩,⟨⟨Z1103,Z7469,Z1103,Z1103⟩,(R (R (R Z2289 u106 106) u107 107) u112 112),Z4413,(R Z5546 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5768 u106 106) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u84 Z1431 84),(R u127 Z2856 127),(R Z4949 u78 78)⟩,⟨⟨(R u76 Z522 76),Z6741,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1773,Z3326,(R (R Z5278 u107 107) u112 112)⟩,⟨⟨(R u84 Z901 84),Z6955,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2013 71),(R Z4116 u78 78),Z5439⟩,⟨⟨(R u95 (R u71 Z1169 71) 95),Z7577,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R u57 Z2512 57),(R Z4488 u112 112),(R Z5591 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5648,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1228,Z7722,Z1228,Z1228⟩,Z2596,(R Z4584 u106 106)⟩,⟨⟨(R u71 Z329 71),(R Z5803 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u127 (R u95 Z1583 95) 127),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4997 u78 78)⟩,⟨⟨(R Z646 u78 78),Z6805,(R Z646 u78 78),(R Z646 u78 78)⟩,Z1827,Z3441,(R Z5342 u106 106)⟩,⟨⟨(R u84 Z1007 84),Z7154,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2083,(R Z4284 u109 109),(R Z5477 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5681 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1288,(R (R Z7764 u28 28) u116 116),Z1288,Z1288⟩,(R Z2664 u116 116),(R Z4640 u109 109)⟩,⟨⟨(R u71 Z363 71),(R Z5839 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u95 Z1640 95),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5037 u78 78) u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z6840 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1868 u116 116),Z3645,(R Z5380 u106 106)⟩,⟨⟨Z1070,(R Z7358 u28 28),Z1070,Z1070⟩,Z2242,Z4352,Z5509⟩⟩,⟨⟨⟨Z141,Z5700,Z141,Z141⟩,(R u95 Z1384 95),(R (R (R Z2741 u54 54) u61 61) u181 181),Z4704⟩,⟨⟨(R u65 Z431 65),Z6715,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1712,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5220⟩,⟨⟨(R u65 Z840 65),Z6874,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u102 Z1957 102),(R Z4056 u78 78),Z5410⟩,⟨⟨(R Z1125 u118 118),(R Z7491 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4434 u107 107),(R Z5553 u107 107)⟩⟩,⟨⟨⟨Z268,(R (R Z5772 u106 106) u112 112),Z268,Z268⟩,(R u84 Z1435 84),(R u127 Z2862 127),(R (R Z4956 u78 78) u106 106)⟩,⟨⟨(R u76 Z583 76),Z6751,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1794,Z3357,(R Z5292 u112 112)⟩,⟨⟨(R u84 Z906 84),Z6991,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u71 Z2021 71),Z4204,(R Z5446 u109 109)⟩,⟨⟨Z1182,(R Z7596 u28 28),Z1182,Z1182⟩,(R u121 Z2538 121),Z4496,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5666 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1244 57),(R Z7744 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2611 u118 118) u122 122),(R Z4600 u107 107)⟩,⟨⟨(R u71 Z333 71),(R Z5808 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z5012 u78 78) u106 106) u107 107)⟩,⟨⟨Z654,Z6812,Z654,Z654⟩,Z1832,Z3503,(R Z5354 u107 107)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z7247,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u57 Z2097 57),Z4304,(R Z5488 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5685 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7799,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2671,(R Z4656 u112 112)⟩,⟨⟨(R u71 Z369 71),(R Z5844 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u1 Z1669 1),(R u57 Z3022 57),(R Z5044 u78 78)⟩,⟨⟨Z758,(R Z6844 u28 28),Z758,Z758⟩,Z1888,Z3665,(R Z5386 u107 107)⟩,⟨⟨Z1076,(R Z7381 u116 116),Z1076,Z1076⟩,Z2247,Z4376,(R Z5524 u109 109)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u84 Z1422 84),(R (R Z2770 u118 118) u125 125),Z4724⟩,⟨⟨Z459,Z6720,Z459,Z459⟩,(R Z1735 u38 38),(R (R (R Z3119 u116 116) u122 122) u128 128),Z5252⟩,⟨⟨(R u65 Z854 65),Z6889,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u110 (R u102 Z1968 102) 110),(R (R Z4086 u78 78) u107 107),(R Z5421 u106 106)⟩,⟨⟨(R u7 Z1132 7),Z7508,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z4454,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5780 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u76 Z1439 76),(R u127 Z2866 127),(R Z4963 u78 78)⟩,⟨⟨(R u76 Z587 76),Z6764,(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z1815 u107 107),Z3375,Z5308⟩,⟨⟨Z932,Z7018,Z932,Z932⟩,Z2035,(R Z4224 u109 109),Z5451⟩,⟨⟨(R Z1205 u20 20),Z7636,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2547 121),Z4508,(R Z5612 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5670 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1268 121),(R Z7750 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2620,(R Z4612 u107 107)⟩,⟨⟨(R u7 Z338 7),(R Z5814 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u127 (R u95 Z1598 95) 127),(R u57 Z2945 57),(R (R Z5019 u78 78) u106 106)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z6819 u28 28),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1836,Z3521,Z5358⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z7268,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2151,Z4318,(R Z5492 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5690 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1338 u122 122),(R Z7813 u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2678,Z4676⟩,⟨⟨(R u1 Z402 1),Z5854,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1694 65),(R u127 (R u121 Z3045 121) 127),(R Z5052 u78 78)⟩,⟨⟨Z778,Z6856,Z778,Z778⟩,(R u102 Z1900 102),Z3795,(R Z5395 u109 109)⟩,⟨⟨Z1088,Z7427,Z1088,Z1088⟩,Z2254,(R Z4396 u112 112),Z5529⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5757 u106 106) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1427,(R Z2851 u63 63),(R Z4934 u78 78)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6730,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u102 Z1750 102),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z5268 u106 106) u107 107)⟩,⟨⟨Z884,Z6926,Z884,Z884⟩,(R u7 Z1990 7),(R Z4100 u78 78),Z5429⟩,⟨⟨(R u71 Z1158 71),Z7547,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4476 u106 106),Z5584⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z5789 u107 107) u109 109) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z2884,(R Z4977 u78 78)⟩,⟨⟨(R u76 Z592 76),Z6768,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1819,Z3386,(R Z5320 u112 112)⟩,⟨⟨(R u84 Z952 84),Z7061,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u102 Z2057 102),Z4248,(R (R Z5466 u106 106) u112 112)⟩,⟨⟨(R u84 Z1219 84),(R Z7648 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2556,(R (R Z4559 u106 106) u109 109),(R Z5620 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5640,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1225 84),(R Z7683 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4572 u106 106)⟩,⟨⟨(R u71 Z326 71),(R (R Z5799 u107 107) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1498 u94 94) u125 125),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z4994 u78 78) u109 109)⟩,⟨⟨(R u76 Z598 76),Z6794,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1824,Z3427,Z5328⟩,⟨⟨(R u84 Z1001 84),Z7148,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u102 Z2072 102),(R Z4278 u107 107),(R (R Z5474 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5677 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),(R (R Z7757 u28 28) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2661 u116 116),(R Z4628 u109 109)⟩,⟨⟨(R u7 Z344 7),(R Z5833 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R u121 Z2957 121),(R (R (R Z5029 u78 78) u109 109) u112 112)⟩,⟨⟨(R u7 Z716 7),Z6832,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1851,Z3635,(R Z5376 u106 106)⟩,⟨⟨Z1044,Z7352,Z1044,Z1044⟩,Z2193,(R Z4340 u109 109),Z5501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z7830 u116 116),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,Z2719,Z4698⟩,⟨⟨(R u65 Z427 65),Z5864,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1703 65),(R u121 Z3059 121),(R Z5212 u106 106)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z6866,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,(R u110 (R u102 Z1952 102) 110),Z3866,(R Z5401 u112 112)⟩,⟨⟨Z1105,Z7470,Z1105,Z1105⟩,Z2310,Z4414,(R Z5548 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5769 u106 106) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u76 Z1432 76),Z2858,(R Z4950 u78 78)⟩,⟨⟨(R Z545 u107 107),Z6743,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1787,Z3351,(R Z5279 u107 107)⟩,⟨⟨(R u84 Z903 84),(R Z6972 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2016 71),Z4192,Z5441⟩,⟨⟨(R u71 Z1171 71),Z7587,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2518 57),Z4489,Z5592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5663 u106 106) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1232,Z7723,Z1232,Z1232⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u71 Z330 71),(R Z5804 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u127 (R u95 Z1586 95) 127),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4998 u78 78)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6806,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1828,Z3471,Z5347⟩,⟨⟨(R u84 Z1008 84),(R Z7156 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u57 Z2086 57),(R Z4288 u112 112),(R Z5478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5682 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7765 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2667,(R Z4644 u109 109)⟩,⟨⟨(R u71 Z364 71),(R Z5840 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1658 u94 94) u128 128),Z3018,(R (R Z5039 u78 78) u112 112)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z6841 u28 28),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R Z1869 u116 116),Z3649,(R (R Z5383 u107 107) u112 112)⟩,⟨⟨Z1072,Z7370,Z1072,Z1072⟩,Z2243,Z4362,Z5519⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5702,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u95 Z1385 95),(R (R Z2766 u118 118) u125 125),Z4712⟩,⟨⟨Z440,Z6716,Z440,Z440⟩,Z1720,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5233⟩,⟨⟨(R u65 Z843 65),(R Z6876 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u110 (R u102 Z1961 102) 110),(R Z4064 u78 78),Z5413⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z7502 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2401,Z4446,(R Z5556 u107 107)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5774 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,(R u76 Z1436 76),Z2863,(R Z4960 u78 78)⟩,⟨⟨(R u76 Z584 76),Z6752,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1797,Z3359,(R Z5293 u112 112)⟩,⟨⟨Z908,(R (R Z6999 u28 28) u116 116),Z908,Z908⟩,(R u71 Z2022 71),Z4208,(R Z5447 u112 112)⟩,⟨⟨Z1197,Z7613,Z1197,Z1197⟩,(R u121 Z2541 121),Z4500,(R (R Z5608 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5667 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1245 57),(R (R Z7746 u28 28) u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4604 u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z5809 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u127 (R u95 Z1594 95) 127),(R u57 Z2939 57),(R (R (R Z5014 u78 78) u106 106) u112 112)⟩,⟨⟨Z657,Z6815,Z657,Z657⟩,Z1833,Z3505,(R Z5355 u109 109)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7252 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R (R Z2131 u106 106) u107 107) u109 109),Z4306,(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5687 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1322,(R Z7801 u116 116),Z1322,Z1322⟩,Z2672,(R Z4660 u112 112)⟩,⟨⟨(R u71 Z370 71),(R Z5845 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u1 Z1672 1),(R u57 Z3032 57),(R Z5045 u78 78)⟩,⟨⟨Z768,(R Z6845 u28 28),Z768,Z768⟩,(R Z1893 u38 38),Z3691,(R Z5387 u107 107)⟩,⟨⟨Z1077,(R Z7393 u116 116),Z1077,Z1077⟩,Z2248,(R Z4384 u106 106),(R Z5525 u112 112)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u76 Z1423 76),(R Z2771 u125 125),(R Z4922 u78 78)⟩,⟨⟨(R Z462 u12 12),Z6724,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u102 Z1739 102),(R (R Z3120 u122 122) u128 128),Z5254⟩,⟨⟨(R u65 Z856 65),Z6894,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R u102 Z1973 102) u118 118),(R (R Z4091 u78 78) u109 109),(R Z5422 u107 107)⟩,⟨⟨(R u7 Z1135 7),Z7516,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2461,Z4458,(R Z5570 u112 112)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5781 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u84 (R u76 Z1440 76) 84),(R u127 Z2868 127),(R Z4964 u78 78)⟩,⟨⟨(R u76 Z588 76),Z6765,(R u76 Z588 76),(R u76 Z588 76)⟩,(R Z1816 u107 107),Z3376,Z5313⟩,⟨⟨(R Z940 u20 20),(R Z7020 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2036,(R Z4228 u112 112),Z5452⟩,⟨⟨(R u84 Z1209 84),Z7639,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u121 Z2548 121),(R (R Z4554 u106 106) u107 107),(R Z5615 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5672 u107 107) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),(R (R Z7752 u28 28) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2623,(R Z4614 u107 107)⟩,⟨⟨(R u7 Z339 7),(R (R Z5821 u109 109) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u95 Z1600 95),(R u57 Z2946 57),(R (R (R Z5022 u78 78) u107 107) u112 112)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6822,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1837,Z3547,Z5360⟩,⟨⟨Z1023,(R Z7276 u116 116),Z1023,Z1023⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z4324,Z5494⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5691 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7823,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2680,Z4680⟩,⟨⟨(R u65 Z415 65),Z5855,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1695 65),(R u121 Z3046 121),(R Z5054 u78 78)⟩,⟨⟨(R Z779 u12 12),Z6859,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u102 Z1903 102),Z3800,(R Z5397 u112 112)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7437,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2256,Z4400,Z5530⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5758 u106 106) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 (R u76 Z1428 76) 84),Z2852,(R Z4935 u78 78)⟩,⟨⟨(R Z514 u12 12),Z6733,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1754,Z3317,(R (R Z5270 u106 106) u112 112)⟩,⟨⟨(R u84 Z892 84),Z6934,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2007 71),(R Z4104 u78 78),(R Z5433 u106 106)⟩,⟨⟨(R u71 Z1161 71),(R Z7562 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4478 u107 107),(R Z5588 u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5794 u107 107) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z2885,(R Z4979 u78 78)⟩,⟨⟨(R u76 Z593 76),(R Z6769 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1820,Z3412,Z5321⟩,⟨⟨Z969,Z7070,Z969,Z969⟩,(R u102 Z2059 102),Z4268,(R Z5467 u106 106)⟩,⟨⟨(R u84 Z1220 84),(R (R Z7650 u28 28) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2560,(R (R Z4560 u106 106) u109 109),(R Z5623 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1226 84),Z7713,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4580 u106 106)⟩,⟨⟨(R u71 Z327 71),(R (R Z5800 u107 107) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u95 Z1580 95),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z4995 u78 78) u112 112)⟩,⟨⟨Z609,Z6795,Z609,Z609⟩,Z1825,Z3428,Z5337⟩,⟨⟨(R u84 Z1002 84),(R Z7150 u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2075,(R Z4280 u107 107),(R Z5475 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5678 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1279 121),(R Z7759 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2662 u116 116),(R Z4632 u109 109)⟩,⟨⟨(R u71 Z361 71),(R Z5835 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2962 121),(R (R Z5034 u78 78) u109 109)⟩,⟨⟨(R u7 Z723 7),Z6836,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1866,Z3642,(R Z5377 u106 106)⟩,⟨⟨Z1056,(R Z7355 u28 28),Z1056,Z1056⟩,Z2207,(R Z4344 u112 112),Z5504⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5698,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z7844 u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z2735,Z4700⟩,⟨⟨(R u65 Z428 65),Z5866,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1704 65),Z3071,(R Z5213 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z6867 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u102 Z1954 102),Z3868,Z5406⟩,⟨⟨Z1114,(R Z7472 u116 116),Z1114,Z1114⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4416,(R Z5549 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5770 u106 106) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1433,(R u127 Z2859 127),(R Z4952 u78 78)⟩,⟨⟨(R u76 Z574 76),Z6744,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1788,Z3352,(R Z5282 u107 107)⟩,⟨⟨(R u84 Z904 84),Z6978,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2018 71),Z4196,(R Z5444 u106 106)⟩,⟨⟨(R u95 (R u71 Z1172 71) 95),(R Z7590 u28 28),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R u57 Z2522 57),Z4491,Z5593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5664 u106 106) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1239 57),Z7729,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u71 Z331 71),(R Z5805 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u127 (R u95 Z1588 95) 127),(R (R Z2928 u118 118) u128 128),(R Z4999 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6808 u28 28),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1829,Z3472,Z5350⟩,⟨⟨(R u84 Z1013 84),Z7163,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u57 Z2089 57),Z4292,(R Z5479 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5683 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2668,(R Z4652 u112 112)⟩,⟨⟨(R u71 Z366 71),(R Z5841 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1659,(R u57 Z3020 57),(R (R Z5040 u78 78) u112 112)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z6842 u28 28),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,(R Z1870 u116 116),Z3661,(R Z5384 u107 107)⟩,⟨⟨Z1073,Z7378,Z1073,Z1073⟩,Z2244,Z4364,(R Z5522 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5703,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1391,(R (R Z2767 u118 118) u125 125),Z4716⟩,⟨⟨Z447,Z6717,Z447,Z447⟩,Z1726,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5245⟩,⟨⟨(R u65 Z847 65),(R Z6879 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 Z1963 102),(R Z4076 u78 78),Z5415⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z7505,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2402,Z4448,(R Z5557 u107 107)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5776 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u84 (R u76 Z1437 76) 84),Z2864,(R Z4961 u78 78)⟩,⟨⟨(R u76 Z585 76),Z6757,(R u76 Z585 76),(R u76 Z585 76)⟩,(R Z1813 u107 107),Z3372,(R Z5296 u112 112)⟩,⟨⟨Z915,Z7009,Z915,Z915⟩,(R u71 Z2023 71),(R Z4216 u106 106),Z5448⟩,⟨⟨Z1202,(R Z7628 u116 116),Z1202,Z1202⟩,(R u121 Z2542 121),Z4504,(R (R Z5610 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5668 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z7748 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2613,(R Z4608 u107 107)⟩,⟨⟨(R u7 Z336 7),(R Z5811 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u127 (R u95 Z1595 95) 127),(R u57 Z2940 57),(R (R Z5016 u78 78) u106 106)⟩,⟨⟨Z663,Z6817,Z663,Z663⟩,Z1834,Z3517,(R Z5356 u112 112)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z7255 u28 28) u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2138,Z4308,(R Z5490 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5688 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7808,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2674,(R Z4666 u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z5848 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1689 65),(R u57 Z3033 57),(R Z5048 u78 78)⟩,⟨⟨Z772,(R (R Z6846 u28 28) u116 116),Z772,Z772⟩,(R Z1894 u38 38),Z3752,(R Z5388 u107 107)⟩,⟨⟨Z1079,Z7404,Z1079,Z1079⟩,Z2250,(R Z4388 u107 107),Z5526⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5755 u106 106) u107 107),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,Z1424,Z2825,(R Z4925 u78 78)⟩,⟨⟨(R u76 Z469 76),Z6725,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1741,(R u127 Z3254 127),Z5255⟩,⟨⟨Z864,Z6920,Z864,Z864⟩,(R u7 Z1981 7),(R (R Z4092 u78 78) u109 109),(R Z5424 u112 112)⟩,⟨⟨(R u7 Z1141 7),Z7518,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2463,Z4462,Z5575⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5784 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1447,Z2874,(R Z4967 u78 78)⟩,⟨⟨(R u76 Z589 76),Z6766,(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z1817 u107 107),Z3384,Z5315⟩,⟨⟨(R u84 Z945 84),(R Z7032 u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2047,Z4232,(R (R Z5464 u106 106) u107 107)⟩,⟨⟨(R u84 Z1213 84),Z7642,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u121 Z2550 121),(R (R Z4555 u106 106) u107 107),(R (R Z5618 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5673 u107 107) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),(R Z7753 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2632,(R Z4616 u107 107)⟩,⟨⟨(R u7 Z340 7),(R Z5826 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1606,(R u57 Z2947 57),(R (R Z5023 u78 78) u107 107)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6823,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1838,Z3550,Z5361⟩,⟨⟨Z1027,(R Z7288 u116 116),Z1027,Z1027⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4332 u106 106),Z5496⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5693,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7825 u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2683,Z4686⟩,⟨⟨(R u65 Z418 65),Z5857,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1698 65),(R u121 Z3048 121),Z5196⟩,⟨⟨(R Z780 u12 12),Z6863,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1909,Z3821,(R Z5398 u112 112)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z7446 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2259,Z4404,(R (R Z5542 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5759 u106 106) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u84 Z1429 84),(R u127 Z2853 127),(R Z4940 u78 78)⟩,⟨⟨(R Z515 u12 12),(R Z6738 u28 28),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u102 Z1757 102),Z3319,(R Z5274 u106 106)⟩,⟨⟨(R u84 Z894 84),Z6939,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u71 Z2010 71),(R Z4108 u78 78),(R Z5434 u107 107)⟩,⟨⟨(R u95 (R u71 Z1163 71) 95),(R Z7568 u28 28),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2507,(R Z4484 u109 109),(R Z5589 u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5796 u107 107) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2897,(R Z4989 u78 78)⟩,⟨⟨(R u76 Z594 76),Z6772,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1821,Z3422,Z5322⟩,⟨⟨(R u84 Z997 84),Z7075,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2062,(R Z4274 u106 106),(R Z5468 u106 106)⟩,⟨⟨(R u84 Z1221 84),Z7668,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2563,(R (R Z4562 u106 106) u112 112),(R Z5630 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1227 84),Z7717,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4582 u106 106)⟩,⟨⟨(R u71 Z328 71),(R Z5802 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u95 Z1582 95),Z2914,(R Z4996 u78 78)⟩,⟨⟨Z620,Z6803,Z620,Z620⟩,Z1826,Z3430,Z5338⟩,⟨⟨(R u84 Z1004 84),Z7153,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z2081 u112 112),(R Z4283 u109 109),(R Z5476 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5680 u109 109) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1280 121),(R (R Z7761 u28 28) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2663 u116 116),(R Z4636 u109 109)⟩,⟨⟨(R u71 Z362 71),(R Z5838 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u95 Z1638 95),(R u121 Z2963 121),(R (R Z5036 u78 78) u112 112)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z6838,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R Z1867 u116 116),Z3644,(R Z5379 u106 106)⟩,⟨⟨Z1058,(R Z7357 u28 28),Z1058,Z1058⟩,(R Z2210 u171 171),Z4348,Z5506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5699,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u95 Z1379 95),Z7845,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4702⟩,⟨⟨(R u65 Z430 65),Z5869,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1706,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5219⟩,⟨⟨(R u1 Z823 1),Z6868,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u110 (R u102 Z1955 102) 110),(R Z3947 u112 112),Z5409⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z7484 u116 116),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4422,(R (R Z5552 u107 107) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z5771 u106 106) u112 112),Z247,Z247⟩,(R u84 (R u76 Z1434 76) 84),(R u127 Z2860 127),(R Z4954 u78 78)⟩,⟨⟨(R u76 Z576 76),(R Z6746 u116 116),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1792,Z3353,(R Z5283 u107 107)⟩,⟨⟨(R u84 Z905 84),Z6988,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2019 71),Z4202,(R Z5445 u107 107)⟩,⟨⟨(R u95 (R u71 Z1175 71) 95),(R (R Z7595 u28 28) u116 116),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R u121 Z2535 121),Z4492,Z5595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5665 u106 106) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1242 57),(R Z7741 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u71 Z332 71),(R Z5807 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u127 (R u95 Z1589 95) 127),(R (R Z2929 u116 116) u128 128),(R Z5000 u78 78)⟩,⟨⟨Z653,Z6811,Z653,Z653⟩,Z1830,Z3500,(R Z5353 u106 106)⟩,⟨⟨(R u84 Z1017 84),(R Z7225 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u57 Z2095 57),Z4296,(R Z5486 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5684 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7798,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2669,(R Z4654 u112 112)⟩,⟨⟨(R u71 Z367 71),(R Z5843 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u1 Z1666 1),(R u57 Z3021 57),(R Z5042 u78 78)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z6843 u28 28),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z1871,Z3663,(R Z5385 u107 107)⟩,⟨⟨Z1075,Z7379,Z1075,Z1075⟩,Z2245,Z4370,(R Z5523 u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5705,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1421,(R (R Z2769 u118 118) u125 125),Z4722⟩,⟨⟨Z458,Z6719,Z458,Z458⟩,(R Z1734 u38 38),(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5251 u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z6881 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u110 (R u102 Z1965 102) 110),(R (R Z4083 u78 78) u106 106),Z5419⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7506,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2427 u63 63),Z4450,(R Z5566 u112 112)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5777 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u84 Z1438 84),(R u127 Z2865 127),(R Z4962 u78 78)⟩,⟨⟨(R u76 Z586 76),Z6760,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1814,Z3373,Z5305⟩,⟨⟨Z917,Z7017,Z917,Z917⟩,Z2030,(R Z4220 u107 107),Z5449⟩,⟨⟨(R Z1203 u20 20),(R Z7633 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2544 121),Z4506,(R Z5611 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5669 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1265 121),(R Z7749 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2619,(R Z4610 u107 107)⟩,⟨⟨(R u7 Z337 7),(R Z5812 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u127 (R u95 Z1597 95) 127),(R u57 Z2941 57),(R (R Z5018 u78 78) u106 106)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6818,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1835,Z3519,Z5357⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z7265,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2140,Z4316,(R Z5491 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5689 u112 112),Z88,Z88⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7810 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2677,(R Z4668 u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z5850 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1692 65),(R u57 Z3034 57),(R Z5049 u78 78)⟩,⟨⟨Z774,(R Z6847 u28 28),Z774,Z774⟩,(R u102 Z1898 102),Z3757,(R Z5394 u109 109)⟩,⟨⟨Z1082,Z7416,Z1082,Z1082⟩,Z2253,(R Z4392 u109 109),Z5527⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5756 u106 106) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u84 Z1425 84),Z2826,(R Z4931 u78 78)⟩,⟨⟨(R u76 Z480 76),Z6728,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u102 Z1744 102),(R u127 (R u95 Z3257 95) 127),Z5256⟩,⟨⟨Z882,Z6925,Z882,Z882⟩,(R u7 Z1986 7),(R (R Z4096 u78 78) u112 112),Z5428⟩,⟨⟨(R u7 Z1145 7),(R Z7525 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4464,Z5579⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5786 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z2878,(R Z4976 u78 78)⟩,⟨⟨(R u76 Z591 76),Z6767,(R u76 Z591 76),(R u76 Z591 76)⟩,Z1818,Z3385,(R Z5318 u107 107)⟩,⟨⟨(R u84 Z948 84),Z7056,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2053 u38 38),Z4236,(R (R Z5465 u106 106) u109 109)⟩,⟨⟨(R u84 Z1215 84),(R Z7645 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2551 121),(R (R Z4556 u106 106) u107 107),(R Z5619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5674 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1274 121),(R Z7754 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2634 u179 179),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨(R u7 Z342 7),(R Z5829 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5024 u78 78) u107 107)⟩,⟨⟨(R u7 Z707 7),Z6826,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1845,Z3613,(R (R Z5373 u106 106) u107 107)⟩,⟨⟨Z1030,Z7295,Z1030,Z1030⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4334 u107 107),Z5497⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5694,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,Z7827,Z1341,Z1341⟩,(R Z2689 u20 20),Z4688⟩,⟨⟨(R u65 Z421 65),Z5858,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1700 65),(R u127 (R u121 Z3055 121) 127),(R Z5198 u106 106)⟩,⟨⟨(R u76 Z790 76),Z6864,(R u76 Z790 76),(R u76 Z790 76)⟩,(R Z1923 u109 109),Z3823,(R Z5399 u112 112)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7461,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u76 Z2288 76),Z4412,(R (R Z5544 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5766 u106 106) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u76 Z1430 76),Z2854,(R Z4947 u78 78)⟩,⟨⟨Z519,Z6740,Z519,Z519⟩,(R Z1762 u106 106),Z3321,(R Z5275 u106 106)⟩,⟨⟨Z897,Z6953,Z897,Z897⟩,(R u71 Z2012 71),(R Z4114 u78 78),Z5437⟩,⟨⟨(R u71 Z1167 71),Z7571,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2509 57),(R Z4486 u112 112),(R Z5590 u109 109)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5797 u107 107) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u95 Z1485 95),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z4992 u78 78) u106 106)⟩,⟨⟨(R u76 Z596 76),(R Z6783 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1822,Z3424,Z5324⟩,⟨⟨(R u84 Z998 84),(R Z7130 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u102 Z2068 102),(R Z4275 u106 106),(R Z5470 u106 106)⟩,⟨⟨Z1222,(R Z7671 u116 116),Z1222,Z1222⟩,Z2576,(R (R Z4564 u106 106) u112 112),(R Z5636 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16170 ok16170)
