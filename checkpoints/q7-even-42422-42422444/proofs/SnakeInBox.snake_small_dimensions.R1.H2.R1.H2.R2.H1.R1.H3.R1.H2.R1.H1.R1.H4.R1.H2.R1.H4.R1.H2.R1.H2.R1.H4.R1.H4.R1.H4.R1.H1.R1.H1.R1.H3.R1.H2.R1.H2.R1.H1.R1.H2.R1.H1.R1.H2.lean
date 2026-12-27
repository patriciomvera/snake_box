import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 1144000075715018776) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117039) (lf 1144019866924957760) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 765688905285763084) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 15503515811) (lf 1144039658134208536) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 8486529214475047567450) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 828753600833699860) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 936845489248239752) (lf 10470088732) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228243499) (lf 1035913683316555804) (lf 4228243499) (lf 4228243499)) (node (lf 114912791199888) (lf 134702523875376) (lf 114912791199888) (lf 114912791199888)) (node (lf 9445854497302812360888) (lf 8191291199919214952470) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143619768329) (lf 13690830859) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 8265105214304626065460) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 1044909887320227848) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 101166076182564) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335429) (lf 3342667) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1144013269854748696) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 1144037459110920264) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808365607) (lf 828759097855049740) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552835717) (lf 9059893259) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589989) (lf 7084360458003596869660) (lf 12416589989) (lf 12416589989)) (node (lf 927853687049044106) (lf 136354743648356) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 936830091722801172) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 98965106786356) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1103512766159634536) (lf 14430134419) (lf 14430134419)) (node (lf 140203773386943) (lf 909811792090808346) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698143899) (lf 14362402902) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034775) (lf 8191147077034557440008) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 1071957877524906022) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 126450682888216) (lf 55528894341157) (lf 55528894341157)) (node (lf 11880144581317376917571) (lf 1026932872340865100) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 1108013067185963174) (lf 8560289126291302236172) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1187979) (lf 116553869885451) (lf 1187979) (lf 1187979)) (node (lf 10994466657705893576714) (lf 8412580074508629049372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990906280989769868) (lf 134699301781512) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523817079) (lf 747680004065984534) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283283) (lf 954863182198259723) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 119858310889516) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907527) (lf 7010429355525432049672) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227907) (lf 1044928579017981984) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 1035953267681312868) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819194011) (lf 8265123229802647207990) (lf 12819194011) (lf 12819194011)) (node (lf 122610245099727) (lf 8560226073697495678984) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260711) (lf 104465953243198) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 1008923970718318616) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554235012) (lf 126458065109076) (lf 125358554235012) (lf 125358554235012)) (node (lf 61030076604459) (lf 738671705165398036) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 774704900767711243) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 9150539909450900865052) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 134702523662358) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 7674638250666331865110) (lf 17114783927) (lf 17114783927))) (node (node (lf 47832447000599) (lf 1008911876090232843) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 8486367063997741006900) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950551) (lf 7674521149379438624776) (lf 16711950551) (lf 16711950551)) (node (lf 3178765) (lf 127550328717344) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818464) (lf 8559955859918876213260) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506485) (lf 999910174259494982) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 53328528777233) (lf 954857684640038936) (lf 53328528777233) (lf 53328528777233)) (node (lf 17114325175) (lf 13690830920) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 936825693675978764) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 868376) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532530700077023240) (lf 136354072559706) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 139654017630414) (lf 828759098391920660) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 3422724115) (lf 819749693805658123) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 136349911810076) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 134703731900490) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 738675003700281370) (lf 2007261) (lf 2007261))) (node (node (lf 1261025489527668744) (lf 1035944471588290644) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015642841239) (lf 119858847760436) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 828752500516749320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 1044925280483328036) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 1026920777309929496) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171377) (lf 1117018059967332424) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214782563847118798918) (lf 909828289194442764) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 126452897726475) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637880997) (lf 8486313007608072929308) (lf 15637880997) (lf 15637880997)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 8560199058696801173524) (lf 2023651) (lf 2023651))) (node (node (lf 29138736029715) (lf 981883680853491723) (lf 29138736029715) (lf 29138736029715)) (node (lf 1369129474381430800) (lf 918828887084433452) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1744981) (lf 630578716770140168) (lf 1744981) (lf 1744981)) (node (lf 1153061708313116862) (lf 101166075904032) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 18143888236565) (lf 1144031961552699403) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 12214403126) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 101164197134344) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 1044926379994955814) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1008918473160097816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161633475) (lf 1117004865827848268) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 6493929535256949604372) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695889) (lf 119852807421963) (lf 1695889) (lf 1695889)) (node (lf 11611234467) (lf 9371810766343270563868) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 1103509461182251016) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 82468069965846) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 1008906378532012043) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 1026915280154820652) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 8191020976244990836744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326211) (lf 999895880608120864) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 15301640203) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466222497946) (lf 123157516910646) (lf 104466222497946) (lf 104466222497946)) (node (lf 140202699612319) (lf 5682263784414951669772) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 114361557975110) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1008926169741606936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359235) (lf 136353669906516) (lf 56629748359235) (lf 56629748359235)) (node (lf 876589) (lf 81368558338068) (lf 876589) (lf 876589))) (node (node (lf 2214731785) (lf 864776894657298443) (lf 2214731785) (lf 2214731785)) (node (lf 103915460010125) (lf 117658213859356) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 16443179040) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372063017957162926262) (lf 999900282413105174) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 84023517546404981246148614) (lf 1144019866924613643) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 12080185396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644833494) (lf 693629111553441800) (lf 16644833494) (lf 16644833494)) (node (lf 3293453) (lf 999913472794427424) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 774704900767711256) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956087) (lf 119859653066816) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 6493929530858903093260) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 1071971067906097222) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 53330676293649) (lf 819754091852234776) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833759) (lf 1008923970718318664) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789605) (lf 738667309400621068) (lf 15369789605) (lf 15369789605))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 6641602571436743295004) (lf 11208532105) (lf 11208532105)) (node (lf 58829174300739) (lf 126458870415456) (lf 58829174300739) (lf 58829174300739)) (node (lf 1144045712428351662) (lf 101165002440724) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5570224147) (lf 1008900883591462956) (lf 5570224147) (lf 5570224147)) (node (lf 16040468655) (lf 8412526040109193527340) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 134703730999366) (lf 5839151171) (lf 5839151171)) (node (lf 2089087) (lf 1044919782924877850) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033136959498) (lf 1144030862645379156) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 7010591510958326464662) (lf 9371954894725486215220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 7010510420318724866056) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 828759099599880230) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 963875879145439256) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231151800) (lf 16643981384) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643239) (lf 855760899712466956) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385041) (lf 94567060045848) (lf 385041) (lf 385041)) (node (lf 15637815433) (lf 9371756723147742019612) (lf 15637815433) (lf 15637815433)) (node (lf 1495239061920104460) (lf 139654620758136) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 8560289130689348747284) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 12080021515) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 8412634126500250615852) (lf 12953460909) (lf 12953460909)) (node (lf 22817710100) (lf 828739306377019400) (lf 22817710100) (lf 22817710100)) (node (lf 17249067201) (lf 1044925280483049504) (lf 17249067201) (lf 17249067201))) (node (node (lf 10477894764999764770828) (lf 14630871130) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1116998273120780468) (lf 918834386655871030) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105785658223678075989245982) (lf 1044936277747367944) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178789) (lf 8560081977201117233194) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 963886874261880856) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674947) (lf 117661971955796) (lf 15369674947) (lf 15369674947)) (node (lf 1621353597059760200) (lf 8191029990041315360788) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1302663) (lf 125353654517784) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 8412634117704157593628) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1103496267310956556) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 1071939182068498454) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087049461892) (lf 12214951990) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388627) (lf 11543593004) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 675614713043927048) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 122058139484192) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873420) (lf 15435874311) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548469) (lf 126456051843126) (lf 1548469) (lf 1548469)) (node (lf 8265145767599913156766) (lf 6272559594774731063308) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211569) (lf 936859785516154954) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540203047) (lf 1144034160575987736) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687883331) (lf 1026938369899003990) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 1044916484389994516) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 954848891969896476) (lf 5436088337) (lf 5436088337)) (node (lf 846771849111306380) (lf 119857237147676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 1103496268921569316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 7674701301061115166742) (lf 25233924214) (lf 25233924214))) (node (node (lf 118209782210711) (lf 119852807815179) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 112162266251316) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275530) (lf 747672307484590088) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 963856087935844376) (lf 14966579355) (lf 14966579355)) (node (lf 11732696719620923834398) (lf 123158187999296) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101305041) (lf 7674521151578461880332) (lf 15101305041) (lf 15101305041)) (node (lf 3244351) (lf 8560289163674697580624) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 1035926877187244056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 1008926169741606984) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 828755799320117260) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637815463) (lf 8412490002516081475612) (lf 15637815463) (lf 15637815463)) (node (lf 113813212455107) (lf 126459138850916) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 1044936278552674324) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 8043600165833586163756) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 134706147213382) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 765696603746287642) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537361555) (lf 1008923973335646294) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 126455917625396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 6494019600652427411464) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 909828290939273254) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 12885426200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 1071933684510670860) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 105562176487448) (lf 385055) (lf 385055)) (node (lf 1044931881714614408) (lf 819740901202378780) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13758980237) (lf 1103472077786349576) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 693636810684973078) (lf 2007269) (lf 2007269))) (node (node (lf 83418980732527781374738436) (lf 864791193073483830) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 8412670155297269645356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 6051198663690790535176) (lf 1761367) (lf 1761367)) (node (lf 1157564758855778496) (lf 936839987327189024) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1279038238836817932) (lf 15033171979) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685041819) (lf 9371900852629469298742) (lf 12685041819) (lf 12685041819)) (node (lf 123710025162959) (lf 936823494653034504) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309861) (lf 936849889374634032) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 15369347237) (lf 14227767320) (lf 15369347237) (lf 15369347237)) (node (lf 15369674885) (lf 8486529211176512684116) (lf 15369674885) (lf 15369674885)) (node (lf 16712016101) (lf 693635711173345300) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695903) (lf 196619) (lf 1695903) (lf 1695903)) (node (lf 3288702989) (lf 8412670146501176623132) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 1103478675661520916) (lf 14027448523) (lf 14027448523)) (node (lf 16712130775) (lf 747680006213517334) (lf 16712130775) (lf 16712130775))) (node (node (lf 30238247673875) (lf 963875882433953856) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856932) (lf 7822239241346715402292) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976631447) (lf 6493929528659879837704) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 1044939574134423584) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 1144040758250029158) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 139650191573046) (lf 12953559213) (lf 12953559213)) (node (lf 9371950412022486253726) (lf 666609715362562060) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375413) (lf 1071984267011932264) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143287027277830) (lf 3473779) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 15033171992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 14362165334) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 828752501322055700) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026940557) (lf 1008892087498440732) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 123155772080156) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1103496269055787046) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249018089) (lf 999881586957139990) (lf 17249018089) (lf 17249018089))) (node (node (lf 963870386419851398) (lf 1138760) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11437512784544503578646) (lf 116560312827956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765570287405265141786) (lf 74771488571400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 8560054952304818077732) (lf 3227925) (lf 3227925))) (node (node (lf 18144022470681) (lf 1035913683047514136) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 1035933474525855808) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 693631313126834188) (lf 7181492323) (lf 7181492323)) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 18143888220177) (lf 810742494416699416) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200686117023) (lf 136352327729216) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 101164465258508) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 12282355879) (lf 126450951569432) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874249) (lf 125358956118106) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538181550126) (lf 7674593213570546450452) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1204243) (lf 10469212171) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 126454307012636) (lf 7449468971) (lf 7449468971)) (node (lf 123159329751184) (lf 134701986136112) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105589) (lf 8560226081394077073430) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 963886874261880843) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 117659824472116) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 1071931485487104008) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 936849888569327652) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 954863182198259736) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389105) (lf 1035953265466703944) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 792710504929165324) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552966797) (lf 105562176487435) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879620745) (lf 810733699665920028) (lf 11879620745) (lf 11879620745)) (node (lf 981897982156300426) (lf 139653278580836) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007267) (lf 1044916484390305812) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 954862086109429812) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 8412580083304722071596) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 5460866824533992112136) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118878) (lf 936833390257684506) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14698111123) (lf 14362001419) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 8043645207327418089526) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 8560081958509419560968) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473693) (lf 855775193363628070) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275589) (lf 589848) (lf 55528894275589) (lf 55528894275589)) (node (lf 1663171) (lf 125358016593996) (lf 1663171) (lf 1663171)) (node (lf 1108016365787996326) (lf 675621310113693716) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1187975) (lf 117656804573208) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 8486367050803601473564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1103492968507588616) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 792716001010778134) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 963870381587218443) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405347) (lf 8412724198492798189612) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 666607516339306504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 101166881308704) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 1035953267949748324) (lf 103914386186381) (lf 103914386186381)) (node (lf 12013887643) (lf 8412697182392592056374) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612375) (lf 8781587002582412951560) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309863) (lf 1044939579503476798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3228009) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 117654858416152) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964814980) (lf 9371981933915436531796) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 13355938164155175485482) (lf 747678904554356756) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731789) (lf 810733703893778460) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059277) (lf 9371900838335818137628) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 134700241305622) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 855785094336987158) (lf 16577781975) (lf 16577781975))) (node (node (lf 47832446984211) (lf 1035933476472012864) (lf 47832446984211) (lf 47832446984211)) (node (lf 103916265447573) (lf 105565196386356) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950549) (lf 8191029983444245594120) (lf 16711950549) (lf 16711950549)) (node (lf 3195149) (lf 130849266253856) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 16643981323) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 8486466149786613104704) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 8781316788803793485836) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522869) (lf 1044946171204288582) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 53330676293661) (lf 1008900880973791256) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 14227767368) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 999876089398689804) (lf 7047258149) (lf 7047258149))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 139646433312792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477237857751474184) (lf 139652607492186) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 139654017630382) (lf 7453277320681902964756) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5570207763) (lf 954857684640038923) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 139648446742556) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 134704134553680) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 101165404782618) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 14227767303) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 9371927873127721943092) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 8191093033839028895752) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 8191291207615796346916) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 100062672109592) (lf 12013838499) (lf 12013838499)) (node (lf 141300197695665) (lf 126450951569480) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798886) (lf 936849886958714892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 1105931) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15637717129) (lf 810733701947621404) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 9372063008604333998182) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 1008905281637974068) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 94565114118188) (lf 11879702701) (lf 11879702701)) (node (lf 22817710162) (lf 6051162634893771505672) (lf 22817710162) (lf 22817710162)) (node (lf 1148553160883421374) (lf 855774093314916384) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888236557) (lf 1008926169741606923) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184565) (lf 1144014369366540342) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364418639) (lf 909828288926007304) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 8560226090190170095654) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 1026932871938015256) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 136353133035596) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 828744804740546580) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1302667) (lf 123154362794008) (lf 1302667) (lf 1302667)) (node (lf 783720904639398026) (lf 954848888547246108) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1103463281961631756) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 936831191234117654) (lf 8523800663) (lf 8523800663))) (node (node (lf 810733704834072708) (lf 1035927978913873974) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170899) (lf 125355869110316) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 8559955857719852957704) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3350935) (lf 1044931877552914464) (lf 3350935) (lf 3350935))) (node (node (lf 846763051944411276) (lf 15301959780) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103366039781530) (lf 1026920777712959542) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202699579599) (lf 666609712812425228) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244331) (lf 122058139484230) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1026940568519524376) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 139652204838996) (lf 47834058006599) (lf 47834058006599)) (node (lf 827469) (lf 909808493555613716) (lf 827469) (lf 827469))) (node (node (lf 3288473609) (lf 85770967253020) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580123812) (lf 8265123215508996046876) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750395977) (lf 16442245152) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 1044936278686892054) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 116557292929096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 1144013269854912564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16644833492) (lf 828747002958528520) (lf 16644833492) (lf 16644833492)) (node (lf 3162383) (lf 1044949469739221024) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 819740897712504856) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956079) (lf 8412724209487914467392) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321425) (lf 828744804203675660) (lf 15101321425) (lf 15101321425)) (node (lf 3473719) (lf 1044957166320730182) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 87045020344130017658339344) (lf 98960878764056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9371810785588483047582) (lf 1035945568885194824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637733541) (lf 7084324429206577840156) (lf 15637733541) (lf 15637733541)) (node (lf 99739700883462732043010058) (lf 15033253984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1144045712428351662) (lf 909828289731313684) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 1008900880973791243) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 810742498040643628) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 134704133701702) (lf 5839151123) (lf 5839151123)) (node (lf 69826438225983) (lf 738675005982015514) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421711769747) (lf 1144030862041055243) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 1026919678201331764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 7674593206973476683784) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 792724798580326438) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 1026926274868150296) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231151792) (lf 17046683720) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805726957799) (lf 7453340366678639755276) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647185) (lf 94560952975371) (lf 647185) (lf 647185)) (node (lf 15637880969) (lf 7822239228152575868956) (lf 15637880969) (lf 15637880969)) (node (lf 14027432139) (lf 1103458883646619656) (lf 14027432139) (lf 14027432139)) (node (lf 1728691) (lf 8781695095570539806740) (lf 1728691) (lf 1728691))) (node (node (lf 46730922074117) (lf 12080734260) (lf 46730922074117) (lf 46730922074117)) (node (lf 11879686289) (lf 918828889097732140) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 5534689829625983565832) (lf 1745107) (lf 1745107)) (node (lf 17249018081) (lf 101166210138144) (lf 17249018081) (lf 17249018081))) (node (node (lf 10477894764999764770828) (lf 1144034160575987723) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819341483) (lf 112162400469046) (lf 12819341483) (lf 12819341483)) (node (lf 123710025195735) (lf 1071957875511640072) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 909820588183830570) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 1026937269984591896) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369674957) (lf 119860995244116) (lf 15369674957) (lf 15369674957)) (node (lf 136904835916005) (lf 8559964871516177481748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 126452897726488) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 918820093004709916) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1103509461450686476) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 828752501456273430) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957683957892) (lf 105562176553024) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466531) (lf 1116987273641803820) (lf 1466531) (lf 1466531)) (node (lf 16577716439) (lf 6051207670890045292552) (lf 16577716439) (lf 16577716439)) (node (lf 3383707) (lf 127555697704992) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 15436144742) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548461) (lf 9371981917422762115126) (lf 1548461) (lf 1548461)) (node (lf 9371954918371161194654) (lf 6493920523659648335884) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244337) (lf 999913478834339920) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1026943867054456856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 125358687682646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324327) (lf 1071938082556870676) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219409) (lf 954848888546885643) (lf 5436219409) (lf 5436219409)) (node (lf 846773498580074636) (lf 8412724189696705167388) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396576851988690042896) (lf 1103509463061299236) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924200) (lf 8191210135125922136086) (lf 25233924200) (lf 25233924200))) (node (node (lf 819742003734659206) (lf 123154362794056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 8412670159695316156468) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 792708304429383688) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 747687702794911780) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 981870486713761816) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608588390430) (lf 9371954901322555981888) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17248821457) (lf 8191029985643268849676) (lf 17248821457) (lf 17248821457)) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 98963160465432) (lf 1335331) (lf 1335331)) (node (lf 175926223028256) (lf 14630469704) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616103) (lf 765688907164893196) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508041) (lf 774704904928591900) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 9371981942711529554020) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 1071957876316946452) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 819749697295401004) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1103496271471706186) (lf 14295916691) (lf 14295916691)) (node (lf 141304358756543) (lf 792718201510559770) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 120407060603027) (lf 1008923970718318603) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 9371981916323250487348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 828755799051681800) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 936849888703545382) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1144019866924613656) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 117661435084876) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996386) (lf 7674755338759085572108) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 647199) (lf 105557411430411) (lf 647199) (lf 647199)) (node (lf 1044936279761125512) (lf 100066027552796) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14832771277) (lf 1103473177297993736) (lf 14832771277) (lf 14832771277)) (node (lf 2007253) (lf 7674539171474529533974) (lf 2007253) (lf 2007253))) (node (node (lf 83418980840616371454885892) (lf 100064618414134) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 954857686116761644) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 6124985639985762959368) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 999890383049900064) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305586188) (lf 1117015861950873696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12684976283) (lf 8043744286519220420662) (lf 12684976283) (lf 12684976283)) (node (lf 140202833862871) (lf 999873890375745544) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 855780690921766960) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3539297) (lf 1351813) (lf 1351813)) (node (lf 12148056197) (lf 1117009263874179096) (lf 12148056197) (lf 12148056197)) (node (lf 125358554316994) (lf 1026937270387376212) (lf 125358554316994) (lf 125358554316994)) (node (lf 136355080093924) (lf 7674539170375017906196) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695919) (lf 136348502523928) (lf 1695919) (lf 1695919)) (node (lf 3020201997) (lf 8486457122796149047324) (lf 3020201997) (lf 3020201997)) (node (lf 14966989007) (lf 134702523645972) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 7674593214670058078230) (lf 16712130743) (lf 16712130743))) (node (node (lf 47830433718291) (lf 963875879145439243) (lf 47830433718291) (lf 47830433718291)) (node (lf 169328347856916) (lf 8043600170231632674868) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553951382) (lf 828744803935240200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 111055641034784) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 868359) (lf 2214846487) (lf 2214846487)) (node (lf 12953559197) (lf 12885491776) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 7453151215494289850380) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 909831583300108350) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907717) (lf 3506547) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 1144037459110920216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 7674584206371291693076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11879456905) (lf 1008892084880637963) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 9371954881531346681884) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1103509463195516966) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 1044917583901933590) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7896026205551422750854) (lf 139647037456456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 9150539922645040398388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350171) (lf 909801896485847048) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 828759099465662500) (lf 3277077) (lf 3277077))) (node (node (lf 35736342749213) (lf 85769020735512) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 126456722931776) (lf 12953575583) (lf 12953575583)) (node (lf 7181459523) (lf 7453178237092054122508) (lf 7181459523) (lf 7181459523)) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3359043) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 864785690750451736) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292335) (lf 139650862661696) (lf 12819292335) (lf 12819292335)) (node (lf 15504007331) (lf 76970511826956) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3424633) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 15435874328) (lf 15503581351) (lf 15503581351)) (node (lf 1477237857751474246) (lf 126458467762266) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 140203773452495) (lf 8191102047635353419796) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 1144000075715018763) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 10469851164) (lf 4228243495) (lf 4228243495)) (node (lf 123159329734800) (lf 1103496269726875696) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105565) (lf 8560289131788860375062) (lf 2105565) (lf 2105565))) (node (node (lf 1261025489527685140) (lf 981901273039798283) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802102669463) (lf 9371909858729212428340) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253801626) (lf 6272631650169745866760) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 936838887815823396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 6644097059) (lf 963870381587218456) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744825) (lf 125351439925320) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029808136231) (lf 8560081960708442816524) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 117656804573195) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637815461) (lf 7822230220953321111580) (lf 15637815461) (lf 15637815461)) (node (lf 981896882577490058) (lf 15435907174) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 7674755343157132083220) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 954862082686615563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 864785693569187884) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 5534653800828964536328) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708850118846) (lf 1044919782925189146) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8043492070650799079562) (lf 1117010364392734806) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 864791191127326774) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034719) (lf 8781442887394336833544) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 909818389160575014) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 139646433034264) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 126457528238156) (lf 1728707) (lf 1728707)) (node (lf 1108016365720846502) (lf 6051207677487115059220) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302673) (lf 117653515730955) (lf 1302673) (lf 1302673)) (node (lf 10994736874783047434250) (lf 864776897476165660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465227) (lf 1103496267042521096) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 101165136347158) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 981884780365135883) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 7453151213295266594824) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 96761721258016) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 15301640199) (lf 121506572230797) (lf 121506572230797)) (node (lf 104466222563498) (lf 119858981978166) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245099679) (lf 8560289124092278980616) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326247) (lf 1071961177267748926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 14362001432) (lf 125905692565637) (lf 125905692565637)) (node (lf 125358554316932) (lf 14227947604) (lf 125358554316932) (lf 125358554316932)) (node (lf 876645) (lf 792714901499150356) (lf 876645) (lf 876645))) (node (node (lf 3288473613) (lf 810733698323546123) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8265105201110486532124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065200842) (lf 134702523695130) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577781943) (lf 101165136658454) (lf 16577781943) (lf 16577781943))) (node (node (lf 84022336846697872777953286) (lf 12886007872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 954862082686779444) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034138836) (lf 8559964864919107715080) (lf 15034138836) (lf 15034138836)) (node (lf 3244301) (lf 936859778536783904) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 17046683659) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211759) (lf 963875880487796800) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556703776) (lf 675616912067182604) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359031) (lf 999913472794427462) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 35736342700049) (lf 94565113888792) (lf 35736342700049) (lf 35736342700049)) (node (lf 17114325151) (lf 1144030862041055304) (lf 17114325151) (lf 17114325151)) (node (lf 1603338648727339044) (lf 1044912086343483404) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 16643981336) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 7674638249566820237332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 963864887317676076) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 7527082324569524437036) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 134705745166440) (lf 5704933443) (lf 5704933443)) (node (lf 1810621) (lf 84667093221402) (lf 1810621) (lf 1810621))) (node (node (lf 10404098780955983101962) (lf 14228185172) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 1008905279691817012) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 8781388844198808289288) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 8560226089090658467876) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 12214255640) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305118384) (lf 15435874376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214755541699262988326) (lf 999900281742016524) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139271) (lf 85770966892568) (lf 139271) (lf 139271)) (node (lf 12416589961) (lf 98966515908636) (lf 12416589961) (lf 12416589961)) (node (lf 5167996941) (lf 16643981418) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 8560226080294565445652) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122323) (lf 1035926879402246196) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 11543314476) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681647124) (lf 6272523563778688778248) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249067257) (lf 90164651393056) (lf 17249067257) (lf 17249067257))) (node (node (lf 15944730714125) (lf 14630838362) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 8412634131997808754742) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 936849886690279432) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 828759099868315690) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 112157300195352) (lf 12148056227) (lf 12148056227)) (node (lf 14295867587) (lf 139651667968076) (lf 14295867587) (lf 14295867587)) (node (lf 66527500755017) (lf 675621312663830548) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 123151744958475) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 85769021095964) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 134702523580428) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 999881586956828694) (lf 8523800631) (lf 8523800631))) (node (node (lf 954848892909928580) (lf 12214919222) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499315) (lf 9150611975841031946284) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248573974) (lf 8781316786604770230280) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3449251) (lf 12348604448) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 1117018060974129252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104465551409306) (lf 125356540198966) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202699579551) (lf 6051198665889813790732) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309867) (lf 127555697705030) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 30239724199971) (lf 1035947767908483096) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630151028807) (lf 119861129461846) (lf 56630151028807) (lf 56630151028807)) (node (lf 827437) (lf 936830091722489876) (lf 827437) (lf 827437))) (node (node (lf 5435957257) (lf 85766739034123) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 8486484144393913319452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388905489) (lf 134702523777060) (lf 44535388905489) (lf 44535388905489)) (node (lf 206716307161192) (lf 1071957876451164182) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 84023517546408279781031942) (lf 117656804573256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 8412634130898297126964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 7453178234893030866952) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 1044957166320730144) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 864776894657298456) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956063) (lf 8486511185782886891584) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821471) (lf 675616914617319436) (lf 17248821471) (lf 17248821471)) (node (lf 3522871) (lf 1071984262045827142) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3424585) (lf 548883) (lf 548883)) (node (lf 87046200935750735069642768) (lf 963869282075574296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 14362001480) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 828753600296828940) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589991) (lf 7822194192156302082076) (lf 12416589991) (lf 12416589991)) (node (lf 99740291179273090748661770) (lf 136354475212896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 936849887495585812) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1026915279751708683) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 98967589650476) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 134705073340486) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 828753601236353050) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671595675) (lf 981902375571374166) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925142) (lf 125356405981236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 8191102041038283653128) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 855785095410728998) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1035933474257109016) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231119024) (lf 8412670172889455689804) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777063) (lf 936825693676290060) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385035) (lf 98965106622488) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 8043600157037493141532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082829) (lf 1103463281693196296) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108019663920054450) (lf 693636808134836246) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801155093) (lf 1116991672695062580) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 112161729380396) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810645) (lf 5682263782215928414216) (lf 1810645) (lf 1810645)) (node (lf 17249018049) (lf 91264163037216) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305635348) (lf 1035951068658057312) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819341467) (lf 8043735279319965663286) (lf 12819341467) (lf 12819341467)) (node (lf 123710025195727) (lf 8191210127429340741640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 936842186350706730) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155205) (lf 3440993) (lf 1155205) (lf 1155205)) (node (lf 12148121765) (lf 1035944469373550616) (lf 12148121765) (lf 12148121765)) (node (lf 14295867525) (lf 8412724220483030745172) (lf 14295867525) (lf 14295867525)) (node (lf 15638257893) (lf 693635708623208468) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695879) (lf 196615) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 112160655638556) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1103472078591655956) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 7674584207470803320854) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087519248516) (lf 954868683179196480) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466515) (lf 136350985551916) (lf 1466515) (lf 1466515)) (node (lf 14967038103) (lf 6124994647185017716744) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 130854232637472) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651824268) (lf 15435874315) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548445) (lf 12214681654) (lf 1548445) (lf 1548445)) (node (lf 9371954918371161129118) (lf 828743704692031500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 1044949475108126800) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 1035951066443415576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 126458199326806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833871) (lf 6125057704176870785044) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 963856087935844363) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 134702523793446) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130793) (lf 909809593067552790) (lf 16712130793) (lf 16712130793))) (node (node (lf 963857191810515078) (lf 126452897726536) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424633159703) (lf 8486457135990288580660) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224209946) (lf 101164196823048) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 828755800930730020) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 1008892084880637976) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719070564040734) (lf 1026926275271098432) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1153045214564942032) (lf 8559964867118130970636) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309887)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 12080021528) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 1144034160575987784) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 7453250294686092181516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637880999) (lf 94568469331996) (lf 15637880999) (lf 15637880999)) (node (lf 120410282221763) (lf 15301689444) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 7674701299961603538964) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 100067101294636) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 1103509465611436106) (lf 14698602707) (lf 14698602707)) (node (lf 140204310388927) (lf 101165405093914) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698127515) (lf 1026938372113596502) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719541) (lf 12080463924) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 828759097586614280) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 999900283486847014) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 116553870278680) (lf 29140078338083) (lf 29140078338083)) (node (lf 5570617411) (lf 119860458373196) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394278) (lf 8191264172823892541452) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 9060286488) (lf 647215) (lf 647215)) (node (lf 1044936280432230536) (lf 7822284264148849655836) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027432077) (lf 1103478674856214536) (lf 14027432077) (lf 14027432077)) (node (lf 2007221) (lf 8191048005539336503318) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626131) (lf 100060390408203) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 116559775957036) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 6493920521460625080328) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 1044926379994693664) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1117015860944044043) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819259563) (lf 8486466144289054965814) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862863) (lf 1071931485487415304) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 936845484885590064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 1144030862041055256) (lf 15369412773) (lf 15369412773)) (node (lf 116561924341892) (lf 125358553464916) (lf 116561924341892) (lf 116561924341892)) (node (lf 7449960523) (lf 8191048004439824875540) (lf 7449960523) (lf 7449960523))) (node (node (lf 7600842271574581133446) (lf 139647037456408) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 954848890023739420) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 134700107087892) (lf 16040730831) (lf 16040730831)) (node (lf 17114783975) (lf 828759098526138390) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 981890277923356683) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 8412535051706494795828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101255893) (lf 675614715594063880) (lf 15101255893) (lf 15101255893)) (node (lf 3293449) (lf 114354578571296) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 868363) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 112163071557696) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 7674512144379207122956) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 936853181466984510) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79174032212100) (lf 3539315) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745419427) (lf 125351439925272) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874311) (lf 139652339056726) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291535) (lf 8191093040436098662420) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940553) (lf 1035913685262712860) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 1026906484061798428) (lf 7449485359) (lf 7449485359)) (node (lf 123159329751244) (lf 1103512761730449446) (lf 123159329751244) (lf 123159329751244)) (node (lf 17249018041) (lf 1071939182068809750) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619768341) (lf 981896874993221643) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957911) (lf 9371900851529957670964) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 936823494652723208) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 792723699068698660) (lf 3293461) (lf 3293461))) (node (node (lf 35736342749209) (lf 10469212184) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 9371981922920320254016) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 7674539165976971395084) (lf 15504023779) (lf 15504023779)) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3457347) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 918828887084204056) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292319) (lf 112157300195400) (lf 12819292319) (lf 12819292319)) (node (lf 1035953273856082082) (lf 909804095509102604) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 15503646887) (lf 1144040757645852696) (lf 15503646887) (lf 15503646887)) (node (lf 1477237857281687560) (lf 14630600794) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 140203773452463) (lf 8560036929110215540756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 810742494416699403) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1144000075715657756) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 16443179078) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 8781695096670051434518) (lf 2105533) (lf 2105533))) (node (node (lf 1261025489527685128) (lf 1008922873824018516) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015642841255) (lf 8265123228703135580212) (lf 105015642841255) (lf 105015642841255)) (node (lf 990912328639266970) (lf 6493992579054663139336) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 999889283538534436) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 981884780365135896) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744817) (lf 15301640264) (lf 141300197744817) (lf 141300197744817)) (node (lf 65427854647335) (lf 101164465569804) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7526974222789667537028) (lf 123154362793995) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416491657) (lf 8412526031313100505116) (lf 12416491657) (lf 12416491657)) (node (lf 981897982089117834) (lf 136354877866086) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 8191264177221939052564) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 963869282075574283) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 105564659515436) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8043744303020015894674) (lf 5682227753418909384712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153061708849987774) (lf 765702099425329184) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1286173) (lf 1144031962157006934) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 105565330604086) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 855785093397463048) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 936839987327451174) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 981896874993221656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1859779) (lf 13691076684) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 6124994653782087483412) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 119855827861528) (lf 1433745) (lf 1433745)) (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 1103503963624030216) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 855766396733489174) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 1008906381149601846) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482931) (lf 8486529189186280128556) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672326) (lf 7674512142180183867400) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3318163) (lf 936845484885409824) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 15301927012) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222563482) (lf 8486511180285328752694) (lf 104466222563482) (lf 104466222563482)) (node (lf 140202699612367) (lf 5534689831825006821388) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 111063023042630) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 1144031961552699416) (lf 125906229436549) (lf 125906229436549)) (node (lf 47833655337027) (lf 1144030862041235540) (lf 47833655337027) (lf 47833655337027)) (node (lf 876621) (lf 101165002129428) (lf 876621) (lf 876621))) (node (node (lf 5435957261) (lf 819740897712504843) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511117) (lf 963856089278496796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 134700509741082) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 936849887629803542) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517438318590189256710) (lf 12885426187) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 1035926877187407924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644751572) (lf 8781325793804024987656) (lf 16644751572) (lf 16644751572)) (node (lf 3260685) (lf 1044946171204288544) (lf 3260685) (lf 3260685))) (node (node (lf 4228112407) (lf 1144050653854679160) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 117660629778496) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321437) (lf 6124994649384040972300) (lf 15101321437) (lf 15101321437)) (node (lf 3408183) (lf 1044949469739221062) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 11543085080) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551833775) (lf 981902372551442504) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638241507) (lf 828752500785184780) (lf 15638241507) (lf 15638241507))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 17046683672) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 125359358771296) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654017433774) (lf 855785094202769428) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 3422740499) (lf 963864884028997643) (lf 3422740499) (lf 3422740499)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 134702925660222) (lf 6107619411) (lf 6107619411)) (node (lf 140753864720572) (lf 936833390257373210) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 85232590831888008332066826) (lf 14227767307) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 828753600028393480) (lf 14832853197) (lf 14832853197)) (node (lf 3522841) (lf 828755801064947750) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 954868679756480536) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595545776) (lf 868424) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777123) (lf 1071957875780075532) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253969) (lf 85763786211339) (lf 253969) (lf 253969)) (node (lf 15637881009) (lf 9150395794262824747036) (lf 15637881009) (lf 15637881009)) (node (lf 5436448781) (lf 17046683754) (lf 5436448781) (lf 5436448781)) (node (lf 1859795) (lf 8781587009179482718228) (lf 1859795) (lf 1859795))) (node (node (lf 29139004497941) (lf 12080021511) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 7822338316140471222316) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647124) (lf 6493884492663606050824) (lf 186922681647124) (lf 186922681647124)) (node (lf 17249067233) (lf 936838887815544864) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143888187405) (lf 14630469643) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711688377) (lf 8486421108292781178934) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424395685918) (lf 999900281473581064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 792726997603581994) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122437) (lf 3342687) (lf 1122437) (lf 1122437)) (node (lf 15369281699) (lf 13690830872) (lf 15369281699) (lf 15369281699)) (node (lf 15369609411) (lf 8043744303011894837332) (lf 15369609411) (lf 15369609411)) (node (lf 66527500738633) (lf 7674521155976508391444) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695883) (lf 125353386082328) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 10469572636) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 134699570216972) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 1044917583901622294) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087519248530) (lf 12214255627) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282388643) (lf 126455380754476) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 5682272789415183171592) (lf 14967038163) (lf 14967038163)) (node (lf 3514795) (lf 114361557975072) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873428) (lf 1144039659006836836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581245) (lf 9371972910223507357750) (lf 1581245) (lf 1581245)) (node (lf 9371954918371161194702) (lf 6124985642184786214924) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178801) (lf 130854232637510) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852209157) (lf 3244399) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540137507) (lf 14630469656) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 630829) (lf 999880487445200916) (lf 630829) (lf 630829))) (node (node (lf 3288604689) (lf 918820090991050763) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580123788) (lf 981870487788011548) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750363153) (lf 134701180829732) (lf 53331750363153) (lf 53331750363153)) (node (lf 206716307161192) (lf 855766397270605846) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118209782145171) (lf 119855827861576) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 918833287144243252) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 738665108095631368) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1071984262045827104) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 85766739034136) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 1008911876761583680) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490641) (lf 7453160222693544607756) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162431) (lf 8560226109981379395658) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 548899) (lf 548899)) (node (lf 87046201075363972919820304) (lf 1026919677798285336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 1144031961552699464) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 747674508655378444) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637129) (lf 8264916049926136627228) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 139653010145376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 999900282278887444) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 11543830572) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 7527091331768779194412) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 134705744511046) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 747682205236772890) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194837147) (lf 981902372551442443) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 9371972909123995729972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 8781397851398063046664) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 101166210400294) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 105560230330392) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620096901296) (lf 954875278302806092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 131407143526567) (lf 1044912086343794700) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385031) (lf 100064618266648) (lf 385031) (lf 385031)) (node (lf 1044936280432230564) (lf 8412535038512355262492) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14832738507) (lf 1103464381204840456) (lf 14832738507) (lf 14832738507)) (node (lf 2040053) (lf 828747003898052630) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 1144013269854748683) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 9150503889449974857772) (lf 12953460881) (lf 12953460881)) (node (lf 1745045) (lf 666607513789169672) (lf 1745045) (lf 1745045)) (node (lf 17248821441) (lf 909818389160312864) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279039888305635340) (lf 15033491552) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685041835) (lf 116560447045686) (lf 12685041835) (lf 12685041835)) (node (lf 140202833862875) (lf 8781505937789120135176) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260709) (lf 1044928579018211370) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 116555346771992) (lf 11611185285) (lf 11611185285)) (node (lf 15369609349) (lf 123159530176596) (lf 15369609349) (lf 15369609349)) (node (lf 16712016103) (lf 828747003763834900) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 1105944) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 8043735265026314502172) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 1103473178103300116) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 828753600967917590) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 954868679756480523) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 6272568599774962565128) (lf 16577650839) (lf 16577650839)) (node (lf 3211529) (lf 104458302767136) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1117019160485757030) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 136351656640566) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918370892693662) (lf 7010429357724455305228) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326257) (lf 1071971072872398928) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 123152416636952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 9371981935014948159574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833839) (lf 6493992585651732906004) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 11879456909) (lf 981870486713761803) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1008892085552283676) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 134701315047462) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130745) (lf 936831191234428950) (lf 16712130745) (lf 16712130745))) (node (node (lf 963870385950048390) (lf 1105992) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503578662) (lf 954862084163272756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558295504352788506) (lf 855758700152094728) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 765702101304426532) (lf 3195157) (lf 3195157))) (node (node (lf 14966841503) (lf 1026906483658555416) (lf 14966841503) (lf 14966841503)) (node (lf 12953575607) (lf 125357211287616) (lf 12953575607) (lf 12953575607)) (node (lf 6913040483) (lf 828747003226963980) (lf 6913040483) (lf 6913040483)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1116991671687872536) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 15033172040) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365639) (lf 8560054939110678544396) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637733513) (lf 6715425576528734748700) (lf 15637733513) (lf 15637733513)) (node (lf 8043708269824413548682) (lf 1117018059967381604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 8560145015501272629268) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 864790088797028363) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 7896071249239915102252) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1103509466014089296) (lf 14430134467) (lf 14430134467)) (node (lf 140204310257855) (lf 936849887898239002) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579283) (lf 1035945571099918422) (lf 10671579283) (lf 10671579283)) (node (lf 12416639157) (lf 136351522422836) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 7010555456314998652936) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 1044936279760633894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 29140078338053) (lf 123151745351704) (lf 29140078338053) (lf 29140078338053)) (node (lf 6644359235) (lf 123158993305676) (lf 6644359235) (lf 6644359235)) (node (lf 1071984270166999206) (lf 8781559983183671934988) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81605370723245044590002182) (lf 116557292929048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044936280432214152) (lf 7896071240443822080028) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14832738445) (lf 134702523547656) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 738672804677025814) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 954863185621057590) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 117659287601196) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 828743704423596040) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 93463186325536) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 1144037459110920203) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819259547) (lf 117659958689846) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862815) (lf 8191291192222633558024) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 8560226095687728234544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 981902372551442456) (lf 15369281669) (lf 15369281669)) (node (lf 125358017364100) (lf 9371972926716181774420) (lf 125358017364100) (lf 125358017364100)) (node (lf 7449960491) (lf 8559982885914686996500) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 139646432641035) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 116558702215196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1103509461987557396) (lf 14966972619) (lf 14966972619)) (node (lf 17114783959) (lf 792716002487304214) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 1008911878707740736) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328347742228) (lf 100067638165556) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711868629) (lf 7453160220494521352200) (lf 16711868629) (lf 16711868629)) (node (lf 3326217) (lf 122052099489824) (lf 3326217) (lf 3326217))) (node (node (lf 6375612447) (lf 1138794) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 8412670166292385923136) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818512) (lf 8191020978444014092300) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473717) (lf 8560226103384309628990) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 12282290339) (lf 15301640216) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453641) (lf 123159932829786) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 6494001592850987663380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14027202705) (lf 10469212167) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 125354795368476) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 1103509463463952426) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712016057) (lf 7674755344256643710998) (lf 16712016057) (lf 16712016057))) (node (node (lf 13745439023113) (lf 13691314252) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091751) (lf 8043744285419708792884) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 999873890375434248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 8560081973902582349860) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793625) (lf 1116978477548142616) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200686117047) (lf 12885770304) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 8559982881516640485388) (lf 15369789635) (lf 15369789635)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p33659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40827fbc06b1fed4516397870ea19b433403950a380d2428a8a1c083020e06a40c650cf897a14020e6c0eb219d072e0e6870d03951f461ee82ea8f931f443e447f38fe60fd23fac7830fe110d642687f4885b10d4383842c90431fdc4104791911e1e423e1c08101ca0b5402280928e8b00643a287c2a28304140be8164a27f022c0f8913ca027013c8094771809203d403e427580c609d205fc771017d44f607f913b89b603723ddc7bb012d1dee438877aa273105c1095137810a435289ac8090ea944ce3c9880aa21f10ec88750b3a16602fa84ac2ff2129203607f880ca16b202c40dc89110352036046830b01b9128e04784a28edf02fc85a81668ed702fc3b5876f111e21fc3aa880d00ea0024239512f817e1dac3b7888f10fe1d54406912f08e5129e04784a6a26301ac18680dca257078c041912aa25f002403b512d86e64282895c10d22530dcc86a5127807a025a892c7590f95448e07584cd2219447e262805f0876447a890c05f223f11fc23a511d81d6134c30e910ca2370c743475119862e1a3a3bac775017d445e38983f4a22b02fc3b5888f0eaa01da889c5370ad5444602f818102cd443e3308496a21b12043a1c05f0e85442e3b580bea213425c13a47f38fe602fa43bc89310ee1a7a881c05f2205441e3ac87d2a20b03a403cc05f00f1440e0208072a203060407482f9214143fe30b8692a1fb017c85550fb882e0ca285fc5dd09ed428602f90bf109a1f0c1398013000e428285fc05f0eba1e1c85f50b3a16609e23f9c77110e21fca87cc7830f29429600c80bf214a1cfa3e6c84d0f9943de06d8502a1eb01a40fa855502e9204e3fb88128f771eec05f476d8eda02fa879ca570839433686b821296ef1d643b24add8a1e16842b942c1810a0b023b4c7cd109a1da2555c08901ee0b948664a57910a1ff23a3c7471051286e52b8a1b16ee04c45554a5794ae04bc09a8adc94af295c09b89fa8e8b21343a250f18a16423a3a7c74f1065141628285e0a1df1b0437750ed9132210e4498842910b221c44247738ee602fa875c83d10b22272416c893105943a68418358a1cf1b2c2d38718a1cb1f8c401888d0de1438e26e868e912b225c44a90848eef1ddc4488756a1c3137406e50df89c6175286ec06903e60e040b947c7911e1f1a86dc2210c4a09ea86cc0bf216642523dfc87f0f7d435e3d6875990fe1d62867c063219d435603080bf216a05b2869d0830ddd43463e487d1064d433e01f80728ec722443b15093a1260c9a866c0530149431644887c8a16742cc3df50af80c643123ddc76b111e1d823a5c0e505aa0c9a3a3c0bf0e961dd239ec7bb0f861cf43a38755102242ba865c76f017d1d0e05f876b0ede1cf43a18755101a42be8578076a19321fc40650c78f86213440850c5844209d2861c43b0a8611ea860ca85151e19cc54450bf80e600140b250bd81260c9485dc7630fa322443e850b9811e136406e50b7a16a02fa858d0b1017d1e0e43f8782a16b1e0c859c87f0edd42c63b8902302c91f563a387d4a15f002423a477f911e1dfa856c061008203a40c090ab80e6424605f90910ea91e5e4388796a13b42743dd50a983c20592853c88f0f751e4e44887929013223c40450a591221db2851c11302e51e163c288710f8142860b28073213f1dfc84ec88f0ea9426e4488776a03b023c80e50998e8e1f0a432c89310c9425e3e180bf0e8e1dca84ac22104e5424e05f87cf2123223c3b55007a0061bb23f6c6c1200d1d463a887ec846708c411986b4a11f14b4846c8330de21d3e3a7888aa1171b0484287538ea62252844c2070bc1421e361864d0dd942163608718a107220c3edc8930fb51d4e3a988810de14206284852ca0ff1b3c2378546a0fb1a741ad507b8d821bc283cc20b0bc141de10785e0a0eb1784284885520e720bc296507190ae1d3c3ff841aa0df142c2b9506d8d9a1c62835c20f083541a63fc87e5912e1f92833c82d1126214a3eec20b08351d363ee841b0e9a1ff2832c895112e1f62831c33d06b541862c7870ea0bf05841bc505d8f4220be443882e9083210444b879ca0b71b54392478d8e9e1e3282cc82b20af225c42050558e9a1fa41bc5053905620de44b8836a0a30f1c1e483530595412e82586b4a09f1e84826c8870fb9412e01980350c0d41262ce809b03a1411e11b831705954116369904382c21522820c3db0e1d40fe18982caa07b177c282c885110e215227ec4fd0192141281dc72d0e0140e636683e906ed40de284852aa06b007c01a845c845708ac11483caa0670f1c1e5808d04520c54165503187fa0f1a817c327205b1eec44787cea0570f4c1e547ef911e1fba814c731204f0f643875025901e408e4388784a0430f441a38366a03f033c06a8038845b08ac11686b4a03b137c253501b8dfe15aa80cc4e301b9405e2ca84c0a02b131427a407d80ce01f22f7c4db0a0517a62f785e90e1d404626d8503018a17522e9c08f088640422e7c5d301b2173a809c06701fa01f2808c4b309b2127a807c26704a600e2806c59d07c21c3a805c59d0e1d217e449885ea013165438750078dde401638b90039102400644b88949fff1b143784ffd824606927fdc6c70de1146628c851b00713fe67fc866904ba2e727fcc25904ba2c527fbc22f06260a2a7fac5a10a1e15c27f9c46f0909) (ReplayFast.packedGroup 6 0x11e292cc2cf0581495e01e84ab012949562b78492a4a7015c0a852518e661c3a927c1e1021a0632926c55f02a148d60229234a49744743b25249820a04346e452478e7e1d5a3b7c0610edd449689282c0a48b0b44921c2210581490602d8038a47f1cbc391523d8c0648ee37286b4a473032406387210d1d1f2617b83250f920b02161c2f7043e0b3c161523789aa186423a523589560b5404b90bb064d48ce0f6811b02f542de0ed90b702d548c61a283df06d148be2ae845ca45b41343fe522b87ee0d341e252298b3a028c0ea5227a0021c52912c5e12447215c44e5221866210da90fc25506cd487639a870ea437164c38752198d8243c20aac51d0b05053e0aa801f029d485e18a841288cb028c179445b88b6008c232521581f202a2909c05509724846221845ca41f168c2f0520d868e0f2a2bcc5a90af1482e131836aa413163c051819d03a5481e373855aa40b1b9c1ca5203867a0fa41bc52018d5e185402d844508b947fe1eb870ea3fb167c2c151fb87c60f1a8fcc59123e947de41685a710a6177a8fac19d0b0547ce3008038a3e3168c2ba50738106021c8e8850b20e621128f7c58f23c947ae8f5835aa3db18042ff8038a3d71a5c37851e98a2e16028f3c6ab0b01479635c870ea3c70f4c38751e194ae106a8efc14706d5477618e868ca3b704dc0dc51d9866210ba8ebc0830102082c0db51d595ba474e42288850de147462858576a39f1b7c39551cd80c6204486490992196003c13a51cb810e134442c51c98b1e161a8e3c055014d471622184a6a38710ec24091c188ea46e689a80769b3f46e46cf83091b4946fe030854310f240940b651bd835e024a1f7c2fb082e0fba8ddc2fb082e1dcc21a83eea3730bf417d8db6a36f165c0ea51b5a26a01d28d9c049014d46c604585bd0b6e037401381a48b8317048d7c51d0b0146b62be8ffca357186434051a983da05ca8d3c41703ba43328d2c1e706e605928d1c2ff044207343aa87c705894686309845ea33f14742c585b30b014506167821f22811d163a28274a33b181c35a519b8b361c3a8ccc0d70d19465e1878338a32b204c239519387be0d9a8c8c373020a42543c28164a31f442422e518d82a2166c0e8509d843a440c84e8272a3171aa43805189868a0d9a8c3c1ab042546162648858a30701a40f980dc885310a438751818dbe1cbc2dd8726a2ff2ddc04a517d83ea05ca8bdc311067145c620983d522e145e6070803d00e545de18190caa2eb16643875173882645c61a683ca87f70fec06e516f861e07dc89e501983ee40628b6c215012a1d8c3d5516ba21211828b4c275002e11d28b3c4e322cd201e1c683890d6911062208806a0330c7480c47798ef21d9286bd0d70429459e390915ea2cb0ba43874425884a1c3a8b1c03708bd40be17c861b205e09d28b0c54302d9457e18e8690a2bb04f41268038a2b717ac2815159834e054a8abc1f322ab15540bc5153859a02a28a8c7210bb1453e1168268a29b1d6403b514b8d7a1adc1d85149898e3d6a8a3c6df0e45450617b90d1058544ae390831d0825449e019811d06d209a2891c61308c120f641e8874a1531dfc85451218eb201e288ec75900e544468928072a21f427c039510b9002106a884c447088a1ad2880c073213e42a287dc72f0dbe16ec39150db8fca1f62861c8570bbd42fe17c80e5008a0b5485e43998f7e09ca1c8c3910d5a0e6285ec08121791eee04087baa167018c88450ad80c642ca44bc0872245224e17c911c8e7b019439e489183b642b2447c4c9217d221e17d90fa90ff021c887487d860a44aa43dc06521b521e626790c290e7076c8a0487183b64442436c1db220121a6263912090c70204893407780be01da039c05f00e501d602f8074831b020c0c6427380c609ca04bc081012d0b0e04282c2831f020c0c741918106064223bc06508ed11d60328474812702040494495810e1252239c06508e511ee032847a88f3019423c427780c609da13dc06304f509e6031827882db01840b6416780c2059a0b4c06102d105ae030816a82cb01840b24493810e124a04ac08101290b1604282c4892f021c24b483b910e20ea40ac88710291fa644387e88f3f224c3cf474190fe1d02430c87f10c51ed643f87b48ef321fc3bc4859911e442a39dc88f0e752066447886c9007223c40c4801900620023f1c8030fc51e9e40187a68f1f200c3c7485790b2215a423c859108d20f642c883c9067216441947a590b21e92220c8730881213e4398868909b21cc430482390e6208a40bc873102d201644b88048e93225c3a447f78fee213a414c7f710511ee642687b8909721c442547af90e21eba39fc8910e7d1ece44887b28d3f21f434f487590f61a7a403c8790d3d201643a869e8883201c2204749900a110200cc74900311d063a080188e7f1cfc00c473b8e760062866c0e900be433284ac063212942a608680612151450e0ec9142a08f0234823503f811a40fa81dc6b72075127e047849e8157022405540a9811202a230ac6b90c290dae35e836a8943023c25044a5811e1292145c06b05150b2e04682ca82e701a40b9417980d205e20bdc06902f5029e04480a6814b0224052417780d205da0bac06902e90da635e836886db1af41b643678d7a0d9a380c6b70e013ff60458ffc834b022c0d250218d7a)) (q (ReplayFast.packedGroup 6 0x1a40338d631afe05f46a44db580d2019c6b183731b694cae6d78ee902fe3a5a991c14d26620542926c3ad02a1489e9138850a18725ec1f489529fbf1a3c321499992721c624a5c3cf086124e6861889c917301ac03486db069a0e5a45bc3e920da22d620c88559002227a0b1c6d50e5a4c8c37f83ad258a0e9c42a8163119622e445b88b5041622b449c855f0b36252c2ef498787c248a24a5c33d01aa0344035806710a6216c3ed880106b60d64093823b05720c7c20c83e30e4e17441ea894a9273009c00d8151117e177c42983d51272231c4aac591129706740e74939905a248e285852a82c721540b19323074e1b5437f92c5075a01ac03380270036248449c820f1256261c4cc815126562554491813512963524390864293330354061806900ce157c4cc81610a0635824c3c06b00d2019c013801b1aaa05f40b08d3b249a26624aac067004e006c0a8932b026a350c30e8d4a92734c8c36a86ff258a2592491c06900ce009c00d8151265604d469983731a8124864a3820f127121560b180c301aa019c2f1c5031af9058e99183a70daa1bfc96283ad00d6019c99a8163119622e445b85e31169058e99186ff075a1b5496283a702c64cd44918fdf12e624ec42a8920927f1f6c1ad492380d6019c4918987127e25542f1c5e3067a214c42d87db10020d6420e823b063e0ae299acfdf26461b5437f92c5117b25cc45e820f12a53f7e013801b26460eb40b181510daa1bfc96283a71fbe4cd44a5533786e63d6299ac0c301aa01ac281933525fa3d7430e8f6aa66b0354061850300d2258c46b4fdf8056006c98f846092c706040c18e4e929726d44698963125a252c4c4820f10ab0cf409a85e306b6413442a416381861b5499186ff258a0e9c06a855f0a06058a4acc999041e25620b1c0691fbe058c4b988bd12a624ec4b6820f02c23b2a7efc06b00d23fc47d58fe71e063dac0c088b7264e0dcc32187211fbd058e294806909023bdc7ae80e9030214dc46588b9116e230c750820b02c600fc3bbc1390eee01ca999cef709023c0a467d31f119d4cc61ef900a91e30ff41e7843291c7238c478532f8b221c3a996c34d07354cae45f8987041e2552991d3230abe1b5481d80d50186195c2818fc926424c9a994c06900ce3b946d481811e994c9e46988bd08de230a992c06b00d20d141cb53238daa40ec98dc02b00364c6a990c06900ce3b9c6d681811e9d4c7e035931d8bfa190298dc65908c14c667e9931781aa030c281531580d601a41ff8390a0a71424989905320894c4e09a9080a6231d6c407847f08e6002403a43ef83ba0fba987d09f02d54c3617c90b2a6171cf413a53098d5e1acc11c530785964c161a6930387a60f1a980c21d25ff0c1c13a514d89e2453441352fd9e6a11fc79c52fb8192031c97cc7210d254bde25c84a2a5eb1b8439252f385fa039486552f187aa402a977c56f0321445e0f58309222d4bb60f0810d02d94bae03081e90ee54ba628f92e788961ad2972c2ff04f54b8e11782ca8b83163c24d85c0a457083c8f0d1e10de5254691586c70d86460487d85bb25c61024397831d12a210344a68bd10d0a037497292db17654b963338bd4a5c7165420492e197aa4b7e3338bb2a5bb311c3378b50a5b713ec2fa4c458cce311296cc66718714b5e3338ad4a5ab138422584a0a4571b1463c86c50dd619943338c731876114c2b34aa7879e48aa50bca17154e27dc09a8ad8954f04bc09b8a52942f285c553813116e523c645688bf026e22d2471d2d511c604d447852d5826204bc49152d380d205d401680dca5a315cc420c841036d4b3e1e7870ea59b1b7439152cb8a2a4a5637386b4a04f1cdc81346958d2a1a5c94a52c98b2e17d2944c6e107fe4a22963c51d0ab54b161d792b8a423185402d9210a5870d2c0a0836aa583168c2b852bf87c2028c17752bd87d2106a055c05501554aee36b92b98e6a1c0295ad2b512354ade044808d04c60bc295ac089011a0cc412a82eca567023c0449016a56304c484052af87ae0d9a956c2d51c314a0e06780c1011e0224941487590ea20cc29552ab8b3a1302954ce671cae06ac6ea52a18b164a82953c13521cb43941ad52a584b20bb2951c33d025e0d6a950c08f011616dc2c2529f8c8e185294ec50b0a594a6e047808b0b1a4a3a82fc6d320bd4a6635d870ea52f142c09a92958a5a4a4e1ad92918fc620d28c6c089005a0074045918d03954a3e28b8586a51b022404682f0a5131cc4393462f8c5e1ad28e1c3dd2511277e26691c29237277c334891aa5170cc417749cb939619944ef528984aa0bc2943c6c7250d415682a889aa50b4a141bc528786f21bc4942c751111947fe35e91fea507140c26052818b4615ca6fec1af035237f293fc05501510b6e3ed82db06bd08d611a82370d6949f635a82370795485604282f70ee542d690a83e1014d125e266843b08f642d424b527b80c6087439d527989a210ec312847aa4ef189423c5275821a1dba939c4a1094e49c62c78154a4df0c140f590caa4db03940778d28a4d703dc16f80a8a4d31b2438b404d809a01f2933c64f185949963268649184d225644a8880a3eb14748fa526380b645aa930d1e11ff5497e2cb86b70e660f5438751b5a36a11ca92ed0ed0ae5496e41080189dfb3bec77e861b1db146e6263847f2372) (ReplayFast.packedGroup 6 0x353221ed0cb219211ec00a843f087a43541ba903aa67f189418390cb219211ec00a843f087a43541ba837120771bb44028880934f35043f68721134d190e06a80c300ce176c0ff864320764cee2818d46a077176c81d48cf91b61bc484386f30d7e234c323864f119d4cce2fe86149383193432789c0a637009c00d927582a2053435e9330a4970be402e876d0ee64c3439f90990c4e188c087811104e620140ac88810dda236a914c81b0f79430e182912c926b1c8446e4643a07607fc06a80c3126a190c24090618a063ab24bdc7db06bd190e0ff80d5018625ea31fc6430d5218fa49ac1ff01aa030c49a897b8a063a8249ad06103fe4c5c4bd90c3126a3c361548e7a926b191c891806b1d060104755806902660be4914924b1e1a0ea449a524b882a03ac16683250fa61d64736896300e548a60358e8305f203ac10e80691c9e0344736896303b621b4881912d06de1d5474e90a7225609d43128eaea18701ac74181330c12114c3098e7b0082087486182cd048e1ed43d987d30eae0abc74680eb05f20c94039820f1cd9430e32380c3003602a46ee90c305aa448e1578e8ca1873c3448e50b78056006c35d86b908c141860ff80d5018640ec2818e94a07704cc8894f0da07a1bca782c02b0036448a768c01108f537e6013801b037e0f440a94db5807a492c04a473d835e1cf26b4cd691e1a06b47024d69835e06a46fc497f8e9e40da4b2c69d0d2e151a48bc77f02c91de6099856883ff04cc88981ff0ef2235c034890103060604726490180d23b240bf8e68917b1b0438a48b986e60c1485b477983fe019c6bc813303fe019c2b580691aba235c0be85371a8507fe099856b117222f445c847d09d625fc23f84e909de235c09988ab13c21bcc445878d0ef201ac03480671aaa061c22981ff0cb60abc15486171ab2271c6a9477982662784379888b10ae4224480878d0ef20624107896507b6245a4e3c21d2619245e88984532452271c3368916917304cc4f0847d0de6222c42b847f00ce4d3c88988b91a9525ee099856a92eb034c068836f082636d24b9c43b092525be0f0927492db034401392f1034925ae06980d1083e104a49ac91d126a09044e649538fb60d62490c6bb259d23ae4758d371a4606ac69a48eb91d634a40d68d6891d706bc0d48d26917b11fc033853700d2356c69f864702662784379888b10ae22e646b877982fa178239ec0950ef204e2099c1330dfe4c6c29b931511ad04ce475816300d601a446b873d0a721b642af88b9124225b44b988bd12d617844298851105a40044a980ed12ea40ec99d85c312de4a740bf81331d9e3b24760861d237125d64bd90c320d9254e45e897312a60344035806900ce41846c08d711af2354430e8373266625d24b6c02700364d1c99e934f02fa24ec0a883ad12b3019c6d4847d1b6124ee0338958924324ec4909347267925666a5847d1a851cf646b89590e7a25b40b0893b11730e9c45c496d92b225b239ecf0512b223ac0b188bd01da0354068806b00d23b347678ec91d82175c263861d0e7a47047688274a383005c00391c09da30c1c1828ed10e423b1a782c95911d601a40338f05117a3542782c95911ae3c140b0896ca6674ccc6bb4f0592b2034406a8067269635fc78285d7267e40ea9a5c95911d622f24acc0d111d6235c0b180d526963c142eb903b268e4cf44ac934f02c20e9c49053518e420e6a9a7c06900ce359423e8d5ca68f01a4241847f1df606047b0533d80ce360423e8d7892ab1b5481d494d87aa2552475c8d7004e006c9a386ff129a4c944758151262b01a4033933c91d701a49a386ff00d625341c883e3262a1cd40b186b701aa03442af85d7269e25cc4b6897b21ce227442b908911d60f6c8cd534f9f96019c23f8dae929b4d1c37f8163269e25349a8847f00d23b940bf85371d214d469a7855f268e1bfc39a86b701aa0344034893b12da058477485d10b1a41044b9806911d6081c762494da69e157c9a389a1129a058437f806900ce356a9a7d31b268d05660ae815921494d1e9a3934d8db60e9495c53478e6a4d1c1d7934ca697019c9a58feb090636ea9a6c16300ce1c047828fcb269711fc23e8dc4a69311fc7e5534792764d1c03492c5075e3c14774534782c225b436c92c4a68b04d42985343a2061d541388858a64b1b6c1d09324a66744ac321524d87c60e6a782c0d501a21b64782506180ce083c6bf4f058daa175a0b1c0d501a201a4033816311ae3c142eb855f20c24934999933da6324cf469f806900ce4d060be8d5aa67b01a498c80671ae94cce013801b029a0f7c0a85319a63206040c18e4aa633399c0bf8ec4a49b058c46b80d101aa3c142eb855f20c2030c98c8503249924b613d878502d923f6496933111f9493637f806900ce0ebc9268d7d264735840be8d46a633009c00d836302a14936034802700364c64765817f249a39b2830c0d501a217542eb855f0d6e4cf437e90610056006c22e531980d2060499988bc9e0b235c99193190dfe157c782853726693c169a083af1e094d060c08f6d1ebe12044b68161267f0e9c49d5323a6464c6299ec0d50186140c990532391ae019c35b80d50186009c00d86ff0dfa4cec6df9335264613fa99dc3af004e006c782924d26713c160348f051df23b3424088bca67305fc0c08e6ea66b))) (q (q (ReplayFast.packedGroup 6 0x1743a380f313491d1e3a384f4928f02040438d230972351221fc23d08fe019c08780691a66150c015801b08c210fc4db855d134110fe11e806708fe043c2ee8d36847b08f421f44b7843a09ca11ec43d021e167c0158027003614dc22e88a7029a1c1437e856723ea26b421e80270a6e006c0a8836500561184087859f08ba229c37e8567131a185432384b70e5e251c4c8823d13cd263603486a98d5e1aa42ad4947887a00ac00d853708ba229c37e89e10a6e1b04878898c903b034401383d503491de60c08946896f444c37e88a6887b42dc06a80c30056006c25b881d132a117425484bd0ef23a44713843d0a0526ee41a87e306bd10f60338da901c217cc9948f4d0e1e37e421e8f1c8ef31de440e8995262e24ae2f9892a8ef32074015801b132a1174259810f01aa030c0348e4b1d26150c28193151186467c3bc88c7136b15bc72b4995903a043c03485371d22392c2a18e6700d2392c0338d3f01aa030c0c088c30aba140a40ec067103a14dc4b6cd3f1d2211fc74a481d80ce043c035806900ba2074269896d1b5a3b9c7cd848103d2150c7ea8f051f064c847a7804101d201cc3aa88090efe05ac438800d002a4d0c23d496d821e207400d84b700ce167c034802708fe256469f8f0512da17d438386f902a2159c4ba836692db25b4495481d821e3a447e48f4d0bba20724b6c6f90ad520760338da9265220747a644b78e0a14d44b684b712563a424b6c0670a6a1c144958d3e896f00ac00d853508ba1c1485b858f12da12dc2ce84bb0e1a043c2cf8069004e11fc2408e951dce3f4478f8fd502a6150c2b78f0506ce26544bac6b30d5a156a4afc20b0bc9251e074843c926b034c06887370e5e104a46ec0eb05f221643b78755000a01ca451c2212165225617f90ae90fb0be40ed805d06e6105c13988a3212d190e44a90ee8a9f165422e446d85f2087416a87bb012e11b43b287bf04e90d8e36390d320c5043e2a7810f00ce190c43e85eb0be217cc6d78067198e0d8a453c537263521f6321854f021e01ac034806700ba00ac00d88dd10fa229c6df8daf1b8a36546b184c70dfe14dc22e82a90ace4c6c6c585390e6e1cbc10e89751afe076c07882af1b420be413987c10f7e408c865800d02d9229e08788a70a9d0d8e387802700360d8a488c19d069a0f1a43ec0670056006c23e887d1b7d2376321854f021e019c015801b1b7621f62f6887c8997017445088db1186237436290ef1102400441b87190e2a151c18283730996144c858481d8056006c230860901d201ac034802708fe120c7728fcd1f2e076c7828f810082087488187570eb61ecc3d78249042a0d5c8ac46438a9e190c087881d114f17b449a436386c60f540a5485d9e9e11fc7a6481d8056006c42e881d10fb14dc488481d8be6207242ec85d00d2009c00d80e9114e3f2c77c853703b605440a68365034e21f47c348a790ba11fc24088a70be624d629b892b8056006c488d31b08b9229e0748069004e006c7808ff10a6e076c782814d1f16069c43ed0d722052176034802b004e006c29b846108ba05440a686b9266217cc2f6881d03023be423f8f00903b3da423f8f5e847b08f4379454f8c8626da2a2c3e1122114fe44187db20c5043e087843f80ce350c0348e4d1cd2060446b423d9106088e4168530821f0354061810f08fe12041118ead22b63ac2111c10f0c86088c98b847f00d2393c46581811cd9088e087848108fe01a411e854f0bd63a5437f8e6d01d2258c0358e8300d2393c46188a111b611bc29f854508d61bb44408223087e0c1c1828eaf1d3a1fb449a477981aa03440618027034a0f5486791b68c4f1954230454fa16e01a47558e510be217cc737933901d2154c25484b30a9e3a9c72e84cd087625b42b68581092614cc40e8f050eb2440c73e455381aa030c280454f81d212a425e8ddf087b06ac6da423da16e01ac034805d0056006c2ae823d1d563a1472885f3245e3c147379339096639f407491031142467c7538041043a1d5c4b6843b1cba043439f423d8aba14e485b80690056006c2d985eb1c9e3c1422e85ed1cf625b47368e5b01d2258c0869103213e21c2087c10f047a1584099423d821e019c6a486430a72019c0358d3b00d234cc65a8d3f0056006c2a78553047a16ec2d985e70bd617b469b8d4703b603c449d84c7245e269c4b6870f1a6a020c086887d21aa35041b7896a847b019c0358d3b00d234cc69f80d100ba229c46589bb262e351c49d84c708fa269c3bc885d267e1dcc6a687d5213210f431384690dda222c3c68189055e34f41548d39047a08744af8273082e0dbc8958d40847b229c02e841507460ea41928947125608f411f8158887b229c21e89b490bb019c0788d368ef301a40338d3303b634da21ec0671a7e269c0358d3b00d234cc65a805d267e10f46a6833b0c5d043e0338d490ef2019c0358d3b00d234cc69f80d51a6e076c2f58d471276131c23e80f10dfe043c237853f0a8a21744d3843f0102021c0418d231a8a34d42bf92f6934f019c0358d3b05f226961578d3c90bb019c69f86ff00d634ec10e8225044634e442e88810c26183437689cc887f076c8594223844a088c402410f80ce01ac69d80691a66017445289a5267e10fc1828373219643548648015021e044423d86270c4640ea21fc067134e) (ReplayFast.packedGroup 6 0x1cc3ad87af042a076c0ec8eb88997167c0358069103a070c2d985b71c2e37b47138e3703b61bfc26548ad932a043c0c181af07aa22b265ac1ff11f126962f489a5132a043c0c180e9007e01a403987550f2232d477b8f230352493a65ac995021e060c65a49a5932a043c0c181c3134a32d471a4cc78bd2265408781831f9232d60ff88ca934b043c0d781c3134a076c4ca818301d200fc03589a703fe3e9c1dd83b51f6a3f7417f912c934f076c074843c934b043c0348ef71bda07fc4d341c38186006c0e189a4934f06bc1ea88f88bd301a44d381db03b2077475c8eef076a269c0ed806903be3be467185e9262d269e06a80c3134e140a4f3c03f223927865bb81cc934f2654087818301d200fc4ec89a6915317c445449d9a23a1eb24d3c5db132a043c0c180e900d601a410a81af134e385c6b48ded13b20ed41dd8e312322386a4ecc0d1034e009c08789a71ad206942c581af199e22a24d3c1a9034e034406180270036029c2ca89a713b20694061801b014e12d42ca89e10d4a17ac2c049e18186006c05385951151276667388a883ff17740ff49ad835e26b24e9c0c300360b8405249cd810a088439f49ad81c602522a7c02b0036164c2a749a78186006c0d389a587a602924d0c1af22d9265603380691aba043c6bc899182fa235a39ec04301c61cf24a3c61d05f203bc8e6847b0022005c986493b81020be40728774926b0f046b548a98be61c3a453c06b0dc6190243ec37310d910f60c08365a1ae01ca124c75500e508f616a8096821f043c06a80c300d200ac00d843d047a092422e853706ca21f423f84811ca63ab42a184ff245e230c0c08e7090fb019c015801b08ba14dc29a845f216e0354061806b00d234cc69d893b1a96150c6a3861d09fe48bc2b185f3133e1c3c407d31f0bfa0f3c372861504ba0ec21b2c02b0036092422e8537021e08f406a80c300d20d94407847f0a021d9c727480f86ca006c015824900ce117429b823d021e01a469987678a8626821b2c01b0056092422f8613087a1bfc22e85370a6a14cc11e90b7021e167c06a80d3018601a42ae855b09fe1b8c37386df0ece0ec42148691101e0d944e9480f89a601ac034847f1c9e3a0c73d8e8d1d5e07a410e80eb0ef30be431288a921651d9e087859f00d200ac00d824908ba14cc2ad86ad0a6e117c309843f87a20daa1b2c06b00ce34ec3128d4c849310f421f8537004e006c0a8836500561184087859f0ef2185437f8567222608f445388ab049224ac3b3887d101d24ae034806703be07a46a8487d8ece10fc29b843d004e006c0a8836500561184087859f0ef2185437f9113114e22ac124872f125608f432a887d01aa034c0338691126a18944a389d8926b370c0788d8290fb01ac0338d9301e235c2407c737055e1cbc29c85db004e006c0a8836509a60354069806b00ce017440787750fee16bc32a8691073e24d44a3887d0c4a1c4c6c8487d80d601a40338d971ace36346d28d831b6e087443e494793ae48644c4480f8e5e009c00d8151101e0e7c49a480f855e035406980671b3e19543484767821e10fc29b8027003610f40a6815106ca00ac230859f0ef2185437f8567135a16742cf91f4849308f423f843d087e009c29b801b02a20d940158461021e167c3bc86150dfe444c157892b06ae1824269806b00d201743b380e903be235c03781811db63b8476a82f9043a432c3da82488ecf043c11e84a9087e14dc013801b087a05340d3815106ca00ac230859f0ef2185437f91130bb6159c29c892b055e1d9c23f84d300d601a476592fd1c123d1c0f484b9139a10ec7b2476788fe134c035806900ba020401e80e1012a1d843b387af101e3b2c97e8f471e5e07a4236480f80d601a402e81df042a21640c08edb05f23b823bcc537131a229c37e8566887f12a4087823d09a610f485b806b00ba10fc4c88595132a150c4d2880f09023ab474384b3097a17cc7548de11ce21c3c04380e103021de445c8e5f076a3a7a407c54303d2176c26980d501a601ac033805d1a8e34ec4a38d4b096612f430e8d451a4634dc43c80e3101e432442590cb0b5e0c1c388868f1a99269621e843f0c8e1bfc4d2848b102e222437989e0934b10f437f810f047a10fc4ca854303d2134c03582af134a269c25e84b91d063a347528087087627324d3c06b00ba37746e78dd30966376c6e58087030223724d2c4d3095226540f482af0a8601ac02e808101c2269425982a913ce39fc7328e77134e06048819343261d279e070803d010201ac02e89e7030223740398e750eae0b543b1809693cf01ac02e8e6308da39824d3c05d1cca3a2c73b818110f244d488149a5934a3a324cac067095201a46998e4f090212f47298dc71c86077c4ca82af1c91265603480671a66038401e84811ca601ac723805d08da0aa47224991887e08f408780691322150c98b8e4e932310fc087823d09a610f40358069132212044ca86ff262e393c74181e9134e377425c8ea508760abc7468087139b0be4075848100ba2374865806f2192492c23d801304de43524d3d317095226948914429885610a24d2c0e1007a01ac741805d08da3c324cac0d5018641824c8c06701aa030c99d443f821e08f4269843d00ce11fc23e8d4b087e114c4c885db203526460338947134e01a469981e90952)) (q (ReplayFast.packedGroup 6 0x25416881ad10e60aa47888f5907823d02439cf2b1e4e0f04784477d81021df21b8c47f090200fc082806b00ba3ce47b583711c12020407082a91e5e1df610e877d2206119c923437186e20aa4797437180d63ce401f805d043a0dc425c82af1eca3d1c043843b248e07323bec21d0102038488187550efe429c93d816708d202e413a446b90ae17920b1c10f024e4c540b1426d8aba230a0b1c16300ce11ac6d6895903f6131c08780691ab604140358d8f01a60344061805d1aea22840ed80f103fe232c3be8783234a21cc0b38da706de119c2a18daf04da02fc3d78219042a10540d381a9082646c46b5426d9142019c0348d5b020a01ac6c7805d05f209b46ce8741008e0a946c4477d80ce01a46ad81db00d6363c02e87ad2196085418282ff0352369c49a8d9a88d7035406185030efa12a4087806702c61104698804300d2356c0828d7508d6076c4d685390eca1e0c0b3477d81aa030c015801b09fe11742ae846b80ce01a40b18d5b03f6230c2a185eb1b5d110606a80c3219d058e0b180e901c2035406184410a0212f4701444182c603a442e4371818600ac00d845f01520dc430482cd0efa1ee4123443d8056006c25f89a482c7043c01f807302c6043c03488a10eaa1dfc3ab81fb08fe00fc035805d1e9e3b9c7cd887303b604140b3846708d610f439f4163821e01a485b87570ec607ec23f803f01aa030c45684ff119612a425e88e30882167c0b1903d119d238e76289ad1bd522b63ad87af021e01a42ed85f30be217ac38784411d8a3ba40ef8215035e06a46f581c31d6d110608788a10eaa1dfc0fd810508823d442f4c1e90923150c0b34441821e04143aa877f0eae00fc0fd806b00ba21c443981db08ce150c235873f1f3a10f6136885886e3030c015801b014e11740d3843c85cf0b5404941fb932a043c0fd8f4d06e23d1424888ad05ce11042f48ceb01aa030c2418f5d115213fa456c0c3003602a4220c4410bd30abc7b0449180d23b240828127120200fc015801b1c0a038424885e90eca025425482a11e5a440c3ab909b027214a422e45e99c0a0384093890113cd124670280e100d23b240358f35024e240401f8d6909223d5c27ac1e7218512461e08f3f09220b4c1508f2c892301ac79a822105fe038488882c086e3043c03481fb1d9204140358f35024e265448081cd05f21d543e3877f234a3d5c1b884911c0a35a41e092451e7d1246087899503f60dc40d38127120201ac79a81cd0eba1f5417c80eb0186006c05282cd064d110624184bd1eb90dc60348ec9020a049c480806b1e6a07343aa877f234a3d5c3ab87b321361d8c075803f027214a41b88f5d0056006c22e84a9097a0254702437180d63cd407580c30056006c2418f611e0a11742308f2d0952182410e8095048e381416682cf097e029479f83c105c70f540e741fb821e265401f806b00d203a40c185e903f60dc417180b90176076c0ee8ee51db23bdc76f848303fe073477d87550eae1d7c37f90a7213620a422085290272004c0848273250e236a220c02b0036117425484f485c72654087818301d200fc035806908823e9c77b8fbd020a0b8c0e64441932a043c0c180e9007e07fc1b2443d8a5204e21b8c1fb132a03a4087803f00d20dc40ff843d1a663b9221ec37103fe265424181fb021e03a401f8d33087907fe2ed81fe887b01a41578efa86eb076c866437183f617a44ca810f00d23bdc0ed8105030603a401f807305c710f43aa87570bb61dfc84d8871027214e4294856483f717a44ca810f030603a4061806b00d2006c0d381af035207ec7d38ef71c6a3c8c0ed80a5059a0b8c55582df1f0a3ed4881821d05fe4492171c0691dee01ac7d38fbd19ce073489687551fba1f1c1e092431f6907ee08781af034e26540c180e9018601ac034805d0036120c45682e31dca3b646f68efb014e029425c82cd055e3bd476f8ce7010e13140e687550eba21643ea81fb06490b8e0d3810f132a120c45681af05c6030c035801b06e23e5c70b8fa9014e029415784b91f263e9404384c506ea274c1e08f731f460bec4484375855e0aa4175437183b6043c08281a7132a120c45681af030603a401f805d11c6389c71b82af1c46339c0e6886d225a1d543ab837506e238c43bf83c110e2386c04291a3139a216428884910bf611024d2c53508b9238e0688027034a0b8c4ca810f024e030c00d80a7014a163c4d28aab05be34d41b68d07198e1c3c47185ed097247a269ac4831a7612e41578d351f123edc0438d389a77131425c8d35855e3f8a4d2c9a50186006c25c80a6934b339c061801b014e034401381a50b1e076c0c180e9216e1c3c69a89a5099213a42628fe10bda26da69ac085010e3ecc1e0912d1fb5339e17c830505fe3eec1e08fae934b076c0c180e9007e017485548ad8352069c0c180e9018601ac034805d003635a478b8f1d1d723c9405381db09723c841578087098a3c6c265c1cd05f24242171c5e9132a043c0c180e9018601ac034801b0e0e1c344d285f5115a339c0d381a91a6a120c2658d691e2e029c05284b905c60ba47908f191e26021c2628eb91a730bfc4484d359c6a070c7914ce78bd226942ed8995021e03a401f806919ce3bdc699c1db0879339e4ca810f030626942f4870d0e0e17d445685db01d200fc03484830996) (q (ReplayFast.packedGroup 6 0x23e2122c1ff021e06bc16a8545196908960348127007e11fc24093171e060aa476a8ecb12c603a488187550eae1d8c13690a700d201ac76d821d05f209d423482171be2070c75d8083020e49ea10bc1af05cd056600c816303f6043c0ac8217044a42dc45442258bd601a4112824503b207740ef8ebd076a3bca122c0691d9a07940f58eb5076a3b1a112c481007e17ac034806b00ba08947608ecf1d9a110415784d31bca3b0c04080e105f21db442c87630f661d5403982a91d7e087416a82e7025e0912112c4810bd603a40c182250aa601a4035805d088212cc6fa8de71be637bc15784d3010e132c6f44225830603a401f85db035e0d9210bc15900d2019c00c8cb71152110425a8d2500d2019c00c8159196e07ec0b188a90bd6358c49584d31aa217c42ed810f0086038c0d783711aca0f4c033801900d201ac6aa81fb0c3a134c65b816301a6030c10b8d53138e35642148338842f019c00c806900d635540fd861d09a6058c02e82a11ab2251c17c930d0a8214ec05f90ad0686089434f87af0ea2085c20b837886e3019c034806b1aaa01741578d5905f21db43b182e70552354a0acc0690032019c0ac8d6102c607ec85b854f269e0abc6ac806b1aaa0aa46a9821d07321c3c1e9801902b207ec85b854f00d2019c6b0847d02c64d3c37f810f055e35640358d550552354c10e83990e1e0eec02380f305f2131c02e802b003611b469282d5123a22c41b8890d245e15742548461047a1824245c7650f6a091a236c3bb018601a4033805d0036070c0548d4f0972041c6af8d510876076485243bb80d2019c04280831aae0eec6a7439981e6131c033806900d6355439785ed1ac624ac1cc861711564c321ccc06700d201ac6aa80d501a61a443bc8d6686e30be423784670d8a4c3413a86ed0f7a2204445873f106e1e34085818703be15220acc1fb003201a40b1810f024e11fc2408f030dfe3b2c4b180e9003207ec240806908fe3c0c0b188db02b209b61578ee082b3228400c806903f611fc0358edb09023c0c087803f02c6017417c81cd0eaa0aa48538ed5043a427413a86c708d2188c376873b1106042c0848876803305642f1802b003616bc31381630bc61bfc08781fb00320e64323826d0916205c44488ce84db043c0fd81630032178c1cc806b06e21104157846d04da17ac2a9854309523cec7a48e0b01d61df2236c10f03f6058c00c85e307321bfc23645af82c6178c37f8647003207ec087802b00360e6446d932711a614e436186ed11062224445882d102e215c24585af04da48bc1b888bf0966467c49188c68b5f17944654399a16e041409380d5018601ac033805d02fe35c46be8441055e34a46b9804324da16bc27f84a9073116be033806b1ae20be4040805d0bb622a42f5933503d2134c2a1893b21aa1fdc1b783730b5e35dc388896a8bc700640b181fb021e049c06a80c300d6019c0ac88d702fe1d4c3bd87670bc635c46be861d13ae270422984ff0aba17ac4cf85432669178e0bf880f01aa030c03387b70bc5203e0bf877b0ece14d485b802b00361c3c452880f08bd22960bf877b0c2e03540618067114a15742f148a5a16e05fc3bd85350ece049c035806700ba15a46b88d7d088212cc2f58d291af64cd445684cd10f207a46b9881312751dee85b80670056006c230845d114a1dec2fe931f114e1bdc2b348a58dfa15ac3dbc5f31af91dee03580670ea61dec30e8d708ef7262409a813111f91d9e2b1855f0ece04ca3a9c0671b011d1641688530bc911b646588cf08d711ac44541599322043a09dc7530e29006608789910031039e02189a0803307ec23f810f020a058c03380e700324cf469486ff055e15ac6b9852901e604ec25c84531af6021c21d88e303f611fc033806b1ae20be40b1933d0dfe043c082804708d904ee033806b1ae20be4061802b0036117c05480a70c12184c16681a71ade011c10e82470f621edc3da90a70ef61f4c139813b064a0dbc1ab84150761006607381fb02c6043c2a784c708fe42dc061806b00ce00ac00d8d71267a34a41578d7301e60be400c845f0152029c91786090c260b341f08d6f0e1e011c10e85ed048e35fc3dc8543114a4baa00cc47f00ce4cf400c804711c50066033847f1a5212e46bd843b010e01ac6b8933d0dfe0abc6b982f901e6131c082805d0e8a114c30985671ade14e410e80190e7e05643de82728e8b021c033806b1ae20abc6b982f908db019c0358d7100ba196c30b82a90e8a35ba073c10f03f6058c021847f00ce11b4254933d055e35cc23f933d00ce01ac6b880e700ba235c1ccc39911c511b6015810f03f6058c02181050036117c304808108fe01ac0338d71267a184c1578d6f1ae6087417c82d5048e1ec4853927b08d209d21ccc21d05f208f4236876502ba0e6200cc4c7020a0354069806700ba35ec99e808708763c141578d6f1ae6011c10e80f305f200643b7881303d2079c93c847b1afe35dc6c1861725f11d1610e874492b317ac49ac56d0ba124062bf81a491c70aa46b748c383b603bc3b744b5810602040428067096a349c1dd8d2c896b020c04380c300ce006c0e190b5096a35b23e6c2c10f9a4852456c0d3018610a438783d3067121ce35c90268efb07343ab8763007e025c08281cd0eaa1dfc8d287570ec6120401f805d0efa) (ReplayFast.packedGroup 6 0x67425c81d09d730d3475bc6e5072d2a6e75b866515353ade75b8afc93df04d44f74e479c8e3fea54dc66d15353ade3348a989d6b070c3454eaf812206ea755d29326253aa60c581b4972720d43c78188962719a45a14b1196222c4c3368b929d4f0e9c3804b118cca19a45884ea58daa1c8a59bc33d06b11dae2c883d50ed52cce22492e6961b199c3348b368f6f0f3c69d477d8cd2199c58647678efa1edc3b383d5033a05440e94b3196622cca620c3cf069a0fdc1e34b498dca1a2a599cb490cda19ac5994b49969219bc6204c4996a619bc6244b318cce19943348b308efb00cc01a877c96df2c4c3378b6e9d3f04dc6c64e9d80a6029a61ac6670cca30d26c6c6951b1935fe1f48d7e9d1714940d185829d0f1ab44534e8581220bca73fc4090dc21c9a73ec5a720e939de371863a9ceb0d3491e4e6f9cde2e4c3358b6e95a319943338ad09cdf199c3328b6c9cbb442c44f4e5184b20baa727c1a522e51d3e3a787269c9b1e7c3fd4e47867a43a2722c13720e538de4ee8665139138c636f86b494e7082c1028a729a6b0f6469a4e179ab61bc26afcd5f0fd9382e84186f29bf3193c5b44a3394662b026fac0d9082537ce10589fa9be308146f24ded87b234ea6f4cc2f0cca309a698cd311959379e3968c229bcb0fa49304dc3986632a43258ca29b6f00d401181509b6b19946414da78cca328a1aec33d06b9369635b92509b4343cc3784d9f826a43c26cec6cd07d21c5a395c4090e55366e39792cc9b2f17e4361903a8e571b843954237846e08a430a4d578d82474c6ab4d95a0ca1c5a6c9c3951b2307b408d81a49b1b1bc46c5c8831b131f6c41689b69b071a742964d7f8e9a418a614c3fd185135ee44286f29aef082c0dd4d718dfe35d265bc331196d35be3398c2c9adb19cc6484d678ce631826b1c137026a28026b0c449006a1adc36c855b25d20d340b94d5f8ce62e626adc97b1105355e28592c09aab00e41aa8d538a421ad26a8c50b23a241642954d4f8a4205bc90349ed826e04d44f64d4d883a295c3774d298a1234a25efc66517bd2fae3328bea90a3415c4284d49826243c26a2d08d0a61350619a82f298531cc46144d3b8d6e487269cc5f90ce6198a69ac33105e51d1609b820b0e8a4202694c1371a5134ce32a86149a6319946504d298d8a423a29fc53f1ff5349e7478e9b0e263a5a692cb09026e31a2675d04d20c5339e09a813713e9331e12c8614996f09641794a33840e28ca65ac20b0369275e4eb8b049957279c5ff4c298e521c9c36e84ca98471b543934aab8416300a4f3c66517ed278619982f293af199457f49d38cca323a4e6c66518b927065cc8673174126de83e852c935b22143d049a5972a19945ce49a181da45324cfc05b2341265612d915c9323044c893498981ca42f24b5c4e124e5085e077821681cf038c073493b81da4c42495c08125e52476031926e921b03b48dc490183d246fa47ec4d5235508f6022823c91f3079497748e38d764b2a46dc4d524ed1926324926691af010c8de45798a1e15e2469c3d52411223e078888e910f03bc443487f899a21fa43dc30310f521e603288788ef316443bc469f8b1a1a7a0c6c1f10319233e0f889009197010c4d648c787d241b245fc1f7225522c607c90b4915b16448fa48ab823646a2431c0e110c5229e1e790308c4f1cc43134623868e188a452c3dd256d22860f891ac90ef1cb482d47678ece1edc054481d80a609a2407c44309411ede01080230efb0b2c06d84a08ef718942364779833a16123b5c19d0b061acc1e54767818e0324165803709411d4e827835a8e9f1ab41e2471b8e9e3ffa34fc19d04891a2632c86888d170d341c94689875e2552313c3ff25e9188e1e883c48bc71dac0018011236916be42c801108e509de8e082768aa71ac4320454f8302430a2a2c0eb08d9150635983968a770d1c1e883c68997138425ac3170d1911b68e0930a8883138c0fb87210ba910f611092e48853170c0aa43bb8e5e1c9a1ccc379193a19ac62343798cce199462143718d9e1b143658caa86cb0f2c16e9032868730a49328c2285cf0874182827284db03d48d942458a2e160a112c6b5221207fe302803883f71b048038714839b104c1e783ca838708bc81f418d89be15fc2ea4163823643720acc2270515043e34480db0d15035687c819080bb0154052402b809e01f200dc62525fd00660348067003207ec0ac801b1aa20354061850308fe01a4765401b831a0564034801902c607ec087806b038600fc23f84810306006c254802b262e3b6c7818df1055e26b44f08ee08057006c21e80d50186140c25490b7030603a4240847f00d20354068806b00ba3b6c78184b9055e1c3c77f8ee1010e133421d82f9039a1d544018859092607740ef856d1de23c0438d85d48037060c074848108fe00fc03480d5018601ac015801b09fe3b6c781845f0c12184c1578ed51dc2087488187570ec61ecc10b824722a637c20e1c067003201a40ac93171ac207fc4db418d82c605640348067003207ec08780d5018608946a881c31ac213fc22084a9096634946af8043035e133421d89ad0ec21e4440184930ada20746a7810703b206320e1c067003201a40358d5502c607ec08784c7269e07fc07882a91aa6011c10e82af1ab20be41228d25038611b46a783e10352))))) (q (q (q (ReplayFast.packedGroup 6 0xebc7c45061828e0da2068c0d11e4f3c9c33486651695411691385e0a067168c2d38c6ca03f231c8328b3694bf168c2d38a5ea00b49f478b4f8b875e10c2795d06b245a0d6a791c7db0f153aee396887709c6308a61bc021006605425c6cf2b0a912cce26f85d0965f138459984a68a4f00dc2934b17a1f241ba37dc59b033a4a3a11bc1270a6104ce09a8ed881a703242eb40d181a6067480f8ebb01a22cd4069819d07aa0d1c81990211e2e00a411b8fa302661bec6244a07a00a1bc2069c0d3166a3e8c396901e931b1b148ea452f8a160dac093852e81a303443be489d823e05da295cf2b1fe9094e2d08a64846f1bac80f40d381a6407a115c51f0d6904ce1ea8347219a0664526908d20c21854227900e81a719640688a07113a167422b9283089e034c5c68fbd215e22747db850b0a5620ac82b8fdd0b4642dc099818b0455034e11b83d5068e188c1e581ef0332094c8108c5b074200a4069425384a62c5c807489d81a21df47de856507aa0d1c5268fbd113a263422e4b17a64a034a4c6c51f1319034e1ea8347211a00e484280d30826188a4c6c6b90db2263435a4a4d8286099c1b54a0da3ee40da503c0d11f7a1cd47d1877d0e6a0eac1a9c7010db21592068c357203e034439a8f8a81a33ef406883530b22067421485648ecf0f8c6f345598a1e16848224353a03e03447de86b90ab21cb47d183531f6a2cbc58b86670cd20cf494b8a0686a7034480f8fbd0d7215643968fa3162e0cf45978fb506a619bc49188350fc60d6c09a8a0c86a70cf45268135252630dc285852d026a2932068d01f1f7a0f5487980d10b2206743b3859f026608ac1a940d1a112034459a489da1ae3c5a068cf2321e63e948768fbd08ae227406850ed9e4643cc7d28fbd07aa0d34866889d83162272791d0f31e463e92844cb35203e1b5c2fe859d08ae4a0c8444f23a2162cd47de845701a2062c8578fdd1f6e168c85b90ed1e450346115844f01a1442e1ea834d219a062c7de90af1fba3edc85b90f9908a20bc49150a58796485c1e3489da15e3f747db8669216e168c5a7884711393c8e5ea88c717fd3c6632c92c49d5704d475545598e5a0f541a684091e323e1473f88771e46411c2ac8e30a07b0c8c19080be86a7429481e40d181a2034c2098352a1e7196480f4ebb9d76167c09986590457167422b9283045543a618583c4a0770ff481d503f89be12823b3c19d0b221d9c2c2503da42248042c34bb1850219025c2c229207d2dbe2cf87269637083c20e48318ae22e142bb4823904620c258bcb170cde199c58d4b17976219a458b4b3ba07a1bc2597cb2f0cde199c59d4b2f986e19a4597477d8efa2dba86bc021006e1172867c04f0571433685290330c2942f635c85fd2475355e2478d56a16f142c94050618c0217fc83050b58b8622b2844c44f211108ae1ea90a50c2a113c1159060a113195498f90890c2942be63286691679407e7de856a931b06640ca819d011618042ff901f131a4182852c6b10c023c5a1a9c3d5078e0f24012835321093aee75d8778a12f137c2eb5091894e1302012c08b004a420a11bc2372109423e82d83c4a0a7169c8295085a10a4182846c08b005e3c5a844c24f20c141f636086c70d862f4a7c5cfa316692e2e26f84e11d492e160c5907c96ff2dfc5c585a117092dfe2d385a316fd2e367c58b8c931b17544c6508581a60b2a841c3c70792023482d507d8b3e3a1a83ac08b011a0f22830c3d520b600e40cc8f16a0b70d4c1aa8038a0b3022c04481d2a0770f241e3808d0d5a40ea743ce87200d41461fe8430a07f0c2c165503b8e620ff482883c920630c5c3924f19869a10243708f190735406e1e290470d69401e39883fd0e4d3f8e229880e9fc31ae41a986010d693f76657866916ad3f6e14787009f7b114c59ad2dd0cce19a459a4fbb89d630ba7dbcc870cd22d02624ccad0cd22d52586cb0d18913ed696e8fb38cce30f27d4c66916393e9e37282870bfa195431e4fa59f16324a45ac8b50e2d3e8e35c92f09f2736741f488b49f1719a45a24f238db60d341ea83c5078e070c0ca81991e453e2632b92ba9f0f0d3420483c69f0b0d3420483c49f031fec20e47678b221dac75d87669ee700e41a982249ed319644aa4eb5954e0fdc75a4f59825e0d7a7abc5a721113d263ed88389e5720ec4224ea58e5a3a9276dcc9d0c9e30ba614c3cf18521cc476d4f27993a19b45a84e0b9c160d7a792c20703692c963368b24935b26b40da4f2382ea0e6a790c3e921cd35fe09782051afd3c6e37286050d693c660e183c49e2f0f2c1e3831505953c4e19e90e48bbf13ac2ef4f0d869a238a6a6c20b1a991d4e19e812f0ea606e2784c05908bd3c16300824f0c291da63b480969e031b8c35a4eff81de271a5d6c66717593bee10592bc9def42140c591fa9deb1adc1a686db0d693bce1a683cc838b07141784ef1826a14b2777c05b08c1227644e87158ce61b2438a4b49850e2d226c6c1351b193b8636c86b4944304c45104edf8d421a8c31d4e4f834a393c1e44edb87fa1d3a76cd2930a613b562d387149d9b1b6c1d283929d8f11bc3268ec69d93068420685830d561c9a763c6f1111221343144ebf867a1b444024c5b8c2a115c8f94b3996723afc3368c5a9d7f19a459ccb390cca2cea75ecb3705ae106275dc3d50b1e) (ReplayFast.packedGroup 6 0x59a9bdc3db03a14de626f857f09454dde756847f1d454dae259936aa6eb15b40d253738c26462a883d107064927664ec8218a6e300f403a536f8cca30ba9b6c0c501b214029b5c4d9101d392600f936a9ab307d40bc4d3d9c92356469e47c9843e0b3c3e4536b806a117a490c7370b2624829b4c17d1ba94d9e259850095eb2bd44fc820f15854d962fe86530c29498608d9260a6c7012c0a8536182f205dc062801f00f92fce8e684751593004455fc017216528ee2d38a319462083c10589f0946328c41038abe940328045f98a3b040e2b22500ca0115f6081453d4a01841e082c50046818cd21a029afc443207d34ce2fe8d32a6bb0184031837aa6b71dc415a53598b1616dc2c1535783e605e29aac135127d0fee1e785830b0e137c22183fb21051c6e38d9036a317016c1344367875a09749aa83670e0e462c30a53558d6218529a9c1310a61180e3018640a69f051c9184b93972614c21d0c34507410e761eb839d23114d2e02d92508ecf167c3b3841aa68f25fc83d50db8d9a436a9a1c6250c363f322a2c2f90a894156366905520d94d0607984f2a22b017c88a513b81fa019c0fb913aa67f023418980dca67b133421d8472a677041c0ec818ea2c307a48b04e498306060472442458b1a091299cc731266b0f6c998c6bb23352dbe1f18b6ea65303ac03b53278d9641548734549820a144c2a4532584e218aa7e2cfc50c4a3f02990c19d263f0f541e3531b8dd615a298cc3e321154c5e19e92e8a10f14242a34977803225da282c505210d4c5609b8530a62305f420d530f82fe05f46c0530b8b1a1c3a923d24700ed4bfe18b8235260d32de1ec8cb6842f010c10b51b582fa46d2828c73120a145b62c8916c949b0f7c526423d81ca08f246bc0e311ad308e3968c22833716440cd525d87a24972868c2f921a122e603188b8a163018485851bb83ba46ea863c62524f2431c13c51b583b6493a7c0c7c10eb601cc00382749277060449d847f204621c400a8005236925be041896e85b30b6416d8f80865b0cd419680dca5cf1cbc2c592e6a5fb016481a814c98471b54391831d18454be6025807ca43f0f7490f52f78dba1a1c39252f387ba1c3a977c05908b94ba609790e4a4371cbc90d44038806100406e52e78b6e17d2828c3cf20a14b9665686671895350604c8d40a5bb015402c81caa597022c04481d0a583022c0478586a57705bc1cb52b7a402354a956c08b0112072a8b8c6ab0d5a0492012c3d50116023406580cd22e2009294bc5fd0dca0a1c32052958c2a17fc22e4d59830605f46ac52938c02093c13f834f04714a3e13f8238a50f1e4c3ab52858c721ad28dbc3db236d4a063728640a4fb03f415e51ff88b247fa916c59b245a00e293dc60104a218520e9c11903a549de0ea81d1022a494a807c05902a131de01c8199210508ae373822a86e30dc463b45738b4615ca133c267201d49ce98c8d75268234fa937c08b011a0f2a7d6c70703a93dd67d692ad1ee949460479250a4db07dc1e3526789b6175a8d5c6ab0c81066e0cd91aaa4cb147494a526183da05d292ec34706d149462218038a49f04140b3524d872e0e4c925c1f302e91d363a683589e2f031478b500f87be403a922d0970b0d490e0c981cea4071b34901523b8a8625ba42ec85d1ae948be81f8586a1b72cdc86d9202832f065c2c1522d827e066417152258d824a1483d500fa01e0d249125227861a18f2912c13d06d1487601f8074a4330e5c90bc11f0d69485623e84831b51354e3738d52a423185435885ff0c020dac1a5c13d00710d261a4834b007147fe1ef845123fd48061a79200a413155c2a886b4a40f031c0648692a4030d4401c4a078d82281a09dc6c10275237603188dca3ff051c8fa51fb841e47de27585e4a3eb4b0c1b58349007147ce0a3836ca3ab1b9c29083510d69474e05192aa94bf297c53485a914c129c653891c18b42299a2f1c0650bc546fe0b89206a37b30cc2758c4ca3731fa444d51b3822e046435a51b1826a39f28d6c11503a146ae292858298ef1b0c63b51a996e213ac5b451a587c2028c12c82f08e9f062c1df85750b3e1d3a1fdc3f907f5407629184a08933405c8e284992039468e371863ca3432e9451b816117c946461439122a2e71b043638bd8a2db06742c3515d818e03142095159857a013415b51538c96329a891c6cb2245410e2d49042a29b41f4376512d8e6e47fa876d0ed06cd42361f48418a087143c82148ad8b6622b2824c3e91cbb39746ce4779880a101c3bc4b8d8a1e2e3278bc0c90bb11de61ea908d01a2067478b90490052037424d85b50ef144ae1ea840d032a0f1a818c5971b49102e20590310789449e27d84f901b943361f490cca24b1b8c11241ff8c0607fa5d8c6051761448e41b90010a1e16a42a4871902ae493288ec19d078d44462d48572a1d71b2c0b088c71def43ac2a445739106220442190011dee15ca879c3d5033a43cc456510b841e43e60b08ec4a1e7171485250ed849a096c01c5061863a0c6431f4c9f8cd22fd25a6cb4d0cd2327a5a8c66d0cca2d42646c8030ec12d4e336866516a51f3617b87cc971b1b4c0b08b8d0ae52c4e5898c8c87430e848304f4986b63d242a450cd8d96143c2d4925d0e3142263968c231d7617426b6cd6d192d421619e813506b541be91287189f13)) (q (ReplayFast.packedGroup 6 0x2024239853902f6371c2a1937f2032377a0bdc1f302f54fa605889df00824fa29f7c2fb0612374c6f180ff09ba44c213bc4810c3a09da9eec297053e374c3288de0a46f0a6c6ea492d855e375213dc1e700c20dcc49690cb21aa1efc009827a925b0034007892ca05b03cc17a8319062a373c6e886831b9a22548169236a5db0bd4186830f1b9e375c11083730f0b09ec3c292eca42f4fb410c46399b8e0e2c6eb4015810a376403280df0192031406380c1002a348c07e80671bba372c6e984c705ee0b3c84981df27ba377a00acdd90c6a378406f8041090201dc3aa875d002a1f546e982f7246d005607f8ddd27de372c07f8ddd01be0324062877f1012010430b80851996376423f890d10d24f4429c80150eb61ebc9f980b906020c0c6eb8de30c6e18e490b8dc70302150c0b28ddf06de1c8445f85d7082a176c10c5217871605ec08e9216a7e7017c44888591b8e07640ee8dc91bae0e2c91953f181fe4fbc6ee537f81fe37749f78dd91b9603ec691818103b6021402f80ff1bba037c23f893b0a864dfc6ef87550eb221649f083031bae459c6f153ef898e3762211c423117d4fb60c093eb82e6371a92cc2f724b14f4e29c854327a5358e0ef8dca9aa70c6466580330242358c35a8d530dc60a2a6b1c033063218dc6b1828aa7d337541478dcc8d031a046e653e788fe43fc13b406780ce03ec06e53e588fe17ac6ee53e383ba0bec42c53e1810a0c04865480d85f20bfc6e9880d1ba14f7e26e87210bd6175a920d10924810e0e6ea83831b8d4f760eb81db03b2371c6e48555023605d29edc47d27b333f46f053d7819200aa9eac4750c3a37829e9c17b1b8d218626988611bbd4f460768076a79f374c9e6c2ad1ba913de07984f6a683187413a5237859e0c9a89dc3831ba9358e1bf8dd491470214451471f80b6332c0eb81df03ba076c0ec8ddf1bae371c6e484db0bd61554034808b0236175c2e892330e3e15f41c4822d1ac51a0e4378682a07f005c00d486f81e60c1c23f877a90c313342638ddb1bba023c89d4819810a020c6e887d787823722341cd230d030a9c6ea465185fa03cc34183270c32131c328886f0d01194617e80f30d060c9c30c847d10c219b432846838c3211f417e80f3098e1f4c3e787d721922064414923708f21a0c9a084f7087210ec2d384a91bb640fc6ef48fd9ba60bf4079847f0ef6373c47e93cb851e375247ecdd32796378423f82fd098e03cc6e6804100ee1d543af8819105223f43339340a7970bf4079847f0ef6373c9e4c29d1ba94aa69548dcaa70715546ef52a983b222ac6e44d63a21200e268cc01b1bb133f61598dd48c5f18cc317409987c202640ea4b0f940619b450b4a95a7064aa2548c159057d28265108a5c9407280c5048a95026a2a42504c12f02622c3a501ca0913d204dc50141978b22065a0b5c18102d52b866908d170c4a33ea56dc0550d721aec56d415380b2054a56dc44315c12ac6558861b0c3a3462558ccfd0c3233da554c01508e527e64fc8adb026a2aa2510cd6314422ac299bcecf266e3cf2824c20f20914f1e07e92f8a78b008401b8460a787145478053bf828e4efa9e0c28705794efe1ef859b20b14ef612e8d32a777023c046808b07920f3438686b30b0d470e044808d23854ee62cb914490ab215446352cb8e0a1c1c96553b78112023438382f09cfb083c73e52a58d5a1ac431d502b819e032c94d85630abe174272cc34d24dd361e046808b069a40aa6b4c0cd01820ce2696c0c1019a35a4696928b067135a64e5808d0116191c66386b1205534be6b48e589a5b272c952891a9a5734b46c38d2b059e34ba6c3c2d105a6361a952c089011a4a922a9c6ad0aa54ed62c58586a76706ac10a53b18a6e11829d7c6e5275d4a2e044808d12360f6494551d987b247629d7c287275b19043588392a41b023404583d3079144ce2f585ee9b33023404583d1241921e643c8d85a26623e2696cd2d1b0a0b546cc53ab813a0f4c17882c908aa00e29d4c3d3274e0b2484753a78072068c84145b5893616d42c053a585e203dc0535147833a0742677c5c3228d04ae1a0812b06b52dde664885f1a3d288e5bb8862942311fc67749eb9422288c09b89eaa747191432d49538d6e1aec2b3485f88fe345a306c85f12a61a6c30653a181da03ac682463da26218f29cfc10502d1434e36390d3166d44d689a933ca73b08749cdc2f904e94e6666482a9197d2b8625c8462955f12f48e34a718d4e1c2c9374a5195c204d45574a1581ee07524f8ca1513e204dc5284a5f94be29c453d53978dca0e6a8cdc6bb07c2466a1c3c3870d694e5639883d907fe47628b1c02122c54e4e0759102a56f4adc01c4ea78db63a9a936c1f124d94e4619f835aa2271bfc8894029806e00bc014802107aa423a883d10722054c2e35d930aa71f3a948b78876a71b168c45e4ef78d963bdc38c538b835e010c07180930cde232a9c2c58b0b2e069288dc4e322354e0e9c593832709046608a81190b0546261cf9188a71706bc9c253898c3a2fca3bdc4d50ef54e1e087868d09c61c9a95ec73108061c9a734c69d0a95215642a92bc885b0e8c2164e599bb239a40d58e58a70b380c0d48df6a70706b47854e5f9ce237840d58e5ea70306bc0d68f108917011416a848b04794dfe0208074a6fb00c422f410d821a) (q (ReplayFast.packedGroup 6 0x4bfe2538ddaa4731a340c7484b894e12842c785828f8304740c7811b1b92078c04180b51b0a373c031881f017e130c3e083e300661a3430b88950411207e013802d03ae037c24880dd09ba37720c7c11b1b92078c1f1811d0206009c016803303ae378c97f80df092203746ee84db09b237646ef8ddb0e2615bc0c7881f10fe082691c8dd0831f12446ee84db1bbe13646ed856f01661e5c425818f0b5a08246e552ffa5fe378a55fcabf08f54bfe6c28dcf2802046c6e481e307c636146e7811d016a00cc91c8dd127fe228a91cd3030595361689d8d848e8713549ee8d2311fa11fc14c87430c3237826c2cdd91996047c08e8033051620346f186170236372405a92ff246e348c91c84d5020612440758ddd1ba6136426d82991bb6377c6f0843b0902361423a5239a46e48e469152ff9996047c08e8033051620346f18027005a075c06e92ff1a464f7407e8ddca5ff00b401381d701ba037c08f811d00660a2c08d8dc9016a48e2942c2931b9948e6665880d1bc6135430b808303ae05e437186b50c62378424092a90e8545460eb85e902ce377c29c85d70bd626869bf8100901705949fd8dca816f377407e8dcb1a4606042408078816b02d405b8de305fa4fd21c7cddf11f2376a180c38f02d902de05a82f5020600cc05b84dd09c613846ee8dd91bbe376c405828b06de25ac1808dc70a8645841c7d02526790c0601980b505ea202c1458ccb0236047c1c7838b1bae4bfc180496b88fe4f6c691480b816e37642708ddb0876138c6ef84dd1bba02d405e8103006a007c013802d1996185c31a8de108fa11d4405879320b623e440681231b9102de01682f5004e02d401a801f1996416c05b868d101b18dc94240b7806a00b4013801f20b602d417a81030066075c08f8525024614846e384a71b92376c05b86171bb21a4c43c91511bbd1a4e98181c3079902de145869308124c1c77940b581620bd40818035003e009c01681d71b9e0c1c18282f905fe378c6eb8dd31ba21fc46ee80b501ba019c6e58d2320b60f041d98dc906ca373491c868f0d1a01046ef871d0bba02dc08f85251b8e129c0c08ddb22064a1c47c40b78c2e02f40588ccb0d6a18bc6ec8de108fe277c4d08ddb09524b5205acdcf060e378c2708ddb1bb210ec2718ddf004e1fc46ee82ff1ba20be46e983051bae02f405b80b5020600d400f802d20b60f041d98dc911f21e5486483651b9a08743a080411a460ac49ed93d48fe30c1c6f181d709ba20320b1c59f03ae058c1c090dd1b9205e408185391bb211fc3f88ddb1b0a4cf23f8d0dd006a075c1c0817902c61fc46e9896b1bc60c1c14a8dce8fe30bf44b58de28f0b0c1c2a186250f090dfe3888dcb03b60dbc06f80c11ba6075c0368181020237541bf8dd727de105c1f987f10eb20a3c9f4430186023742a05c1e700c212443aa800d10b20c1417d93f51b9d501e02093d9851a3732971c61d05663782870c31121c125be84c843c904b20a4278449181e2372a0ebcdd925c6373c4b78dc703e6375c18284911bba372c07893cd1a4611fc263846d0c4a378c2488ddd12de371c6e580f1098e07b46e4808303ae4b8c6e7806303e6375c1828859104a07d46ef85dd279a348c23f84f1095202fc42580d901ae185c34887110b5a15b42b784a31bb54f36062802a92df12446ee84c725c6373c03181d71b9603c44b785431bbe07dc0f88dd71b92492418283730106432c85887bf0302348c9718dcf018a0134a03496f892237746e580f1098e4b8c6e7806303ae24ec691940b1bae07bc6e4808327b24f344b790cb219211e423e940f1bc14f369718dcf05f2374c2488ddd1b96131c078893b27994f662488ddd1b96131c078893b1a464b8c9ec8dcea81f0acc9b4540b892237746e584c701e224ec69192e31b9e0c1413d93d98c3a4f629e6d3cd1a45124624890131a45502630e8dd8a80f0b9c6e6488799fa348a248cdd9110e375c0f78dc90106372c07481f71bbe07cc6e39249280e12446f092e31b9e075c26985430bd223748118dd30eb6440ca054887a812371c6e580e903da372404181f51bbe4b8c6e783050922378403181d71baa376426988590f9e0abc4438dd2a8135024a06c1811b9550269718dcf06e60c142488de11b9603a443e909d2811502e1528dcca81337341528dd289231244a02c0e91b951246a0292e31b9e075c6ec861d09022fcc1828dd7280e124484f8078a80f07cc6e581811b8d5016059940527f2377aa02d2e31b9e075c0fa81f71b8e375c2a7c54f1b954b8e9718dcaa7f3134c6ec52e3a7f24b8c0eb818101d2371c6ea81f303da07d414e828f052a375c6e48ddf1bc237346e982fb010601046ec848109a644529c9c0ef1b954b8e6ea829b25c64e4c3bf8dd90923075c0f981ef03ee371c92484911bbd4e4e3aa939327f14fde17e8328a7274fdc6f082990526374c9c98dcca7ef4fd407593f700f14b8e9718dcaa8070a746e754018c4a37629ffc4d51bb14ff62a18478a7f706049fcd2371a454fde2408dd8a7eb4dfc6e953f3a7923782971d37f01ae374c883cd231bae105c17d80e92796373488382cd059e4b8c6e853e9a20637329bfc2951ba900561818de305ee374c00a937e82b3120405e80b105ea01ac696843b27d2185c7fb828b02b237440198dcd05ee01046e980770eaa) (ReplayFast.packedGroup 6 0x371c1b9863a80cf18d46f183291b9e047c6e381e10106376405a8103004e00b40eb8311103e1d0c06e806701fe348c6e58ddd0302131c6ea923b2162377c1b783730846375a3a1c6351bc6047c6e381e10106376403080b50986138427184dd0eea376c6ef8ddd10261d0a2d8c6351bc6047c6e381e10106376403080b51ba64e4c3c28775102616c427084e309ba376c6ef8ddd0e8710ec2a1896b08e516c66ec811f1b8e075c31a8de31ba60b143a183291b9e0dcc6eb87d51bbe150c016802701ba4e4c0f080b5010601843c287750fee00d490387110b6215b42b792fe8fab00b401392fb01b91e1608f8dc70652373c3a183731bae374c16286351bc63764013802d03ae130c26980dd25f6377a0e6d05b03991d0e6e982c50652373c6ec811f1b8e18ec6eb874310c2348c4368dca8e87374c31d8dd7272618d46f1811f1b8e07840418dd9016a040c86a85430d03459c6ef463b858a4e4c1948dcf218a376408f8dc7004e00b40eb84c3098e03746ee80fd1a4621f46e542c5a72618d46f183291b9e047c6e381e11bb202d4081803501b60c7418b8dd71ba20dcc16293d5218918d61948dcf023e371c0f08dd9016a189426a863b0d02374c9c9863506e634646eb46818c76036c6ec83291b9e189408f8dc703c2040c0eb830b061e37446eb822125da0dcc3c2853910f618d46ef87bd09221e4c6ee8959032118ee6ec83291b9e189408f8dc70206009c01681d70c76037c24880dd1bba136c26c8ddf10f2376a31dcdd909aa0ca46e78625023e371c0f0808300c202d43b987752132204c31a863b1ba61a0400d8d23002e001c23d8161215518ee08f8dc70652373c6ea8dd909aa078405a808300c21dcc84c862505424c046e646359bb2135408f8dc703c202d404183291b9e1894856437f9bb2047c6e38103004e00b40eb80df092203746ee84db09b2377c4808dda8653376408f8dc70206009c016803303ae0ca41bf80df09224e4c6ee8dd3061a44c4870913d051613646f18ddf06de0a646ed8de10c3224021bfc18b06520dfc08f8dc703c2020c6ec80b50c6a378c6ea829d053637846918619221918d6041811f1b8e078405a806103160ca41bf80bf2046040c019831b05160dbc405437f9bb2047c6e38027005a00cc0eb84c309aa134c2638de31bbe377418d913d051603741a880fd024a348c292852106fe3c5a194c18b023e0ca49e4863a86530ca46ee818b1b0a0c64883811f1b8e07840418dd900c202d40818027005a075c31a84dd1bc203746e580b701fa1d54691877f10b2060426991510e42377a194c28726fe374c0c58d850632441c30b811f1b8e07840418dd900c202d426387430ee61dd46f187d5102618d46f0847d27fa0ca46ef8415117d441e08f9393103e374c14c863a9b0b36149f950c5823e371c04180612376372a6c2c18b1bb2047c6e38027005a075c323863b0636361426184c701ba377407f80fd1b96374c691903f8302441a6c2c11f0316191c31d831b103e185c08f8dc703c2020c6ec80b51baa0a6c8868d228c7745c4952863b0d5e049268cc30f062a374c6e89393114529b691b8dce91f3047c6e38027005a075c8b780ff1bae44c41b98dce8f930f046e847c1816a3fdc6e8808522290f361e6807689a34ca41e6c00704e50e3e9bf8dce858b1e543df822103c70dcc139411f823e078c6f18317063a046c08e83cc83c7078c3de811f071e374c1868dcf061637441108d1883c7046c6e4811f071e374c1858dd1061a373c11081e301b602d40818035218a1e4c16281910cc24c1a1c7cdd9071e373c2688d2300be046c6e4811f0632375c9c981e3010602d426a87730faa1f0420b8dca8f834e4c9fb44d1823e0e3c6e78319062637446eb8dcb082e4e4c3e482911b990e3e9c9838f1bbe135c2684681a72618944e3868089a3078c031811b1b92020c05a90cb21921dcc84c81d71bb2189400d90ad002e0dbc23d853902f10e3e9ff939303c6046c6e48083016a075c6ec8625215a0dbc8aa41e3823637240ec8dca823f047c6ec418f8ada129a08fc4d11bb60e3c6f1802d004e075c0f180dd01be063c6eb8d851b9e046c6e4811f016a00d431284d51b9607643e0884a89a30e3c6f1802d004e075c0f180dd01be063c6eb8d851b9e018c08d8dc9010602d408184d11bb218946e581d9017e1f043cb88f91bbd0e3e1c781e30d1d1f0604190ad06de455a1c7c02d004e075c0f180dd01be063c6eb8d851b9e018c08d8dc90106047c05a8103006a1c846ef81e51096376c26780bf0f2e23e2101c6170d19078e0f18d850236047c248881f1bba136c26c858904060826a028d22840737242488ddd09b2376c26d8ddf0ade378c6e581cb01de374c10182b10c7d080e6e58dcf1bb21894576820314d9078e0c78dd703c637541c092a883c7130c6c28dcf00c6046c6e48083016a007c05f877321961e5c84c90c903c6378c1c784d91bb23774312903f019221a4104438f8236372404180b5098636146e78063017e1e5c0f18de3219643240648103003e376c47c8ddf09b637646ee8625223e082603e8d2283c7040c104418f82363724081818f0f821e5c0f1820989c613841c741e38f821e5c0c7881f023637241f18d851b9e047401992390c2e376410481e3016a040c01a88a327ab064426693078ada)))) (q (q (ReplayFast.packedGroup 6 0xc6c18e8dcf10fa375a033c0351bb2019c6e480af0986134c26683ef1bbd02be0338dc9023e371c05a8103004e00b40eb82c51bbe086405781231bc60ca427180dd016e377489f80fd1b96374c6918181118502de05782c51bbe048c6f1832906fe086405b8dcf1bb2047c6e380b50206372c0ed893b039a1dbc69192e326d1048e6ec80b71b9e18941628ddf015e0dfc10c811f1b8e02d431a81cc815f086405b8dcf1bb2047c6e380b5024602bc1738de30c4a09ec6eb830f062a374c6e8902d112a37743e2881324f2174c6ed40af81b6086405b8dcf058a377c6ec811f1b8e040c0578491272637746e988f906220c2c0b68de31ba21e1c312896e85cf086405b8dcf023e371c05a8103063a0c5c6eb8dd103ce0dcc89b4123843202dc6e782c51bbe019c6e4811f1b8e02d4081857f1bb6021c09182e71bc60c746eb81e722510b9e09180671b920b146ef857f1bb615b410c80b71b9e376408f8dc7016a189413d84971bae198418a8dd08247036c10c82c51bbe047c6e38103015e12449c98ddd1ba623e4188830b02da378c6e887811036048a10cc0b71b9e0b146ef8dd903ae14e410c849127260dfc6ee8dd301b617ac47c8311061617446f18dd10c4a10f491481228433047c6e3863507e6047c6e380b71b9e08640b082e71bae376403080b521961d642ec80b71b9e019c6e480b511461f222ecc61d08de01e424fc8871bc108661738dd7058a377c10c849f1bc60ca4271872121fe1762173cdd9023e371c05b8dcf00c202d41b9849f1bc60ca486587590f7e176430e846f1bc20b9c1e684a71b99176605a80b7215a373a253c2ab1a45127e05b8dcf1bb202d431290ad07e70b146ef80671b9200d40438ddb04f3137c13c4219858a377c0338dc9006a036c10c808707df376c13cc57f094d086605b8dcf023e371c03080b521961efc10c8de3062e42546e842199bb202d43128278816f0b146ef80b70626374418d8de3010a02d41868dd32726047c6e380610632375c0f387751042048c42c87a90ee610d4865878301b6040c0eb8dcb082e08643b7887126d20a6c691421983ce14e42e885d90bb61c4410c816107e5048e0338dc91bb215b42bf887f1bb502de1628ddf00ce37240918121023e371c05a8103004e00b401981d719960dfc1f780b71bc6203419484e3051603741b790d503ce375c3908d5303463c5a05bc0b7093e348c6ec937f11f90fbe05b811f1b8e0fbc31d8de3093e5034691463b823e371c1f7815f02c20b146ef837f00c202d40818329017e408c40543ef816e0b146ef837f00ce37240918121023e371c05a81030066332c1f78d231b96076c24f8de3101a0ca4145836f2161127e9ee8dd887df376408f8dc70a7202dc1628ddf06fe02d40818033093e0fbc31ac1db1b95127e6ec847f058a377c0338dc9006a075c04380031bb601d426f857f093e1d7c2e884a91052176c27843ef80c242c43ba90fd06de204c004828b0c2e21a205bc2c51bbe0dfc0338dc91bb2047c6e38061016a00d4013802d03ae377426d8dcb01ba076c07e8d2303020fbc29c85eb0ba215b42bf8ddb010e10ec3b6885921fa206c3aa8041092602dc6e684a9133e37821f7c2c51bbe019c6e4811f1b8e02d4081876f010e376c2bf85d286ff009c01681d701be124406e84db1bb90b161628dcf06fe4e4c9fa437f80ce372431a837f06de00cc1628dcf06320a2c1e08dd1010a185c08f8dc703d237642a18061016a040c3b7877510264ff41f793691b950dfe1628dcf0c6a0c6408f8dc703d237642a180671b9202d4081837f21aa02143e4437f9bb24e4c40f837f1ba61d0c6f14635858a373c6ec8027005a075c31a863b01be12449c98ddd1ba643841868de306fe1d0e30c82991bc118ee6eb863b1bb2040c08f8dc70c6a45843c488130f060b146e781e90a86019c6e4812100c202d401990d527c200446e8847b0626185c194828b1bc60e5490286e10e2626a231dc6351bb2040c08f8dc722c21e2440982c51b9e07a42a180b5052a0fbc6e984732726004486a4635858a373c08f8dc703d237642a180b506de4dfc6e98dd527260a6c14783ef1a46373402080770ebe1f0488a88130c2e3b421f7c29d053637842408d22858b372c1628dd31bb218d46f18625023e371c05a8dd50c7603a41f7463b83d2150c0e64635865218d46e5432980ce372401a83288c6b0b146e98311103e047c6e381e91bb2150c05a81030ede06049b483ef855a348a162c11f1b8e07a46ec8543016a040c9c982c51a46372c4a38de107de503c3b743ef810a0fbc6e845b18c4a07321f7c0671b92376408f8dc702060f046eb837322c21fd41f742c5a726047c6e381e91bb2150c0338dc9016a00d40e686251bc60b14194c0871bb613840d184a6858b047c6e380b503d237642a18103281a1dba0e6d1cd159211ea033cdd9023e371c03080b5010607841948dcf00ce374c2d893930c2e07346ef854309a61dd44098abe839b18ec6eb802d00ce374c162802703ae4e4c3a186351bc60ca46e7811f031637646e38035003e1c843c288611a46372c436836f223207323c2c6351bc618ec6eb8721005a019c6e982c5004e075c9c9874301ba047c6e381e10106062c03080b5020600d400f876d0f26416c0c881250ada148478b463b80ce374c1948dcf023e) (ReplayFast.packedGroup 6 0x14e49c182f909a6358c05bc00901be0c54691805f039a01a46ee847f016d02ee03381d7227605ca05bd12f00060822008c4d31012002406f83151a46017c23d80111ac62162004c0091bb101ae03381d702e9002603381d700d602ec004406b80ce075c035836f27d618d405b406b816e07946ee83151a4603549c9806b1b9e0be403483b3023e378c10c8221218e376c124c4d926cd088603381d70a72057c161421980d6373c0f28ddd062a348c06a82f9016e4e4c84e8dcd0e3e372a05bc06703ae002611080b7001101a63128218801308840348249099a134c6ed80091bbd09260f28ddd01aa01ac6e782f9272607342d882198c3a047c6f1400983ca377426d83151a46075c85c800927ca0862004c1e51bba03540358dcf05f20c5469193930ef6378c08f83170c3a374444a87c5214e204c3aa847700124ca2110c1e51bba03540358dcf05f20c5469193931b8e088430b82491bc6047c1d984d30031092606a806b1b9e371c0f28ddd05f24e4c26a85b10a8644cc6ef42219b8e03540358dcf05f20c54691939300be08846f1862509aa16c44ea90b3215a21640038161049108866e381e51bba03540358dcf062a348c08f861d090227542a28893003300646ef4219896613fa0f2c0d500d6373c17c83151a464e4c0eb886f058a11fc2638de308da185c0f28dd1011a0c5c06e80691b8e088410c805f10b2432c88a912f0eaa1efc003807902c209ca110c1e70602375a0f2c06b1b9e0c5469180d505f2131c9c9847f08da185c4378de3058a019c13d8dd7063a08841808dc72306022c6e481e505cd0c060f48680844301ac6e78221010a131c18a8d2308fe035417c939300be019c0eb8859219644bc3aa87bf0a7201e41398161058509ee0358dcf0442021426383151a4611fc06a82f92726017c03381d704f6432c89787bf0a7209cc1b982c382ea371a13dc4c7062a348c23f80d500d6373c17c806703ae079c6e3827b04e61f148538755265200240ba8539232909ee0f38dc706de4aa2035c0d5063e0c54691806b0636378c13d8ddd11fa376213dc06b0626374418d8de301aa4e4c9e58dcd2282198403bd36b1bb501ae03581d70586377485c8ddb1bb20b0c6ee806b03ae09ec6ef84db267e03746e88d2d023e378c3308d2d023e378c6f084db01aa0c54691850327ca01dc942427b8586377406a83151a46019c0eb83010902378408f8de304f60bf49c983151a46017c8e5875500ce075c1498dcd2206372c10193ec8603133404382c31bba01ac06a9393062a348c1808de1023e378c17e8d63222a0104942427b84f607a49f5430181aa0c5469181d71a5a037426e8de30c320bf46b18896858701ac06a83151a46075c9e48de11a5a120c06e83ef1bb219446f182c309c613841458ddf1bb60dbc13d83830a860c0499e800510261d7c10443ef9bc2376430b83151a46120c06a86511bc6138c2708ddf1bb6447c8648827111e372a06ac0d51ba5082623f93d081ab082406a43cd843a01049e882470f721d72104c38f281225dc104437fa7da372a104c38f06fe378c18a8d23060e08246ec84d507671204236437f9a5a0c5469181d7015e0c446ee80dd0922130c27084e31bb2376c6ef911f010e2044864909913be01046e6828d1b9e247444a8dd71ba20ecc1e083bd06c90ca617e90ca862b4f3c18a90131bb90c565368cfd1bc20ca46e383151bb20be4263847d0c3a13dc41390c90f7e45a2194c2f9272633f46f08dcb03b63764263847d27110c566e580670bba0b9e87a8dde858b37646e782e71b9a0b146f1886f0ca2127a173c2f900ca1244261806703ae1a0c6f184e109c6376c6ef8087087625ac6b18bf30ee62164865861d21321d548648de108e64f4c1b783cd094d0b1617c84e11bb6138c6ef896b010e124426193d71a4601046b191148587378c2718ddf0436019424884c3044e08bc6e68dd1059e358c3e6427b83d207ac31c420383020e0a091d17d1bbd01de02082fd27261dec03b8dcf0eaa01ac3e381d705fa0b0c3bd8dd1267e373a08fcde101aa374c6ea811f053a373c15480fd1a4637340638dcb09ba048c1018dd88433132c0438dda8407080c10e82f92726019c0eb8275214e1d54881818127da371c1c081751bae14e40ee81cc8247019c9fc8ddf003243d46e3411f9baa3784a018de101aa374c6ea82b30552348c6e682f91b964e4c26e85030bd6377c9fc811f1b8e21f444888191bad047e26e806300ce075c665817302ea047c1be85511ba218bc25a411f810a019c0eb90f502e6377c1b793f903be436206ac92d1bc102de29c817481670ecc17940af81fe438200ccdcb1a46060405980bb017a02bc03580191b9e374c6ea80b71bae108c1b790a0816f02cc05d806b016b430c6e740af816a075c0578311227902d604780b68033060405980bb00ce075c0358dcf1bb221b443e84cd00320dbc6eb8ddb00f222fc390875b082a02d43d792491b92485c2ed80d4815f372c6918dd3023e373c0918d23015e40fa091cdcb1a461c842f58123031a02da091c1d7249203546e4411f830202cc05d80bd00ce075c436887d06de375c45f8415023e49246e480d50bb6485c8b387af0c2e3e0206ac7210176130c2eb84410a7215b406a8870823f1c8403380b5016f376c2668dd8816b06348db88ce815f)) (q (ReplayFast.packedGroup 6 0x1a062a78ff70789198665386731959194626e85028c931efc3e9874a8c771994592462b8bf219cc31546398a6e108a31ac059276117be2fe8f008bc709ac18f82b68bb3081c2e9c1610601054602c8537206a05422d8d0f51bcd16be7998ed70302363a2b8c2b50a9f0c6414545458b2636921d0c3df074113de8348376830f018402f818689a30f540ea44b58aaa4982253c337086d127e263893a892f076c10a44918e42446a1bac18106e911e62aa8d5888ef04bc09a8abc88db1b742de84418d0a1c8a21fc731086110f626f91c4884701646db846087e702441688f7487e300cc01b90d718b611821f7c05922d50ece32b8ea6871f27e41c78131026e28621c7ca55025e2dd21c1c4d306ff150c23d43738dba1c9a1b5c4cf24a90d0e0e88051039d0ca602f82f921550c561d6921e86270f7413191f4860304bc0c28f2320c50bfe3338c4c85cf168c82242c58bc221442b8400980120b14327864d19310b168a98ca085874e148a2427b88961292101c143040509de0a1800684e70fdc620811b07460e52130cb3720ca3672113c3dd06920daa110c20523c1087e37981850f1a222a0f2c1e50d82322a10cc3dd241508261ee82552311080e130800683cb254463f41d78b9a46fa0e6c0350046052a0e4c1c9026204d455641c995be04bc5bc4015802a389470982cf1c3d0596584812f173d058e2d08c7c82b331fc8198c8a824707c4599411f8e6e0f6c21841178e6a4d347668299085d040607f85ee81ab163c35e92f2814b0d3405240c3a0f602f6287911081770f7c8ef40a587aa029205cc0ef212502d60b09224814b47e48b6926d212d01e607c80a480ef0f54998406b8e1a4abc1b6811700a207240538599029901a612c8d3280cf053c939401981de0ca200bc3db0865005600a8fb105a63dfa00ac2d505a23de2008c7051f59003e0f781ca801b03c48c24009868619246184003800600346e780091bae0bec9fa4009801a373c9bf800f06de00346e783151a46000c0048dd302020bf46f18dd9023e056403b400f8022371c18a8d231b960604001800901be003c6e9810105fa0bdc17d8de31ba2375c6ec811f090201e41e0875521523722007c00d1b9e000c0088dc70012003c6e8801527b1003e0078dd7001a373c0088dc7062a348c6e581810012037c1e08dc9280e4402007c00901fe37740068dcf0022371c18a8d231b96060400180bd0172037ca0380730eaa502c48b400d9baa000c1828dd7060e378c00480c30fe2377417c8dd30022371c18a8d231b96060406f800d1b9a440c3af8829055e3784241800f0846223c6ef400f80060be46e982af1bc200446e383151a46372c0c0800901be00346e691030eaa429c05e836f04ee3762006c00305f20a846e94003800637640088dc7062a131c26a84d31bba00646f140038022371c18a8d23281a000a003c347087d000e00b8002800b087c92c40038006001c6e78819001a374c0088dc70012037c18a8d2300be42ac01d8005008242c46e6836f001d001e0088dc7062a348ca0680030022371c40c8635000d005e00886351b8d001e00b8dd30022371c00480df062a348c02f8859219642ac46e87550f7e001c03c827508de376200bc003103200360088dc70012372c0ed80ff1bba037c18a8d2300be21643aa807908fe3762001c0111b8e002406f83151a46375c0f38dcb030202d49fa800901be0c54691805f0022371c6eb81e70006432c3df88590eaa00346e7837321861344035806f04123762006c0170022371c6eb81e7062a348c006803b00823734007c2270012031c06183151a46019c145861724a2376c1498dd9112e3782006c0170022371c6eb81e7062a348c02f800901be000c03381d706fe42aa001c0171bae00446e38003001e00346e680690eaa429c0f193cb1b9d01a600480df062a348c03381d706fe01ca006c0171bae372c18a8d23010637240438ddb001a000c0088dc703ce002406f806703ae060420b91a72206069c3aa875b119e1fbc3bf87af1bbe21c490b85a707e1005e0088dc71bae079c00480df01860c54691806706de005c6e78069010a021c0068dd11bb608bc9a58dcd1b96060405bc165213e440a034c36f00d201ae00480df062a348c02f8ddd01fe372c8dd8dd280d30c5400484e71341005e0088dc71bae079c00480df062a153c69140118012037c18a8d2300be019c0eb806b0a72004407f8ddd1b96005c40480bb00d24fb41018dd51b9e0e046eb8dd903ba0c1423f85ae80d302ec00b90a70012004407f8ddd01be032406383151a4601a41b780b71b9e035418383051bc6375c20493e71bb1035605b8dcf002e429c034836f212a3744004801100d61b9c05d8dcb01be0c54691805f213a09cc6e6800f0542216434581d90fad02ee00493f1002102de89d806980220e3c6ec8017101200240088dcb01fe3774035853901be0c54691806708fe131c46d933d08f2378c6ed86170996374417f85e303be048a00bc011071e1d5400480111b9603fc6ee806b0a720c5469185551bb2377c26381df016e0c146ea81631bad00466ec8dd30176373c17c806b0a7203543aa8809214e00440e6806904ea005c23b41cd862a0404004401181aa1d546e980bb1b9e0be40358539062a348c23f8ddd00d215540088dde81ab374c05d8dcf00d6) (q (ReplayFast.packedGroup 6 0x425657f8c5d1d3e2e52847c1150299420e04f845e99fb0d1c1d4921e840706741ea834719fa080c0fb90a498231fc42d185a9182141c61f09069814616740e8506582c24c9a82dc33126b634d2822c737002d410e2308443202d40fe02089a69b2336441cd4301840a0c0281dd19b01a121064208576a05b0ebc828501d8e62375a80dd3870e49406628a8f48a00704947edc45500713ec6195833301b93eb62e580dc9237246c20144418dbe172c2204ceb87b610fa37dc19d0df633ac4074f819c8e1b1c11d8f791b413dfe8318d53824e261a69dc3471a751b4e3698d529ef30c7c2324dd587c2375215bc2bb056e3dce0278c2981f601f25f7d261039d27be50989ee8afb15f46148580914322840d2835520350b0e2db82c28ba708142e9497792ee2fba5f9c97717e5092e4bb824a827f25dc09f431392ee0c4a113c977044d0fc64bb83f083ff25dc0ff4f4992ee4492791c97721713c864bb92409e3725dc9a540af92ee02ba78bc97727513c064bb93a69db725dc8f64ed592ee4eaa6aac9771aa93b464bb92bc9d9f25dc9c74ecd92ee423a196c9770659100e4bb840287f725dc1fd486192ee2182434c97710d13b264bb922c9d0f25dc928426792ee099a1a4c977069139464bb91fe9c8725dc8934e2592ee480270fc97720b5384e4bb90829bff25dc7b94c5b92ee316a112c977044926564bb89949bf725dc80c40dd92ee037201cc977007114664bb85189be710248c049bb93764c4a509c1370262284a1cad2610729378e2db9359203a16126f0d1e70ed510a60c584289bbf2cb43348c2e9bbb0e049ab4ddba6da4b226ecc23b1a6910fe1ff843e9baf0ea41eb92209bab028c17845278066149a6e9c0f70671374637185689b9f049c003476b8b6e48fa101c2030ed537364bb90ec8587401c35083cf1d0e068c0d082c29b97159c36f815511564b1a6e4d0710bc9074e164859d014611144bb83d510c200e41e081d28ed725dc3b591f905922fba05bc0eb016d0d2e4bb81430695371e07f91309b6b044c0ba4da78b2e44b2131c26305e536162ca912c9adb1cdc1ed84369ac71aec90d4d5382c20cf47a4491187aa24426a0d3b90ad516ce2d992c69a77095405d4d23867a3aaa232c3e108c934660ef821499fb0d1c88e4ceb8b8e0912665c293274508361068da101d606225c3c47926ae379a013c035004e29dc4ca9188816702cc0e141ad970e06b40d58e6c970f000c0d48e0895f72bac57285a915f52dfe76d8cac969b2dfc5a68b8698ef0b3c7074c1d87a60bca60bc0f3182d306604080871bf5305e0788f44981f0f4c1e24bf384564ada5f7c5250a4600e25f5c2051c852e4e96b8b04972319647534b81897e471a5bdcc8f18e6169c651486f90de4a1c55e4b758bd613f25b6cd6d1925128627084a096a7031406c8502969b2e442d48b809667168c2d08c16964b1aec8ba4ac99ff6400c6ce45c58b8a0552562cfd926863e7a55fc1c913fa04dc50e4abd807e03a40c18072955f021417b90ca955703fc28146618cc232c2548c73107fa005a53bc39f246129b602e84c094b72d4c5a644f789ee106a52bd29125391d2e11e90bb0e9524fe20e8da10ff61a5c49f4a558bca12bc2454a518e4e215c517c59f20f128863338b6c943f4e0470681a91bfd286600e937c88ef11dc5174a09a5b231924ffc8530ff6083c8358b6f0bc127e63338b7093bf28845048ae3025e2df24d0c23b266526460b781248497092c12b8038910b106c3fd87fd0fb622148f5497392e62944098812f16f525ce52d89ff026e287a0b2c165151925be738930f1d9d25ae375856a92b31964663494797d62fba49dc78d10ae062424185e4925b33ac3d049179b4e32ba480cbcd0cca2f5247eca7f0cca2a220f1c2f9043a19240f147d78fae2fbc57b820514ed23e653c8a39041627f246ecc9515562c2246dcaff172a317474f8ca09187062c8fe417b823a05ea45fc50f0b52151a453cdb5190d1fbe0ec87ee8c571b24315427386a209ca451c1f727bd078e18281e282d7076c0b548978d963b5244ac6bb2785224e1ed8d4091234efc8c6488f8d5e46aa443c4cd12e521fe07f865090fb03fc8bd45b58b1616d243dc3a3272921e607093708c071b8c301486f83524cea012c03100490dc637583708feb16543fa446d8e5e11b2436c58d23d10d9e32c83668e9f03e455743b987721d3a434c3df242121861ea8c7690a30d4490c48218d8a3b1a40fc0e52469206e3659042903342d48794811803e2642012c01d00490dc63608370901b0f3c81d45c98b923b22405c34f1e351fd639b92da8fe3303c60e85a7183115fe54882bc824715fc09147ef81c64eca086c1e102190e0e03187ef070609c485547ef90261d7c039454185f24d02213c055088612e422f44218842109c38741458d56150209fc145027e07fa3ebc7d7040e083c56247d79be628da3eaca5720f51f363f483768f93169c790922320f11f1e1f1905e8afb1acc35590070afa229a21fc3a3087d087e0b0821e8f830f6c25347b98b3a0f6c69d47a982622e4a3c9c5a313311e2636b9333051e4c723c3c28904711e1616483ca8ef70a0c143868c8eeb16548a247738dc23e1c1a684091b251d7636b85fd0ca64d947ed86408e871ae480447238b2a478a38fc09d09311a0e1ec83311ca1) (ReplayFast.packedGroup 6 0x354594866716550356334866f180d02d634f80690d3e03541ae85930c9e1aec0138c9d016a27165fb8bcd138a272416687d3062e328a05ac027179a24ec39b833114fe375c5ca833d262e2bfc82283e30aba31cc05a8a91194525463378a0e927725448b9469f8d3e2cd2450c1f111411a7e06a84531e4d0d761ae806906ba3ef406a435d8c9e009c5e68c8f1e4e0d745fb8ffb111629fc107869f172a0954003812712751a7e7fd888b10ae47dc62182cd138a27241f28f8115fd0f9e4c3839887cb3fec44688011116215c36387dd04160f941f38da10bca13bc274909286bb193c0138bcd0d8e03541ae8ca3203a2e543988a7f262e466c57f435d8c9e0cc40138bcd0d8e29fc7fd888311161f6c42b8cfd172a4c5c57f869f1886119411d8d5306b91a7e27585df14ee167c34f8c82979f1aec80c4bab8ee20ae2238d2151b5a12047e444258d8e4c5c23840d581aa01a42124b7f8d721dd24d6c14f00051096212823b01aa009c7fc88119c8e3ea45ea4425884a03523eac7d90fca40e206ac0270dd603546f4864f16fe31cc62e8bcd1ff6220c4168f2706f22e5412a8dcf21011f4e1f48ac90faa422a06ac7d31bd2193c0138f2718ba2f34363881104aa1af44b5872f068e001c09390f1190614742c580d519de38c2408cbcd0d8e2e5453f8e9f1b3e2bfc85a8c8286f30cf43638e9f21ca2bfc093898706f11f4e4d688110fa63c9c16680270dd62dfc5e689c9138a3fec440900119fa2fdc56488c70fab19ec3ea48db8c9e328a3eacffb111a200456484d71bca42340ef80b88fa7430c3ea88db0fa62eac0138ef3179d2eae013864f17563bce3638ef2a1871b040138811218526b64d68ca2a1872e545e68c5d14fe3bce19e92a687db164c18bc72f23c5009e1f6840907da436439790c3004e1b8480d872505060c5c86b8ef2a1b3009c98d50d7a4c24cb286ac3e123c9433e3758566a197032419c50c7a366053202bc05300ae0752862c1f50735428601c8edb045542664fc8b9c804f009c84c90a12177114c84bd097188b31146524cef9ffe4b546775099a132009a858c5bb0be93ffe2e191ae87db0fb401384531ffe425e32690969fff0fb48618ca51ffe009a84bd0c7185d3ffe2298c4487db009c858802707da42ec503cb990c9a2da2447c66916290fb686590c3021e43141ab90a118c231ac4c5898f18ca359c6288fff0c9a425c4408c57140e04ec44783e30b3e314c8678be107da244456f50cf8746047c0a781c91a4d432e6c690c4a083165c82050c5a18642848628c610c9a302a862ca8f218a19349a38c14a18f199c60450c5a68e31d2820c7372081430e01390bb8c8e4a5a85cc287263942c61cf825d204142b612e9188a143009c8569099216219346178b6904124282858cb9904122d3a856c027213242b432686c314861bc4441882d268a302a856cc611b1a2a12855d0af1b1a42a65448669141d123e5b88b9d091e2e22850c6691659426635c86470bfa0a1c30191d52131427e12f824f0071426669686471a663c1412f8038969f32943348b4e884b17f494f441f883e109284ac141062541ee240847d1a8d3aa657a8205041629d274ec20b23ed0bbe74e82ee9b27280c62dc66914352d1e2278c5a94971b8420885bf0e4d151e3348b4688e3199c52543ed840a3ffc446880108360fb41f5888b0f1a220441b88830fb61b0c09792e9025606241068e1727221a740209247222a11c42d58546993f062c9384c0d8b161c3a5cbc5150ab502a61a180a926f5034e06280d296d71aec28b86b495f704bc57d4405880a101c06e4b4b87a60bc20a0c14902812cee77381811b592c8e1a6868b072a1a4a53bc6c10b462cea52ac05b219d26b63278c3291b72dac3278b968fab30343278c5e8fa72a043278a448c7718ec3ea43278fa60c9a45ec66518c9009e01388118c9e37a221fd28909c6189a1a2c34d07ee364c62040278dd6002421f8345004e1bac2ae909911b5009e21f8345004e15745ca8c5d14fe04d46f98ca30d8243c44568c82887f10fc408488f8b521b148008837117a186445f443f8f1e29fc5fb843f15fe08146398fff111a200420d83e311161e34372834d050e2d241cd839f02ae2e5409781848283050401c443f8dd6002444786e5050e10fa4cac72f0b6e39fa447c287194631cc37286471ffe22044ca8c83111e47e4488859f26312656651834d224510fe1a683d51f0e10241cbd26107350e4e2048910868b426421f40278dca0f7c1a28d2d0c8e29dc013839f23120a1c4ca8393072e180c925443f887e20463758008887f2e54143843f1a5a191c53f931b0c06363462e86bb0a2a202c1cc84551d911a16343868501b91f5664f8b22887f10fc647478f87ee0e8c5a4443fa1322bfc3c78c990d860d345ca843f07462fdc53f820b025e368437888851c2e0b5c44183e316961e7c7549302887f2bfc5ca87d5079e310421f818b194629fc0978207135a41ea3eacaff172a42545fb820b14fe04bc29b8e668f1f1e3c5ca839f10211e3e143834d0faa0e8c5fb8a7f041604bc49f888507c64e5c0ab81850f161e3c3cf87db10b606ec9c88a5506bd1f565a483e307ee10245fb8ca30faa1f72408d02104b608241e8834d1a5a191c3728287072e20440ff9280a1330824793485190a2493284bc5a70275)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d440938b4f193a114c63c846f0ad2298c772837b02f235643838dda8d333c9c0a3c25d028d065e0cb8bdb032e08340a0824d016a1bb461788810fca09346f48259028e04a42fc8a43182a2da40b092031d7e114c619850f0df6306a094c9d516ce29040948c128337275451b8b60832f1bac05a8141049a1bb410687d30a961a641d88881106e2d8c19e8a831b2e141c5f3846f0a1e28e45f481610a9a167c0cb819b02ea3b9251bca3504422f8a34cc255028e279a2a5c24d016a1bb444088370fca1bac51b91a117ca2fe423783790a9615341f186990b3e3b1c338871318022ae439447d38dd602d40a0824d0dda22043f2820d14ee34ec1f082cd0b361aec5608a1d067a4d7446c85690fa645145474ac195061bac0a0820d14ee34ec1d885f9049a02d43768889109a1bac5608ae708de2084316934308a6196a573c66508a631ca560c0b50dda220441b864d08de05842a5854d0a0e143c2cf866723f230f2541c141150a2a0c0a089d5016a0934376820d14ee34ec0948b9895731cbc2b4412991061f6c4408b370252418a541c14118e929f617582f31fee4d6a53bc20d07c2050412680b50dda220c3ed86eb1a760ec45ce9063024e261c6228c7908de0dec531c16115110dee2cd8ee502ee490c0bc431786f60e62110ce47025214fa106c20d1f7a3c9c106c6eb041a15a210fcac7041e2be2106ca63043e050412680b50dda222c3c68881106e29dc18b8a7d0bf22ea45d38b5f15762efc516894f08de3b1c110820525d204bc4b28675222e19dc0c2820d086a4baa53ec66708a62eba18bc593016a1bb444087e511061f6c35d8a7d067a4d7418b92a30cce114c5274317859a2b1c48187d3062e2c2a53ec2cd12622d8c49787d3062e2e8253bcb9d14e72f5454483f31609298e10f831388a2116429b8312938b2294228927b08b2425210fc141049a02d437688830fb61aec375821f0ad2164c5318bcd138a2bf453e92a31739298e37581410cb6087c1d88de91202199405a8b9d0a7e298c539846f1f9929ce580812f1505298e573812f14c5087e48086eb0ad209541ee86bb0b26087c33288fd228a2ffc5828df1122d087e4e280b515fa29f45fa8c71040a373c10f419f805a067a45fc72f216100be36588be804300bc010444b8d5e112a24fc0e9093d292e3978a4a9467020c60c417b871205ea1c1c4d3070528ae17c8648822f0e9408b4a1b81823b521fdd2c107f50ee61e183b8865303ac19447898ca61e22189c8a506250fce363931687e30c7c1f9402180420fc2425c0ef27c500360ef800c8897112c425485f8906217a4fbd3bb1e01251e9068f1684cf41d4766414384ce050a0a0c141120201a47de4141827a27840a089471aa527864d28b9d1343114c4fc49478caa26847234129808e1f9419e935d025105060a090ce86d3285c3328a1a84ef1f5c3328239847229cc519894684732b044fb820f15e505060a08fbd1e4d050637585690d76164c1e9914504720f4c034813d016a1bcc44187db06d2050411d82770cca2e547058b37145204bc55b4277816a1bac37988830fb60ec45ce8277166e28ac0978ab886d3023401680cb019a4a6c72741418d76164c03481410cca27120a0c0b5027a1bac3798881106e08e403483b1173a09dc1b483990a2e164c1e986bb0292478c2f68245034216d422a80dd00fa05021b4caef025e23f213bc53f174a28ac55c82051ccd08e609e80690c71074e15f86310569051e9df8e5082830a1419582b4827b39a412a86bd0dd636641a3800706d205040a382771baa04f40e98f490acd052604e89e0828339a412a814119fa082403483dd14ed0506734836904aa001c1a38d9907ba4b0c0a481ff047211340a04aef960e27ec55c8ae710362bba789c77105e50da61b48e69a77a3c9a665c3e904411cfe1ef91f28bf710f42ad43ef99964a921bdc44d06f5096e1a386bd22d60fbc12d800686f711541a4437982c239a482f4305881a49b41b94239850208e213acc9d18ba0de45ca412982521f940b0905f06f6087418282750f7a1cfc2fd85111009354e79383990d8e354c7894eaf86622cd2709c70705d5375e3338bdc9b3f327464c8ca31a8b19cc56449c193822e72677c1612405310e9ab8430977b1cc4548cb25073129de47e8cab13ae081448086c7149a04c44e6c9cd18c929363788da111060c7c3cf8eaf05e508e61648238940f30f43338c8690df01a459a469fa302477487d464d9876199c63c436980d20e621aec1f503e61c9a1a5c56f10dd067e1e98035003e3b3470982c7033e0372126c6c31521088e0a1825b049a088a0a1c3df23260db40a1834884470f7c1a5834906d102d63758d2d0c8e02d4503800904460d743638a7724f6331c35885ff0432049c0a08d451815088e05a86eb0012281c0138d2d0c8e19345e8869f24f6331c35885ff04323fec09381411106088c630486990d218543588a4c95231b143638bbc940f02d45038a91217637a2603c3e10332073a548c0b50c9a193c64c8a0708a63112503c0b514ee2a445038c0b016a301c567835d0a7e049c4c39096980f0d74594c33d16510bbe17782ea952302d43268a9117312ca609b8ed89523009c5e886c718c21bc4441882d268a2a1253bcddf0d3f193405a8b4e86bb009c5d440b58d3e01a405a8de881ab) (ReplayFast.packedGroup 6 0x2a240988b04846f14542ae820c843302d45448b05199632ba106c0b50d8e1bb444688011116215c3eb8de508360f8c35e8c93160a32bc83c83470c46167c7189047239d02ee0cb820301721b1c1e9821904aa02ec6328a89041a2c1205dc0d50aba086412a83d3032e080c05c80b50d8e1bb444588570fae08dc22988a508a2116405d8425044d08de05c8203032e08643eb813d016a1b1c376888d10021bac20d83e30a76188c4558ff70cb64cda10cc197017202d436386ed11061f6c5ce81d395124a8c5824197817203540cb81d307ce3c9c12e80d118ca02d436386ed110620b410c41d3832e02e405a86c70dda220c3ed80d5173a0f9c63290851511001e11b8006832f065c12a81d301aa02e405a86c70dda220c416896b18ca086600388ad024e4a74643419783a60f4c10180b9016a1b1c376888d1002220c3ed86eb07622e7459b823b032e1ae40348a7d063e42342b593b918ce42145454197816a1b1c05c86ed11061f6c0cb8b9c83a734ec2cd80d507a602e405a86c70dda220c3ed86eb173a3dfc83181270aba41641cc919b03a61ce2101c0b917fd051e0988a4c81772b344fd8af723f62b4a05cc6c701aa02d40a38203027a1bb44418881111a1e7c8008801043202ec11f86c70cd242bc8548b35153a02e46a4820502623f747db81b50b1e10a211fc21904b502ee05d8fbd0433035405d8203027a02d436386ed110620b411f83d3028e09d44468801043225ac4409001059a02e413183790a224d4c547421984ba331c3588219024e14c452c819b15bd0de609e826307c909d611f80b50d8e051c3768883105a2b1c51c935317c1098e1e9825d0d721a7c8a280c91702098c1579020847f02ec1898203828e02ec11f80b50d8e1bb444187db09da02d436386ed11061f6c334866704062c5211fc23f016a1b1c37688830fb6051c05d825907a609d436382ff20c62ab40cd8a1c85ff2afc0e48a5884eb02d405d81470d8e1bb444187db0cce2684101d06308a62b540978a4e828f035405d80b50d8e1bb4441882d06f20bfc09e820304ea051c12e851101a2001c4568127253a322c6a28c8484eb02d406a80bb06f20bfc09e820307ba0342101c14704ba1b1c376888d100222048008883105a1bac8e18275059a0f7c28880b904060d1c29740b9918e2b246a28de5211a19e433d81df13aa274405c42038406322a17fc0d505fe02d436386ed11061f6c1f384ec8a2331ac6a28c6089db19a485790a9210a2c521eec59721f60f7434f42ff8dd60ec41bc80b50d8e1bb444688011102400444187db0176035412c806907a629f418f84ed0a223dfc84682fe8a2327046ce8ba089db1bac1e986b9277215ac1e9918d03a71b7c0e94379816a02ec06a823f06f2096a1eec4dd117d0de60a3825d07be1b1c3768883105a1bac1bc831717c20f74157823706d90f760a383df04c6484c491919f17d10c5e0a3856a84eb051c1ef86b91a81096e3348b26847f08fc5f08a391de62d8a11fc0bb08a6375a0e9c5151fc211642288ec881773c9c4f3866503a604f46cf81d3017614a406a86df04b5074e33280bb0a5209d205dc0bb167202ec0e9823f062e199412a83dd0d8e294c56c8205000e10960938a4c862f02ec5ef423f83a609541ee80bb027a1af45ef8ffb111a20043328a5318b208fc62a93b91a8a317a11fc20f083a0c7c11f40bb83a63c9c36380d5016a1bb4446880113ce199405d855d027a1bac32d825507ba08e420e831f0fa20bcc7fb8baa817709549df831701750f965858d451605074e0e98b3903a6035431d83e70cca37a458880b50d8e1bb444087e5067a4d742ae8669153624541f28b4287cf157406841d3816a1b1c37688830fb6074c3328b7320c6049c50b89871869074e06a80b50d8e1bb4446880111061f6c37583b113ce0f9c3328425134a145435d83d3016a1bac59b823b0292113422a855d00fa08e47a9841d164a196c18f93b70dc60bac0e982351aa91096510842515a10f9e05a86c70dda220c3ed866507323dfc5ca437b8b9a3eb21bcc8a510d1093650989ef1545035606a90ce847f119461a4221861a0a2a106c131033708145264197a0c6049c1f341418bf219dc992412985924c2206ac0d5175203540948141041a24047d485f90b361bac1f08bbf104219cc5ec8ab923c9050606a8bd4825303540a08bd081ab1bac0a0820d032e066c110824d016a1bb409480d51bd217e42cd88830fb6220435d869916d10356595866d184a114c06a4129825230aa110c1471bd1066e0cb820d0282093405a86ed110208842a5837b033614fc2a385f90dda2224426846f0c5a09bc0318ec70cea220441b87e5102e2d8c51c8967164e3afc0b083791c8e08fc28985110a9a1d04229891d1fe613b45ee454793ce152a29fc669163d0dee0a389e68443151c375853f06f608842fc8197041a166c0a0824d016a1bb444088830fb61aec4478699a0c63afc093850708b2114406883d520b2073c70f81991db61ad48a286e88a8f065c793453f86f608841068141049a02d43768889028e19942fc884d049a02d4375865b18e611bc4108d9f14fe18b4338834702c209ac77e912b02f108861bd8197041a0504126853f13aa02d4376888118ea2e641108a848a7f051c332854686f7065c10681410dd61a641d88b9d0a7e)) (q (ReplayFast.packedGroup 6 0x2cd46228667185e1934237802f190e145c1e9859308b21144443864f0782251a514c209016a24ee504909908d62e4a449c2d5140502a62cb83db01511b1e75786c68a7f0d341e783f7154e070c29f4887a76a4d7c2c14787869e1e1a363c2030b670fdc216434382de16ca113c1f50489080e9708227166a001c10183428d073eec64943438686466c9db845108b20fec164868287f7166c01c8537180d0d0e36380b50dde220c416888684072cd411380070b22224c1f0819d0686080c22e844507f50d9e2208366910f28244918a068a77199c657446b826e1a546c586ec844f1bac235856b08d6001c59a83d9041202d435c888705fe24ec37688830fb620b4113906306b6360c5db4227844e2de2235c007166a082405a853b08d6288c8b98a7325be199c19e8ad525d2293a511c33107b21cc4511446b955a2dc45c78b69143a1bcc275820708d5288e1fe84328a771ae429d4a21944645e2509c70d05e5006e10e8a2b0035279e6c89302910f1cdc60643d1a2120f4236fc5270465141e35784018dbe156a1e8c22d23390dee21d925b110d0d9e1bd8ed0868f1cc420092f6862b19ac61c420984120d1c18a850684bb390c80b420987a20974856820913cd09761b3825d1a6127ee45683ada0ba4ac21b3c3ad07a20d9c2298b7f0ad527be2378ee493db0c7c74249e784ba296a4e8cc230d192716060807c9383160c0fa831286cf0e6412e836725c9258e4b19322847f0a2c2a7823e92a345f44a849a1a2c625be884860692a3437439348bf9ab21c9a12ec06b04ba0824003452d9a7a39946b9817f1d850e7e2968a4284bb3c9c12e88bf073e408248ac951149d14fe29f83c68f9b083c3e648c38f22064245fc06b000d22b610281b48f9b081454b4465a6ee352a1d6c8bf115a09743e683ad00d6001c6018cb117ae0fa454686611b3a227c4008c4925ca106420d831f040a119458448bfa77a22b603580070f9a0eb469848a58cda2d5a1e5c3c508260f140f783ca86ff14dc1bf48698dc6159a33ac0ff232e43a419c45718cea15c46a547f19e0a08823e9cb130cda2d12289d2730a251f4674390168f9b408412e8347243e3c9a39fc0db1be9147e28f8ee08df731ac6b38c648dd3001c97246ad8522058a34fc6cd0e2e1f3444d464fa74a0baa110c2bf04420aea2a3c13d141d10be2178a8c8a27293c3358a7e88e316546d2442f8c9e29fa1ebc6d71ba10eae06d90ca875303ec179439d81ae031419c436d9d5228d2189d2450b050956625866b1941088e6d88f5303023baa09ec66d14fd01ae035813d07ae0ea4238804d00fa012c1b6413d87ae1af4189813d0b2e1cdc387413d827a0c4c1d4934f073a15ac9a682a5075504f61898da7256a04f418983a907ae088c12a8331006e1cfc217413d9e4e0d9c18983a91e4e04f42b5442f885e15aa189c31300d609742a38d8508b50c4e1d4806b0a8e0f5c1b692af0d621ab435e851280d71a7c1b383a90d3e0c4c79383d71bda095469a814900d50c4e34f83130abe0d9c22d469f8ad60ea429b925c8d3314dc97e467b915213f233ccf6b08fe3d8233ac96f030606047294623806a11822e6c59b0b3a116a2b8d30f1ac9152e0648a6c8a7f49841c8452d8a7e29e21bcc52d1b1d0c4e1bc83130a8f164c89643138ad20c4c1bc43e787ce30ba29fc4eb149d14ee2c990268a5f14bc30d861d1f9d14be7cb86191f4110be39a8f89085d14b67cb847f1f350eae1eb83ab0e6a10da289c059218d144607080e91c050de61bc85668a0f0d9c79342dd85ba2e12276cc110fe22ccc61044a7807e00f4001442f8ae210ba238c737094d058e238816288ef114c27e4429843a28ac9cd41639b623f5423f8fcc82b3058c0ac44258b16378a1f3cd6f18650f962758c4a82b331bc64b85a902b1058e819816302b10f769a48fd286ff016431a803502990c4e39a83d715220c4c5928b3486f30d9c67e8f26869335c46c043179e6a3cec79b8ec108760dfa13ac6e10ed5080e28b82030886161a131c465257e474c114808d00b6110c430423f86361c9211bc73923c5089e94e8b88843341e44618cb4841b16dc6cd42038a2e48bc12241d38cca2eb20cdc2071641065e2fe8894828f26e48eb89028287081410f413da77e11440a140d593da11da05dc17724e502e674391d2800f02e45ea80b91f5202ec00380b907a6035412a8197174e199c5168abb12762ecc1028453149a04c45db40d581760f4c0cb8259000e02e45d38b5f145a2aec49d812f033502ee05d80b91f5102ee05c800707a602ec09e8255032e2e9c06a8abb145a2f245e88bb7041e1b0c0a340d5914a09541e992c3138a116422883491b9a444c11340bb817202ec0348900817702d400383d301721bcc44187db01762e9c5af8a2d15762f245e8812f041e1b0c52640bb847609643328ab716ba3d64514400781723ea406a80bb03a604f405c80b507ba4534441882d04aa15740038bb683a702e405d86eb062e240205dc0b901762d7c5168d8d176d02ee05d855d01a902ee375856b016a02e405d86f31116215c0cb8453175228b45d991fb1791065e05c890081772e9c05cc0d5016a1b1c05c86ed11061f6c10181970176074c5ce813d0432083487d869f0b761cbc26e85f50b2a2cd2106c237016a1b1c3768883105a319410685070a5a) (q (ReplayFast.packedGroup 6 0x1b341bb91b920d92c1e19e83e91e55252e399856318162bec2b08c1515ea30cc4a58b911751252e19e816126aa1f9c82f920307c6252c5ed4b01841e46c257dc3a715f52bf61a68af518661adc78692651816306c09a8ac895f72bd46198ba90f122bec60a8a43075e15841f38bdb2092307a57dc78915ea30cc5d4820916d2290c0b083af17b6480c3a8889f07ce367257acaa915ea40b45ed4af595f6302c57a8ba9067a1b543968a4315ee421409a8c1f0fb215843f28c1520be14245b786d295f72bd45d4872d1486158c2af8c1f182a176403b8ace95ef04d44ff8a5f8fb620b452f4af5949a37a2557c55f18292aa61048b6894cf20b43ed878694bf0d6c34e8ef0949b1cb45c84a45874e2d224e2c01d138928ae13289468cf30994128803886e319e46c043258c4a1354986428981de0b543e182050649089e11381d4843f2bd41b8820717d9050e10f820702862fc2094c80b051204a24e0cdab1b5e15bc6b5496f84520824134487f8e6e1d0a42ec0e5155d17a63bf88090a86134c55485e88a4f149c116485194622982311c01f0c450c3e18788768d1739b46be817f1d9506b647581ad08fe34ba289c4d709aa3f2a276c01f06a245aa1eec2f914550e1e5228a8708de299a1bfc72d0765073643f8ece816f073405b868a85071dc4113d1ad26c5073605b85690aca07341d9870513820ecc38387050cae1b6c1a782b7149a00d41a88e491d6e49841b282bd22b21dc480980c92121073605b856910a21b6c1a786b7069a25bc77a40b78ad23c9c0e68de912aa0a7c14c8293044e392431c8afd016d089e0e68565089a0a1c2b485650e5a1b6c35b828304fe14cc1c341cd8ad21b6c0e687010e0e297c0e6885d044e18e42b485650db61c04383870517de13b428b80a4844f1594490837f07ba089c28941cd92420a1c42e829f05320a4c0e686390aca0f8427e859b17de043c93980b7073e0f9c7eb44ed8b9e2bdc0ac932a839b0a4c14c829f09da073478444ed8aca0f7411380b7160d0f7627e85cf15ee0f742768daf1d2e060c7a84a5f852e0a44789485d8aca0a1c22685690db61adc13f8b0087bb173c42e896d14020f745a68a5f14762bea1eec3dd1b5d2c1e9398a42960311542998af3007102de27e896d06de2174939839f1b5a3ee47c18ee7020a076c05b4afd871616c257cc4dd1d490e1e80d8607070d2bde2e784fd073e297c7e9469189ba1a42579c351209500962298024945728ac25b4aefa07e3382189c6ab06250956377825495cf138c3224ae59f2e134c7ce4921822e159c49081170ad12b66329870095ab0b242704ad38e72466a4e8c9d11d4906b60d68f0f035a37f472d4ad19c4a2fca566c4590a312b2690790672539174637385d093230d444c84ac78db61ccc3804ac18e662e4255fc10f1c712ae632a9296956f0b4c7d7425b84b62ffa551c6db0ca642e254bc20515c90e561a68395078d2a2e22784571c49130674384c095070f4c7c34a7da09e06ea403c551100d14fe75a86e70a7d29de143820914ee494c9b182ba8ba30d4495d4117869a0fdc1e78116887f10fc2e8928894b70cc452d49c1850e29f493089c110a31b6c35b83138d5e1acc4284227a4c2089c1894a7d850e3ae253bc3510226294a539c34d07a6102c204901a8d171b843454a63a40e45ea189c58d06250f9664a83e51861067e202819e8627145c1894a53850e3ada527c6e108122c8a50aca1506712646290899080530b240144a4d8d76154c7904a41803a00c42304a378c1232aa2dac595258216d406e468b88121a2a1a7c033069e09fc9264a35809e1182448c0a307c216744c3889103a128a600389bb841226de05a886f0da22d443798883130e049c33280a3173a37644bd4891822a403a02bc05704d121be30483988da31b4400347d79a922872368c0b50412199436887d710de22442cc86bb2052182448b4891973a18244eb8e9f18c921be43786d1114a1f5c39886bb0b324b3a437c86f0cda221e59e846b153921be3368b148da319941048b9d21de220c3ed86d090432ab45c48b79171e4a7485b81a9241d1f5e30482091cde19ac377823b1c8e2eca3c3c137136d182e3f387db0c162cda377c02f07311b465448b050c9f4a8c5ea464d866e0cbc94580dc8c0304d44dd451f8d6e147a0a0c6d102811386302878688971384225438383d20e0a29dc44d20050fb6104914e86e3105475440a587260292101c3db265d00be4378025840600bc0128b3507da0f84448845908a20f847c282c907f500961b8802f0d8e080c1f6802501a10fb6375856b06e30dc401785970e5e435459a4371840600bc1b886c7166a00961a6802508b211441fd860105924a3a1cbc34d072e0f1a1b8c0b507da0dc43778883105a282481b864c87db2cd410186e7005e165c1ea8203069a1ae4884918f25de027c0ea402f805e14ec98d402f966a00bc51486b907d914ee05a86f31116215c514855d0d8e082459a9099188a14ec1e986c3172630fc5ee8a4f041604bc526402f805e1b1c05a8a290d72193c6268c45166a1bac39c86f3110240043eb858d23c51f5e6238673187e4e3461e464f805e1b1c05a86f31116215c29dc667185e324c3eb91f6805f00bc626802f145215746228c470bf219cc3268821181100be29d8a29016a1bcc44088370aba) (ReplayFast.packedGroup 6 0x1147ce85dd147d10e623985370c4615ac0068cf50db24be421c44738a6e159221cd1b30c1e184415d4417a26a21e2144cf330512363c1dec00d00550bde29b8209029d0a2603684d4845b12a4377418d822609f20bdc5431f2d048e0ee81db1f2a05ec76b4045808a3e5a086cf1526f23e62022c5390aaa127c76b400d818604347cd80df06f23e5c07d80f500ca131c23e8f911c2a3ccc7cf808102461d843b180451f420bf43b6800d0511011607d8f9100ca04347cd84c71e6603d470a808102461d844258f95008a12447ce40459e66077c0224123809e063425484ab1f32110c091845d0a6e3a020c6c23d05563dc2022c10d1f36131c032818d008a3e62091cacb042e184c7b84045809e03d470a80811e6603ec7c880df05563dc402282d502461d8404b88d70f8612a474081a70d31048e06f8cf5109621647ca82f71f1e132c1de86330245063602780f51c2a020479980fb1f2204347cd84c700ca037c06480c719ea12ac1558f71008a08f416a87610f76212c17b8f951f1e446434683bd0e3a048e32a862f2212178a086c0f901fa38546c7855722f208b47d080fd1e6603e470a80ff1f22037c3aa87570eb21d8c086812302ce3a0420b8d8f00be00f40408f9715ca120429b8059109621747cf8f951f1e10e47b8818d0f8510e644b8613095225bc1668096882f363c01e85eb1f2e120402c8f9f09fa12a411e80971ee20b34168861312de3e3a086c22d1f423ccc07c8e150246059c0868e80831b06ac1e08f1482cf1d5c3b1938a8247077c0ee81db1f3a3e5476b8555114504367cb875b0f5e1d543bf8557045a3e8407e8d8f00be3ccc07c8e1501fe3e4406f80c5087213345728f990bd6048c29c85551dae04340b38f15020606344678721034e44e47ca41238bd6228c0918f951e2a105c8c344398eaa2024040884b1f2a10e429c88a31f3a17a46da8ed6887311cc99e84391f3212cc250455781fa363c79984d58b5e060c7408113096b14dc104900e86c30f047c7422d9f2e135407f8f9105fa03f46c7805f01f2385401e80811e66037c062822d06c224ac3ac90fd157a16bc6da8e8086c33ccc0ef828983b2076c7ce8f15096a3b5a116cf33045a077c0ed8f9d0aaa3b5a116cf9709aa03fc7c882fd01fa363c02f80f91c2a00f40408f3301be03140608cf512561db442c87590ec61f3c87e8abd0b5e2abc1448e810aa2155c0b78f710a6e08b47908361201d2b2e22f86350952232c7404aaf9e66363c2d7818321463a02554ccdf0e1d291635b872d25e128f61f18a4491f31ae48054869821e3f623a1c259005d1a0611d8f78897f113c84f8b46879b1b5c434424d849a28f4565812f16c90db61e986b904b22aa425f8457198e1ac4229927b148601a416686090e1e1d0c0a484bb00fa0db45c8856a86db08240a7868105fe0f340a1c14311f1087e10f836c879b39847368e631a6e39c424183cc897f0f6419884be955319641e98743164a15aa53ec6590ad50dee032808706f512fe38784bf05e5290e8d283e120d2022c4c3811508ae113c50bc2c9007127b610588010f4e10744f68d76936f1c1404c498d825e4a8c1038a7c92f312cc27e894b8ac6116a49cca17145225ca44bc61308b51b1e2d38939112d0f2e1048b9c86d700f4070836b191a0252092c6af0d62049213ec537201d08c613e8231079519de4478b9c8bc714cc2304573810a45da1b8c3710ae6120423e8d7c8ae73d742418d78892b19dc24a456d97ae26dc5e643e78ada173a1c9c57b0b9d097e1ed86b90e62402a114c23b0bc5030e06183e7016a30c2061c573018630cc6f48aa9159e0f9c6188979045200bc00383d516fe10247c2845715ea0b24068422995522b3c1ea80c3186637a435c93b9018630cc5548acf07ce08245b48c310476434c5d4839318360f547c282291f0e06640c5834d1bd225e460f898d182a097c35c90a08ae7030c6198de90d720f9c1048b6915522b3c618873107b6402c363823b1296030c6198aa919d62b3a061cde901862f6c5548acf0d7241042b98aa9159e0964068457387ce30c40618bdb21de220c41683e7186200bc0358b6908a6302c29881351485030e1f38c3115522b3c4bc85731bd22abc1f183e917520d341ea83c5263e06640ca80c3005e2b646ef4af5889e218256cc2c70592115c72180b881872aa456783e307d22ea41a6931f0332244460d83d5078a1ae41f38c3112f208a46ef82651db62fcc0618c14955f37a41f38c310fda30bc1f38c310ce210546b78fa7000d15ce1f384150e221ce460f8c3121de220c3ed8aa9159e37a41048b69155e0d641af869d0676049c1ea894d0ae6306a557c3e718622aa4567823b1f4600ba554caa907ce30c455786ef181219ac3378c2704b22cb2557d36f184e114c1f38c31016a11ac605494ba1a62ea21f3cde907ce290a3fcc6d715b10f9e5548af51866252c60f8aaf022e2f6c1078afb07c641ac3fc900121ce305457e85fd185a0f9c9344afb9296307c557811717b6083c1a6835715f62bd46198b13181604d45648c1b26422c7e0a78e6696271b6c5c887070abe0e52557c94b183e2bd46198ba916262abc1f48bdb0e6a157c60a85d9266a2b3a557c33d15ea30cc8328aae96272ea457a8c331296307c57d8c0b026a414c60a86d9160e2f6c32c92b89623)))) (q (q (ReplayFast.packedGroup 6 0x13746f043038d564dac2c042d981aa2a82144c2d9037509a6295855884c7114c017424d86fa05da10dc24d071e11bc4f842199af208560be8d5c83eb016c30a41ed869a279a0eec6c9116907662978ac4837f1ae42f741bd8e1e1a9c1e241ab87a64724359878512ed02861e982f31c26028450b41a1a6ae22fa0bdc20916bd05564b989ac829b04c40978b5882531dc4113410981c603947a540f194861d0a058cb9d0162278409480b5021226943798883111620b4421885701e2223c086882117421cc41b640f193c204a405a86f31106210c0588b8f16f204245c4850b16e2123c6ab8831174102c609489e1016a1bcc44588571106210c416800716c62e3c08489f9021a2ab44108ba10dc203c4058412993c22de40848b89111e0f4c0948ba10d8227e408687d7155904a64d286b90eea27e2084c9a5024604240174123816a2e742c789a50d7227845bc893302464b3c0788ba121de22043349001162a052c5af817b170604a40d085c4825317041e7858f02520534227815501ba0cb42cf809d20da0bcc1f18a2a82f725fc877414d879e0b1c1fc83c88253068c1e786b90b1e04a422789470cf210841e082ea82970fdc094844f128d04a613280a11a69048e4d28b9d0b1e1ae44998007111e478c0788ba107a60d340918c0f0592113c22b89f682470d3405a8b9d0b1e1ae41f186431abe167c85e844f1d16115c4bb86790251042e35c8a4301a24104003834d0ef22442084c2590ef903c649789310e221cbc3988b8f16c604241b780270de6222c4468857100203c4556820b20f247842f2841d03d60bec26480f30fe503c6078810b021b2e744d28a43111d042e5bc810b0e362e0a085c7110e0a1cc43978b8f02162ab45b1851d016a1bcc441888b0f3e215c17f821882172d8c556820b125e24c45c4800706de009c37991e11116223442b880112be41e420e84c901e6169417d87f282131cc400340f18e5a2e7c0788df908a62e52078c72d173e1cbc5c7873116c6287410786f31116215c2f284e7111a2004915841d07c60c7c5ce8263111d02c610591e10de60f8c528888a80a3014408a81bd029500de01b802304d1012629b820914fa108a022c5b70ed60c741dd4019819607c409280388027031c188863c801b3ccc144800d0032077c0248f9b037e03c42ee8e15002612a48e381a7042a01143d640138026011602481bf1c2a01143b88378808b1d640248f9b01e201147408289077a48746c74013809200647cd85dd01e2004c7cc8827202901d664684928093042476b80451d0200640bd91b50f061eb403a8289009202c424b85db00263e640d58e15097a13f2024c01902123b5c0bd80451d0204140098f99099e077c043828919ea1dbc07180e91c2a363c02484bd116219ea084c0131f32006426781df010e011474082892026363c01f80e902123c540f690fd0116003417a80dd09ba3e84184830306c23e52084cd8f008a3a040098f990696006203ac0451d02069c0d7874f1c29006600c8075037e05341bc40759f3a003489940199f3a01147408289001a0ef46c7803f01d201d43ab87630032136c2f584ff095212f40864019851201147408f9d077a363c01f80e900ea1d7c41487550f221d647cb8f9b037e385402a81091dae076c00c81f1087104267ce81bf1c2a01540448f9b092230547cb80131f32133421d8289008a3a041de8d8f007e03a403a8755101211d4367875f10521d640328087001a33d40fa801903b2048c0ee8f151f2a046c9198dfb071a3e84884861f0072086c39d8109021620f42a440198112004c7cc84cd00ca021c006885905ea006406e8f9109c63e842b98f8f07be13ca0dfc0451d0206bc0df44919f2e004c7cc80451d0214e42aa933d1dae40948da4439a2863c521efc4a924d505363b88e148027011474080131c2a05340df81af1e65029e25c880e8027015400684b9014e49fc221845d2336004c7cd84d90be613fa009c00d097249fc02a80a70886117421386090a52011474083bd1b1e00fc0d38f97059a023c144847f01da01d43ab909b0f6604e408180130cf2091c7b841bf877a363c7cd80451d02010c1448379037d071e27580c2837f12bc248414d896605320d5c0451d0246d43c08763095a232a0a6c4d9001a1402086c8cb1c290116006804525f2363c2ed8f97029a3e6c1bc84c701da14dc08684a909e210e4413410d81da043402285db051200348e392ef1c2a110c43c8f990ebe12ac412414d821a1d3c70a853700b201142f58f9d1e6617c41448699211e05342598f1502323e640d5856f13e504360868e15038e011424f810d1c2a3ccc0de8f1503b2069c02285db05123e6c07882150f5a1d641de8d8f06f24412086c045034e176c1de8d8f1e6606fc7cd837901c20a2443c810d0eb63e743d78d18837f0f7c78a81bf008a127e67a88a887bf3ccc1de8d8f007a038404880450b2e069c2ed828903161fbc0e887ab07be1d8c04a84a902a1124643c80e122fd04360788289007a21e43ab875b0ec61ebc04a92570fde12a40864019801a006417d8fa11bf63e5221ccd8f0512448220bc33d0faa418a022c5370aca00340158045051213f41cf8f9a808b14e421c8f970a6e0a246c780451f3612f42598e151f32105c2408f9f0ad6016437c9274808b3e5c144847f1e66) (ReplayFast.packedGroup 6 0x9e698988350fc6045c842894484af06cc4de89ab06ea266c041811704f2252436a90070b3e095a1bac06b0abe0dd45c74279937e045c1048949171e09e44cd855f06eb315c4668329826a41ca13cc0830b52095e5c688cc8367278c0d982090e6a1adc12b8203115d095e1e78735261628744c78083010204dc8ed87a1105e14c20d9c209022e1cd435b80830102095c3db82030b1e09e41948207026206cc3d0882f26a50ca6043808111ca23b44778135061313ac298882309610bde4c6894284f3020c0408b8f12921d4c47d4257879e1cd412b930b18ad095e1048117079e1cd435b930b010224944a0898d040623ca0ebcf8913a903d61048930813f1aec2b540238046166c1e98537039d026603e80f503a1008e29b8022805b113427e4023813e111c011803503ae157400c88ab005a026412b83d7172e07c444a83bf033a0f0c2ea90df093e4a94198829d1c26476212bc0990aba027c22683d30b36008c12a845103ae157c00c88ab034e196c0048de909fa119420a83710ae20e7c7c68dc11e06011c1ba425580fa03d40ea4099813e111c2288443089a075c2cd855f0aba0064455802d0662095c12a80990099095e45583d7172e07c444a819d21be0fba12ac4fd0cb600246f4846504aa26ec0b1828f04ae15c41cf42579fde3f9c6e08fbf1e063eac04384cd007e03ac0bf832909ea2a040f4864284ab13f41f28dc11e0605fc546423792c61a2a04fc9870332075c2ae808b0b360f4c35d8237013e420c01c8679059213cc21082ea846f075c198819901160f4c12582f283af157c2ae8ad3005b157c00c83d3005a001c3988b250dde096400c802d000e0f4c5de402d89b2288c2ae80190762237401684531a6100b627e83e51e9d00660168019004a0d3437385150d760f420dfc0e901de368a016c01904ae0d340eb802d05ee0d3435d86e7037e0f4c59281d7050e05bc1cd85990ba2107c2af855d07520f4c7c2873883af06fc2cc834d179e157494141bf804a0e6200cc1bf061214d41e9928d037e0d3429b86e70a2a1aec00c82eb05e601541128287075100661e9928d0d76075c38781bf05be1384012842700aa03dc12a834d0a6e15742af86e70a2a1aec471923d044a117c0b784bd014609e411b842b003244c431f442b869a1aa44714237846e139213cc6e70c6e156c9a8873883af145429b83d3251a09540df834d0aba157c35d8b4b11c648f438781d70e722a0c13c85070e5605bc0b892d514361a120ebc1d7050e18fa0ebc63707521ce40eb868515063ffc4db81a484ab06fc1e980250abe4a3421582eb04aa0d3447186310dce145435d8455044a0abc2e8442b87a64a340df834d11c618c4012855f0a6e0ea45e7845504a90ea6373816f13220f041cd435188121c920dfc0250abe196c0128de906a214dc22683d30a2a11541398987037e0d342ae80250dce1aec4718b250c0e08d45a582eb097a058c2158276837f00941a686e70a2a1aec1b888e30e9e06fc3034351804a0d3437386bb1342238a17bc8e3027e0bda0dfc235169500961a68515037e096401284530abe4b92139c771075201f211bc6e704e616e42e584db09be03241a8801f0dce01f411b86b70abe463c276852106da1bf4295c163018514865368705172108de00f807d0ad614d411b852114da3922290c52106a206fc295802511ba0dc46ef42378d7608da295c035003e00b401986b90c222b42217c42f018513fe35c8a8b0c222fca279c02901a113c61ff83a3275d136669892e51486312226ac939096b336c38744af818e43da256c5d91a46315a0a6c9eb029a2acc09a8a9e895714747fe44a18c96030a24fc0cf03fe2b9a187c311061d066e0cd89e9140a082c505419b8f9a066c549449b893613148a4449b9eba13347b2449780b60fb20e2c3e103890ec610483b089270e9c10484918abe02da247c59721a911d652b9062887311142f1424d823a0932212c0b1173d10160978f2487f3419434e90ea87bf0d7c11d89ec879300bc97243c5804e1bca1dec23b04c50e9612c836d005d0e3601390ee86fb0e8c8ec437988d6315a1b9c3a527290d8639686d514e50d2e36b865326390c664aa886886130e8c143905a86071c1c3828a1485870cc42d941ab8356027424d8404841b05fc6d841198dfe3a52022c72f0b6e01141b9830902321aec12283b52011046608c82c30b6e1cbc73f800682330c0c1068209063225cc161820d008a16dc397837306124d6408c8209132a0ed41d88cdb20110c66106851d0acd0c2610682c3132a1ba2181c94d0233162c2db81190969083602283032542162c106868725ce390c23685b70e5e10941b983b51b490c0e397858b0b9101162db804525ce0c244e842758b163692124cb030c962bfa022c995008a09d418d92e706121a32022c20905860ec413a92e7254216dc2c580450cb6372c124845110da02bc2599013133e0ad2022c27525ce0c248cc8044849303146e5824910d9011610482c3076209d49738309254202bc022927d01b9011697385b70b160c0c0224275a5ce0c2416192a10b6e1cbc2c58ea504ea1dac39482090d5616049ac81ef07620d2c18c81d9000e329a18ccdc706323c8c07e857e86970d2c2db8ea50cb50d2e2db8ea504ea1dac355858b0b024b9c1848fe31b950c262db858b09b2)) (q (ReplayFast.packedGroup 6 0x20c043834d154e31041fb893113ba19a448c82c900a2099407a8903208206744308195137226bc2ff822b087e02e42ba40f5810602048ed898f08a606aa028c3cf0052020c043802f10fe21ec4dc89e50296080a01ac019124100a60d98967006a03d40148209120d00a607a8275006a278c04083570052244c10588b3025e263448483a7010602047018f0b00a2399a014c0f5006a278c01485630ac2095c48540f591b208244988275040a03d40418081025e06c43d087a5209a1ffc1af89b905ae2c6a07ac8d901ea09d44f1808301020814097866d03621e8482692a3129e2b044e440358052240c01a89af036606dc4f181d70abe020c04081b912c2256c2d0850f25a2081c45d41b9837206dc4f181d70abe020c043808104f2266c287837484f3020c04391d704161e743d290570ffe1d9c2ba41d7836e082401a80290366020c043808103ae24a448f88e5171e0c24285820b1081075e0db89e303721cb436a8209006a1adc01481b30106021c04081d7029e09e44c28c5712ae23048eb820b131a04bc3ce8e551cd6250482b83b9165e0d4213cce45135609e44ae41d7806a00a417b88f6836f278c2b189e30106021c0db87a10f3a413482b81d723a215dc28785611305075e4f181b9041200d401488f71252261409b906307a625141d38772836f082401a8029010602040eb81b711ee24a48ed898483af00a40d98083010223a448f91db12ad06de10480290106020419481b703ae081446043298412239417bc8f3065222ba0dcc035005206cc0418087010206e44d9890512d20d544c9850b05ed0d564f181b9005224140d98969006a26cc04180870102157c4d4850f05ef210410288de837306e401a89e30106021c13a82f713560e4c62b83550f3a415c2bc855f13350d560dc82f704ea06cc4b0808301020d540db4393935606cc4b08083010e0204285837590820d5610288cc85ef00d44d789e30e660bdc43588470d6e020c04391d1131e164c8f142f79c6e277404380851a7201a44ea41b9837209d60148902837306cc01a89e30106021c04081b9136625a410588410a16143c4c9855f135106e610480350106021c0dc91d70f3a415c101d1f1135d06e601a81b30106021c48f895d23e221243d38202806b00d40dc82f70372278c01481b304120114472891f06aa2e3a0dcc9e30366020c0408375072609d439681b907a64c2c4ab91db026e24b20dcc3750372278c13a8355a3ae082c3d387a510b61ffc13dc41b07c609ea0dcc27507260dd4041808107361f843d2835503710e6e1aa906284eb0e4c1ba8035073609d44df439b8102263446f4393806a0e4c4f2427587a609d44f1439393c61cb435b83d323c60e4c4a74375806a278c01489050e5a0f4c985837487273e1c2bd8e7e86eb06cc01488e9006a241402288fb13c61cb436a88f315ee22ba1aac04504122e3c09788cc8613082449242f7841224da13dca2f1bcd080e20288ba806b00d410141ab8cce260201ac1b312ce278c2c783d31b4a00d4292852304f500d638882f70612278c2c783d30d6e478c0d9807f01060204019801f006a0d540d189f724da42940d586fd1bed0c264f1858f07a636944ee827b0cca113c4e442f78b1e0f4c4f18da51d16160424e827b93c600a403f8087010a27740a387a30cca213c4e48d390cf20bda014c9e30366497c014427995ee2322134c135160d070609a8c56805300a406840b993ca169c4d14059923219a44ee4029838241c40e086b725e209a4040808500520f0437e8e18805300a40cc8269073607041f0859d04f202e402c81d484f329142598087010202149558e1d14660b1c1e090e31c6638fc808827a83830e6c13c826901020704001839b07c2021c0428e1d14660f040ca8e3307520c240ea8e0713ca0eb471e837507250eb604380810e2638fc26e8e3b0bba26e2184c2690102021c51980851c3a0f04719819507360c221d4c087010242246f38e0706eb2364043808102fa0dd2184c081010e021470e91190baa38fc13dce3d0e2627920e0c27b04d228cc0e0808701020f8435b83090e1d09ee1cd8279894603645c584df04f612942248d611dea0e6c13c89e4873709a41f08591228d0dd62aa8dee86131bf471442f7a6ca275213cc967010626bc4a790cd134509a605182039302199c4ee41b38366080c4f142578106020447088b3121e0eb48ed420380d6158c041808104062494460827911e6045c3a98940840701ac2b086b704ae080c82088e4840715840358257040609e445742038ac201ac12b8203106a1f8c842826904f30f6c8184269822e239a101c13520e6158435b87372102265c10188f484af075c3d0904d105e1e1c50e92b1124d075e041808123b606e4098c131143906ce12b81b313c608240418279061209a4460855f118a030c28785a115ba211441d907f03ad09a61848931010e020c13485750b3e3fd48f8808106ea15944d4933925120bdc47a43758b3e157c36c9007132509a639a8083108a212441d87a7080a3e244ea826906ea157c4c74269810e143c2d0826920fe045c49e4375930601dc47a4309810e020c6a842798e6a1adc0408929119209e44cb855f130a25c409a8117128a0c244c6897d25e223da184c08701020c2213cc929119209e44c28735022e25142ec933511ed) (q (ReplayFast.packedGroup 6 0x1a843528819032a097445585fa86e70f940b880d704821c2435186a70e061adc35d828714a64e5c1b982af03ee468c2b590e30be90f9612086a30d420a1c06183e50c820fbe15782b107ad0f9635c86bb14820c2e35186a1015e1912120c2410d6e1ae432d42dd829e12d2120c6b90d6e090452d824105ba0f9435b810f06150f9635b86b900110c2e3308d2085bb29c435c86b705ba460487d80091a1a048c1568411015e0f6216ec6b70d76090435087030d7a31a42128c9518062bdc54642418d7603cc35c86bd016a043c69083e505ba0c2c67983ef07e228a41b78d0d0cd619945ce8241052a0e8c1568cfb19920c1c25b87bd0ec6218c66982df1ba50fc664e867319450fbe35c8c990cca32921f2c6bb01e602d40878d210df602d467f865f0d7a2e746c68a8887b32ddc06143d7997e0f46685847f1a0d0ef677d8e4d19690ea68d48b8e87070ef48694379803215a213dc737091d07ae232907b07050436086902d01e632b2086cc650c1203cc6988209173a18244eb8cab1926299c10587fb10a609ea079c331078a2234400888b10ae0de41d4810d002e02c45f08c57016a31946308adf131619a4361820b0fba353417d80c30a0a17940f584c901e606e2058c3a904120f440588d8d13f90f4605a820908d602c21e1c3d30816406a1dfc2a7056618521bcc6eb04121094061810d002e0cc41c983c5111a20044458857016a0ea41df83791d3e2f8410590790fba10742f281eb05f613bc274898b18ca19a40dc43bf816a2c143348069110d0ee610480b08753082412f80f1072708241a3c6eb084a23f46c689cc821b0434198412387623432086c12304120d1c855810d0ef90d1e1a38209072602c41d4866918ca08240588d8d13fa08240588331004e11aa1d4cb3d167e34a454e43939be60cc21a3c2090662009c867893b2302103c1e985bb14961cbc2ca8b7f1482390c2fa43358e5e0db2198c017000d074e36f823e81733dd405c8c771c41005e00b8731074a074a12fc6eb215610920e9c017166a097c0e9873107fa1c9480386b9079e0e4c450880c83a702d435f86ed110620b400b8209166a097c22983a8802f3c9c1fe81d30e620cc400b43118e4e138c39241d384120c444dd81d30dd600242b68aff041202c437988830fb64a8c53f432d93761bac058856d15fe0fcc53f431186220ffc21643118c4e0c441ff86e103a61cc480d41d39e4e074c23683470dba0f0c1c9873107b20cd496685bf0c7e272c19680dd086e0a3c37783bf0e3d0cd64e583d903a611b436e8731065a10cc39084030fea0e62196c32d066a0ee20e9cf2704121cc41e889bb07b225ac59281d287a313c41e1c73120a20abc47843bf88da0d1c36e84fb1c860ee62df8ed083a71bbc11d8e6f1c8e074a1d6c0b50dde08ec86981d383a62f2a1d4c6eb215e10941d493150cd22c121d4c6eb215e109498a8a9c87371bac408842487270e4c37580450ad50e4e02286eb0726170c2b443938b1a15f21c6cdbb1df206047af43839d42350c2418ea2817709f405d43818196033c2eb4375878a45321b9c6e1082243143934371874e158c05b42759b3a231c26b83e9067a20043f187510832106c59b903901de077c13a435588a20fea1a8c33d20c61b4c3ec859f0fca1f1c1dd4215846e15c41b8848308fa08546a14329850e49849cb425184a22b32192cb0b08d631aa128c25115a90c862ca8872805300a4192430980523bfa17bc02907050b4e01490fc84f300a481e42758052271a12bc029117108ae0148746842700a448e420380521dba05fc029017d07c6014885883af00a43a041bf805242ca0dcc029212506de2b480190ad5052e388814a836707bc0f88de6835702bc76741979e3229aa0b3c167032e2f145378209171215842b18c6d1a46314a0cbc167178a322c1048a6f1712052c641872d0daa31fc0cb8be915ee27fc62987db25462bc48cd84531f69065e0a58c830d12322a0b3cc8b02962934641414b9916052c63f8167074e37cc52741678412065c5c4414b99161cb41048b8903561b540b3814a835706ac3368b4083572fa4645820917120dcc0cbcbc5067a059c629813314dd059e30489b10ac6124c2af8c6d14de2f14645856304122e2463f85d915e21cb48cd8fb68297314c57b8a6e828f3a7c62941239be60f4c39786e1081239fc1cb92f50b7a1dea085c13514bd04262a8889c81eb0b4416a8f7681733dd41f882d31ef5024e1c0935721ba452c08e9208810f059c55e40858052076c08291b50ede1e043c187630f5a024c190821281071b8c98e40818d3a3bda03fc1bf02123832028c11504f900a6014866513b900a64ee8029016a01446bd886680a306ac0148051082a001c03f808113aa1b940418087139227942fe838d1106210c1a690bd010a26bc8e88579131e065c4d14085805214740858b6b1346240c4c782091a52048a040c087010a34e44f2407f8052014420a80070812272403f888310861e7c104805113ba19a4040891907a6199c6b189811486051a040c02900a210540038083010e02044c789dd126219a48e891db123226bc481819d26090146028807f80521bcc05a802880b30824212405192ce38dc104888310861f6c3cf80511262253c02c80290106020459b823b005e290c229890323b6263a028c6b900fe) (ReplayFast.packedGroup 6 0x1e6c3cb81d70fee119c3a49087099e16b405f83eb0835065e10481590ac6053c0a581471cce1bfc39981890f163a9c0b3c1470fb6418c4169313176903be07781b882b331fc5788159032e08245c4801717d207b41f4816683db082c20d87fb0fb64a8c537415982b22f120cbc01702b2001c644415982b232240cb8aa3114d065e0ac8c89074e005c5f48c7f15e2082c0cb8c8b190a321c08781a98ce63d520cbc1590e22059c6444159878a222c42b815901e6030c00b8be918fe2bc46438e9d0cca30f42298c8282b32bc437582091f6e005c39c83d3084a3a7c6438c53164a3eca00bc0171f6d027e0098722802f027c00b873707ee0df200bcc7f002e07b464340178352176c0cb8c89002e05620f6c09f032e32241e288812002005c64587150f1e32120d4c09f0dce0e8c1a24197822e027a0cac10b10a5051e097813515ad027e04f814719121b446414147813e32240a58bc515e202d41c18146829708245c4409f84122e2404f856118da29bc0a58d231789052e04f856318a5027e04f855f041229bc5c48bc518a60cf4099409f98da027c6458b8702961b540cb8c8b02961b540ca8f1917850656645814b0daa030c0b08f89075e3c644f78c80813f1c442e78735041206542d3809f16b606a450e409f832a169c38885cf0aca1cd404f8a6f025e2ad40d4c161079e0ebc6218ee8813f030c04f8a270b4e418c3f088570bbe291c2cc87b6813f169c36580c303522ad40b090630fb220dc2a6846f013d06a62d386cb040e17647ab906f10a60f8c3cf87db1e4a06ec1ad818b05b60cec9818b18832b1cd41048b8f15d62f04534833d25461f643f2905f07c60f3c7c541558cca321a057c6e703d9027e7c48aec80eb03bc0ef81b8802701d435c86b7013e196c159829f0556185c009409f815e01d403687090d721c2c38186b70d761af43b88edf00123434153809f278e2aa40ea82fe81f703ec0c4413b81fa44ca009c07500261dc46768d01001a10a466640fb82161e2a057c13b015e01d400987090e161adc35d86bd054e1dc409482f312e603ec0aa8cd519b20b545aa413b832a167c35d80f30ce21ae406181a90276236a0d4c1a9032a167c35d80f30ce207ec03a87090e161aec35e812913bd06a6057807500261c2438586bb0d7a1dc41538129045a03ec66c800319aa0a6c66b82f90e9506560d48194837b315c6738b8e835301d43848703202617d20a9c0fd0ca102be0578d0b0186054c23e8d0682a7004c68080750d721adc68682ab0cb633b414f8617001a10a43b88ccc815f404c03ac0c302a602bc03a80130d721adc35d81a9198a32ec0f782b91972196c10e8617273610a43e28cb310262b6c6608cc3098e10ec0de41ef835201d46628cc108fa4e620d4c0750352344c2408d1f03de0aa468541ef8d721adc03a8d1f0cb6185c68980af19f2054c35d8cf1273a10a43e28cd110262b6c68d843b099a06f62b3853908f506a6057847f19ee11fc0d4885f0552341a0d4c153015e01d400986b90d6e0ae415a865b037a185c23f801327424e743de87bf214e1d8c3aa91030d721adc35d86bd08b6188c21184a9047a3374667817f15b6159c6718d110aaa43742628d150426343a07dc6bb0d7a053a057c075015e03ec1ec829d035106f65088cf083530f4406140af81f602ba0a9c0750026341465e8d03024711fc06140fb81f601d406184810906344a07dc075198a030c23e8cc0815f332414e8cbe80eb1c2c00980750d721aec22d84bd05e63c9a03ac703015e0a3c35082a90d46190435b8075194e03ec08784dd0d1a0c7439380c722b503ee5588ae080eb02bc14786a105521a8c02d864101f61ae435d86bd01e602d40878d171a3a332469084cd08761bec1ba845b1dde220c25484bd006e20b466982cd124601d443140fb8d721aec22184b308c502be65f80af0526343468380eb8902030a057ccbf00be004c68080eb0d721aec35e800d05f20af444b8eef1a0e12a425980af006e342401e82cd099a28843dd8ce903f207f44c440af897a333204fc7090d721aec664845b0c46008402784c08027254c1b980af00260cdc14a82991a1a34b4120832f013e32fc1468ced008203ec30b85390d46341c73b890d21c6342a057c09f04821a8c35080c30246033c06c830b015e1902091c0130c9a032c04f8013066e0cbc3858703032a176c0a982a5055e33b465f8123086233a40d3918315dd054e12086a30d42190204fc013066e1adc15692f90246027c3b891b682471c2435c870b0e061adc35d86bd029e135207dc6a10e060d9a009c6a70e16048c33a801307de030a057c2af07ad004e09182411ad20e74009833901f602bc1b980c3229634346858483197d004e35186a101b6004a057c39d1ad21a8c35080ff015e489c19c412386e6090438486b90e161c0c35b86bb0d7a054c53881bd03de07cc0fb81a90762027c0918ce919c217d4217936d02fa41c416e41a982a61c0c120837314e206f40f981ef0c8e0a9415782b10d6e1af404f8ce119da32fc6748ce50bb6060402080e9207e2a3450e910103520d8a0dec32b1f621104209415382a60dcc8a5415386e61c24353870b0e06001c1e381bd05be054c0cac6b7013d054e38486b90e161c0c35b86bb0d7a116c311819502a625cc25a41958e161a9c937832b06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x7942b4410d8186114c32c8ac1074e13f415b829702c502f61e982f30ee2016c32c83a7057d016e22983c8804b3274632802500a70b24949402588a6014c01283d300b615146528c79018611bc62384fd0d060e9c7e4405b9b0e32b41048425005e08ec132805b06aa2c14037c12f1511016e6ad83c480a7361c1a68251217900d61e986090cca00d408b8471146e324c0298c65152200643968c79122e1b2c2d3805b160a082c51e906e80b708241e984710255014e33283d3006a11c46498117146e1824294805b122e014c544405b948a0432029c20f0dca08245ce810b026a2c043c58853030a2b2463c907702ae005c28e80458b3e156a01ac6650c1234c401a8c6511fa3634022403580320d3401a8a8308120ca201ac60911fa08242128665003231e469883c507a60d3448b80bd002e00d4093812f11a62c1201ac3d30c1234c4332801918f20d341e28917017a005c28b86c5041210945488e1704760bac01a806f02920b1c39c84070b69011610489a480270f14096400f80262cd4007801300b6031c92f805d202e014c022843c8157049476d405b801e4acc02985bd0b7e011406e805b0136126202dc563001e4acc02985bf0b7a0374009805b01561bfc03d8209029e030c587896c815708242b1805b001e4acc02985bf0b7a0374061807b029e0da40f5407b8ee201ec821405b80a6003c06185630026011432c805b0ee2126202dc209032d014e0c3865912aa158402d8b87001e030c2b18013041206942ca8597206a05440558053035a013c1539294835b08540d689fc834b003c39985f4832f053c6c981ea830f003c2b1873308b616542fa408994aa0ae421c826280b71ccc73f400f801e158c104925f029d003e36a85eb00b6308c1dd8187001e02242068e42801f072c007808b1c85061e02d85f103a6134204bc77107aa089a02dc0130daa17ac1dd8ea5030e15842b1804504121ccc02d89551bba06940cb828f0a5a072416e8ea7258a025c1368c51176e174c56f426d802e142c778847504da20d45df82050f4e180416a81ba812f2f9c5d3809717c10b7675392c516be2d8c5c18aad02c22faa147c5630412316c1048a1d0bd61ccc14790631cfe28b2147c0450ac6005c3f08833253a29620cbc2090ac6004c2b085eb0e6639fc0cb8a0e834b1b542f583bb1d4a137461189c501fa0c720cbcb3d167e2c546918b1c830f137407f891b10f9016e2f58ea509ba195c4e84053808a06cc9c284d10349004e0098053054e0aac4aa405380a61ccc2f881e680a7158c00982090e66014c2cb83e1032e49da029c0130ac61ccc02d819700a60ba417282e10b2a179c17780c908b61b5406185630026061c44b8213051e154c4e8405b802601142b086d50ac60b74185845b00b6188c3e8430b84b2004e009833300260c2c18985630b2a17c4195865912950cae1048597029e030c17f81ea863b103406e431386261ccc06780d90b7a06ac2fa43138ac61ccc189801d006211741b68a4086270c3c36a80dd0b7e10341dd42498492030a185c2ad05622552009c01314260c2a136caad15d2348c55d4013861615842cb859504da164c22d80450daa1ccc32c8ac100d2004c15c430b8e66079a17dc56306d1074e2f580f915f21402009c01303a50b76009852685b7004c18942c18026498a154c01315e50a36009880684c7004c1f6425f80261dd212ec01317e509060098420846b004c790423380263552116c01320190896009916a8427004c8c741fd802646ca0fcc013200907de0098dfe83e7004c73a41ef8026202a0f6c01325e1079e00991e283cb004c45441e1802608920dac013046506c60098234832f004c8b2419180261c3a0c4c0130d69061e00988a90c26058a0b6c2590259001e0968209000e08ec12c839a825b001c1318007005e04b452181418412097a096c00704c6082409686eb084a2b7c5db83f314b104b61048007016a00bc2548d33066241f43768889109a220c43286eb084a11ac5828abb16062c2c47f833d21a60d8c2fc81410ce618ac6cb8047025a18a410e850d0a16075c1bd87cb0cd20b04331406b8b1e005a003c06b000d059e009849680d701ac793415980264102035c15900d60cb20acc1590dd615ac011856882b31cdc0ac809f13760eb20adc737013d05664dd806b1729055636d87008107030c04184fd0d59052e39a83db11f1051e107906e82570ecc1d392cb0921005e0aa8016817f0cf41f4874c812f04d42848350802f320c00b80971682290c5034097859a3eda037c2870dca0e5a00bca6f0186005c0a38c88802f2bc40a5812f02b2176c0f2801702b6081470b88851b421bc41f992e904760bec441888111160cfc1a0822d0f3e20dc3c6818703120614245806f00e2079c0d881910f2a1e643cb878303ae10d405f816d08ce0fd42d58964802f2bc40a5812f002e1b441e2888311161e7c3ed866d12f61e34095823b048608b404b820517d1025e0c4818500e206ec0da809703c2230c3b04147828e056c1028af082b7005c5f44147829605642b181470412053c2b08e6702b6313c1d38bbb02bf0cf476c415b802e08240ac8563029e052c0a38e670bb6065c02f806f00e20e9c0b3878b0ff620e40c2816102b6057c5d18bb5156a4c4c75586950a1220ac41a869b067e1e9c45681910f2a) (ReplayFast.packedGroup 6 0x2ec0a7900f0f82052c08a80a88177056474c407b875e01ec2cb8d6d0482047a03dc5630412053c1d7812b02b23a6422d8e91017604640918d3f00f600aa05dc5630c460ebc0958209029e158420a85db0bd6404c3a78e971cce34fc00180e303be129c49080bb13b1056674880eb044e34fc8098e9482570564104812b05fd02060409054825b067c096412b82b204aa0b2c1651eba3dac0758d7c82cb059409182271b0105966bc81fb1ec104fe0fd8227043104ae104856302c904862e684d081eb3b9c0be8f4e815f3f4c2b78f1e805b34b429985fd0dae114422c8e1f03110026057856308ee02bc004856304f600b41d0812a805b02bc13d826d04fe0024696802d0d6218140ff813f0abe392425e80f502f2066429d40f583fe064c0e5402d815e09ec136827f0c8e002436b85631a5a19040da802c807334ac07580f4805b00b40c48039024207f472484bd039509fe00480af0dae34b43238bb10a3109ee057864700121b5c96280af0ac613f4809814304f62c9437e8f4d01d635d213dc3d31e4d068e0d181f684db02bc2b1845509f9099647580eb1a5d02be0118453001201a40574089836e04b2004c08904ca11dc00441ab8b4e0fa41fc408984ca13f42cc87b704ca11dc13f81ab011209b413284771b861b3427e859912f22d4c27385330abe499c13d812d0a1e16a43c990eb14f10226136836f04ca11dc27e859916a634b432380888357099423b827f04da0dbc27e859916a634b432383e91b86022636a81ab0e5a14cc80981ad03ce022213fcbfb09422fda13dcc75094231ca136c26504da11dc5e684a117a209b61328d2d09fa114c24942658ac60024229802684c7048c7ea425f8ace1ccc2b383cd0e01094626d8934848b067c0d280168187121c061423b890a030a118c489018508be23480c2844f11f4061421589de030a105c4e9018501c603880c283f7120c06141ef88de030a00bc583002d07ae2c2801683cb161c00b41d38b12005a0e4c5c7002d068e0d18016833b067400b41bb8b22005a0dbc58d002d067e28e8016817b08bc0cf40a9817a02a20cfc27f046103d60cf80f51c360b3c71140f581ea2ada0d8c6ff1e9906b60da823e834b170c00b419f9eee38441688f7c800f001c5464197800e34920b2c00702c9061e003866082db001c63d4163800e300a0a0c007161104be0038c94824b001c65840f3800e2f5a078c00718d102c60038027064234c2057c007161902860038c48806b001c39792e5000e027c6244027800e4b92011c0071a61004e26c80078026001c22980271669001e0138023014200d405784a9000e0f14441879f0fb60ee431d80b11532151c097820506be4e440dd848b127d02c60138007014218ec1dc83c511061e7c01a802315fe02942a340af804e2cc2046c59903cd009e00980070a5200d400c4023815e004c37580f100460f840518027257e0bc415182a1054a0492013c0f1004e02bc009844d08aa023429981b0811b02341fd4027800e1b9c37286e10162009c06180350dd6196c08780f31fb23fb41c28f07028211bc6394141800e1b9437386e10162009c01a8c751936150c0fd40f387e23262078c0b11e4d02d628b8016816302bc2298012815f0e640788b348143001c017c3a3058614fa009c141072605b416183b902820e4c12c801311061f6c07880b101420d6c34b802f1102400405a8209029e05b403480f30dd6043c37d83250e2e3a6c75983e3053a02bc2b340a182820e4c078809d84120bfa017c14107260e9407986eb01e21ce404e8209039205041c980f1016203cc0348259074a4edc01786fb021e02d4104814f02da1bac74d8eb3055e159c3738343089e028204ec393028202d407883b914b211ac4fe406f8b3e327c00b403590de00d41dc83570c120d1a01acb5114520b0c5a88a291b0e0f4c01383c511060ee4306823b00de0bcc04e844d164a02840cf851b097a12e430486eb006a0aa43708739021e17b4272406f96a228a41e2834d111a200418f806f05be2a9c0c38c0e80df2d445148d87004e0f1444183b90c1a08ec0b1866508aa11341e986090dd60bc41648039032e069403789d6834b0f4c06181a504e625b415781ea834b07940db4197863e2d4451483c5111a200408a8c41260a061e1f18419146d058e6ea82c9004b1134012412d8b02005a08bc245002d02f613d815b07310296102812f0511016e4a68016804b11541fd4019804a016c62e83d307322c9400c8c73017a323c1048b9506f2045c3968bf719462dec0b1812d002e145c0528a7f15fe04bc83c885310b61f6c1ef412d991e143c09682c482c72fdc647820f14fd04b664786cb091a197436382e709ce474c11c40bd8186006463980bd193211bc1cc83d308e2097c32d8009021e0fc47f640bd803231cc1e9834d0dca0e64238825f1942328c1e28881017a464400b40bd87a62c946c3851703de11342c985ed1d163f6a02dc02500b60f4c10482c317c202f4034812d18d202d41e280f3110631ac37d879f14121fb452183e315be4c140c58a5905fe22b2096c47125b102f602d82c3017a01a462b8be104120d8408786fb14b2083c0868a43141104360a782ff1ce502f662b83d318d20f1403480f3110231ac37d8739141240049c691ef002d016e12c80bd021a016a092c0c302c6)) (q (ReplayFast.packedGroup 6 0xb76017915c85a340c400342cf9d76001a164cb8b000d0b1e7528006858b379c00342c392aa001a159c02f22f50abe43b8006855b1cb400342a98e66001a152c6f7000d0a8e37a800685431b6c003429d8db2001a147c6d7000d0a2636a800684ff00bc5f6426d805e2b0a131c02f17cd097e0178be084bb00bc5ee4253805e2fda122c02f0671085e0178a38840f00bc5b041fd805e2ffa0ebc02f174d06d637f8006832f1c040034163805e2c9a0acc02f180904ae0178bfc82431be400341158dfa001a083c0070086041c37f8eac820f191c095804305363a0c1538e7b043a041c74682f905663ab43b880030c921504750410780860ab4157812a81cf184411940df805e0eaa04ec19715bd025e0d381588113065c5594085832e2a92025c63f20c21a3a024c04f0c464f1474392aa8087010c10480850112165c7e48049012e0162024c0070086021404487332592069c2ed8f4f00963a5402482090cb2188c9e2845b21ea12a44c38ee726e6076c7c180e7207e38ac3b88dac8123001c2b0865704bd0216042808980963a54021809c810b001c021804b010a1dc400883530cb20482042cdad00a6001c37c865901ea010e003802f022a3f242b1811900923d3c02181a710a207bc10f4043808636b47a780e900963a5401f85290092021478f81070eed021602481191e9e012c29480431b5a03a474a803f24c202447734043800e02147e480650ac604640258e95138a1dc415582b11c56196414f8f831f723d3c0218493001a085c9b0821d08521d94773822f020a075a042c007022a3f242b1811900963a54024895500b202243b8804f005630a471580df01a63d3c7dc8043035e3f4c08b84d3024a49840f780851dcd0456003802f0ac6012c36b80230e023f2402c87710022050c7a740898092047c044404b84123f24025809984fa058c31c404b84120164025853704fa05440a781150b3a02620b1c0070dea183c0fe40f583da116a024cf4f041201246d681831676063474a4049800e08240b180f51d2a012c024856326c6053c08a859701330f5404c404982c603d474a8473000e08240b180f51d2a04642b0814f00920d4c382870702510126003816301ea3a542b0804882c700bc00382091e9e044c74a816302321b642b081990ee2081c1078e2b05b20044380829f05560ac40da800c82c7001c0b1820902263a5493087710aca4d840e58ac106d1058e003802f24c208240898f4f0ac61dc40e581428227044c9b181191b6a031497c40db81b2032406d84db02c5081662b8205171d09062b1800683cb001c0f781e483d700bc5b141e583623d820cbc1e5176e08245bc81eb032e12b452c41eb83ca065c0ac8007001e08245be8bb9005e2f842e98a5c82b308240f2802f17c205645bc41e5800e07943998ac118ba19b43358b3d013e30e20f2c1970a7215920cbcc51000e065c0f283a7176d07960038561041201aa0e6c561000d065e017800717c2065c52c8d7f254631443ed86d918d61cb400789ff18ad065e1048b7882b329646bf8bb680f70e9c003406b805e0bfc0ac402f800e0ebc003802f032e01ec0f2905103d6073439a83530cb2090456f8aff16062aec585866d0d9217dc19e8a9d10ea116c285806a8483001c39a807b032e0d4c32c802f039a090462e8b29179909060cb88bd0cca2a240cb820903d60bfc29888350fc60734017864e8433287c72f41bb9ed2001a0a5c59f0b4606ec0a5420583323b620ffc659000d07ae00381eb00f61cd40cb83530cb2116a0f5c7b9000d07967c48006839b07340cb807b0ac9073600382090db23c644d241c19a7e048c74841b59f0642fc7dc419d8b46067a022c0070db201120ccc1c1171d065e00385350f6d064e53f84a11509061e1298a7882db073400341639e4600d20adc15b00a701640298fcc82b736c46d4800900b101ae0358dec82b308240a18b1e81f704d407d402d805a001a0a3c00712aa32a45fd8c750b4e06ac3658bd10db60554383839507c6051a0a0c34b000d049653a8a870b4e31d208fc027238229ea013c5a9004d038e54385a314e9028603581e480a707ec7e440278b462982011c657000f0824003401983de16a41c640078142001c388842500a600640114007800e04642b480230142049419a8026816b022c0714091820a1dda044c3e71fa5014e03d8007023215a201ac0b50111004e03581ea800f009c01180a1000e00d4029400781420b0c0ad80130412109465b8091023e001a01ac0350ad5043649a831107cd02be05780f39382048c7e58f1d0ade3f1a078c6190c3a36cc006831b0d21016602c80eb044e36b202cc2631b61014e01180590033006407880f306ae004c0138141032e058c0ac93050316014c0b689fb000d014e0b180130282014c1e98e59069a064c2fe810f030e001c102810c8327115c12e415982c6004c0cb814101e20f8c0ac841b040a001a0accd890ff50066009801881e7004c0cb8163024a03cc03483e90d9a418c0c38d948297067400b412f867a1b3427b41198abe0464011412b9a8e3ab40758ea08233114c08c411f81e604bc4c681408233157c013401982c618240928529028200640798d7f000d038e04781e4816306ec12240af815e3f42054c11526e901ee03d80a1016201ee2b183af041204ac39b807b0cb2) (q (ReplayFast.packedGroup 6 0xc740ec407d858601f4148920703b101ae01281ff0232008402bc2b704420a2c063802a808b00940ff825904e60882013c6c900d6082401281190052009c5168bb716be2f24085804510a641da013c1ff07d2023402b8026811b08245c780a31439015e0ff82c300ae01145b6406b804a07fc1048bbf1706009c3398c78804f0cf41f48f9304c208a434f4025804e085c1048027143a01ac014808d145a0cf4366802507d22a1453c8a7f11aa011433688551622266445b8201042209c410581b8804f00a405c8bc90172026c035808d004e083c02285e110a620b41048bb7268a2d7a05cc09b011a01ac36683e90172028e107804520dd026e014808d01aa094c33681630cd6028c12e408d80521594013c06b0052082408c808d143a02442cc8027024228b453f82170cda026c0f38a0a813719b453287c90b4e27f445b901f0d02283a013c08d042e28b4014808d004a064c03587110412287408c83e900ae3f0c2cf8125004e0c448af811703b20ed405e408d811a404c0218105013602ee1138eeb1ea605f429b80ba820b0094046877100d61c4414f82b10556003404d812b020a3d0c7018f290056006c9038f5482571dc46f58edd1da600ac00d92071dd9041602184c702fa076c29b802b1d1239e4098920705ba3f14184409b9dca3d3429b817d1d210236104863924e501ae014820902560b0c04d806b02320234021810514ca0264939408d82320ab46378c73038e19b461d808d167d01ae09582ad051201ac01482090aca04dc06a8331073e0ea409981c715ee30e209bc565008613f419880d4826708245c78bc9067a081453c41058276054c163409b82560b0c323809b03ca00a429c8565026602442548529013607bc77281371d22041439e8e270ee236a401f8abd0eae426c09c81a7028504de09582c304120262099c12b013607bc161864700d600a4772816103ca083c5e4412b813601ac0148c97151e083c09581ef1e9904ae651802901ca01ac64b8a8f041e31f409588a501470464051412b823208240a789df1ccd039664b84fd237a010a051c2091121026e0128a8500d60094014820901362f4c5cd833d014631d408c813318c5028e8858c96813701ac012809b0052324408c8c75041e43e45e8409b80d600940148c6104122e641568289026a2bdc76c833d178d01ae014809b04c6056408c8253055a0824336866b02c601ac116825c8137085c0eb82090a720094014816101360ab42b28ee503de09fc10385d9207609b204dc161025607bc7724057867a0fa480f88b704522c42012c399051e008c0cb870500524a0c072805701360cfc012409b8046115404d807d026e0914159830d0c7d026e1478023032e11543838705018e14dc12a819480af03941478023032e082402b84e70146053404d8639002106561818136829b0a3c011819704124f148c5802b056e18e409b8285060504de0118209057a0afc140918a81470a3c01181970e0e1c1405191d3088618d40ea405781ca08244488029008612bc072828f0046065c3838705041203fc09482bd057e0a0402b40ff81fe0912072c0b900460b0c014820901ca04dc06a809d029a28345c18ae916522efa0a6cb0b02b22e843a28c7c826f010c0a1827b1ea503960a18f53044e3d3206ac209023201aa05cc02913a6324a04bc19520ed01160ce8044812313f41cf8042805302441208209066e00a400789df039a176c05c80d501ca287410d8da9007e3d344d38137012d03961048241066e019a06ac0b900520cdc12081cd04123b94033821a817309041048337005205341c7800f13be03540e680b9001a06c407286251dc60d2477641b1801e06c205cc77104123fdc148829701720bb450141b180da3f0416e834481cb0e3c10d81ef0c4a05f472e8262805303541048241066e053c0078e8f0176392c1888e911cce076c0d8877105560ac414f80031cf23a2400680e522be08740148e9a836308241208337029e003c73381cd1d22392c0e08d3f24e6010c0748a1d070e17ac3a78e97094e150c1318c75144a105c11782f681ab08240078241066e03540a781cd0176392c0988d3f1d22070402185eb0e9e3a5c9398e670a22150c2698a1d070e098c5128257082d04c63b8800305560ac414f8e791d12078c00640d593be05341f480d5036204c412f4091848202421a5c20f04bd02f605e854e86930c448af402f805e32421a3c04f0ee213021a2c02b1b510d0e7e58fcf0e263f02017c02f15090cee2ee80078c8e0cec0918006868316842d48c96804307fc1278020867f0a3c0118bb085b307fc25f41478662116a017c02f028d06c601782d8800f06c4003433b8692001a007c00f000d0c3e187800685f70bec003415582aa001a19cc371000d0cde92f8006843f00bc10f41b38366001a049c02f01250c6618c8006833700bc0cd4303805e0c0a19ac959000d0cce3ae800686632914003432f92f2001a05ec02f01790cb64e88006865700bc4284329958e001a192c37f000d0c863fc8006863b00bc531425b805e096a18dc02f0c750c4e017839c862300bc39f430b8a3e001a06ac02f01a909de0178276847300bc11c42f386a6001a178cb91000d050e017814285df1e2400342eb8b62001a174c3b3000d0b9e815800685cb00bc51d42e1805e280216fc02f1461) (ReplayFast.packedGroup 6 0x440038019039a0a841a782a905e2003440e82b501ee0172006c007001a007c0118209002209040a7801905520bc401482b5062600bc1b48e9a805f082400880070482053c15482f1039a0dbc17f8307000634fc73c862301c242740ba806680530824008800700320734150834f05520bc48c54023841200440038241029e0ca43b882b105560a7c00682ff005d007e00882a903d9006600882a9003208b400f4019800e004415482f10482116c00380110482006410489df029e0734150834f05520bc417484a90b2a3a441c38623004634fc0e080430bd61d3c1978e9724e6000c749926108762a541b58e5680330b34003801105520bc4104801905f60044154800705d2007c0e6859504820bc452084a90412053c150834f1d22188c03280231a7e070402185eb0e9e014c27c84fb1d2e399c253800309a6077c51087bb24e60bd48c186911a4d008e8098346803f004400382a905e2090422d401980220aa400382f1045a0e62008c019000e0a1c01180110aa6294a008c00700320a1c00f82e90e0e008c00882bb278200a41c48e5903e60d9408d824b01be012a014c00705424eb200fc00705b615440a240118032007c01480070412271401d80230ee2001c0aa8a77002100f6131832b05be2a5a01dc119016d007e00c80d5003d00a669982910281007e0038209138a2ae405b4019803e001c104803b1b5200640aa8db10a561c1438384fd01e235d410f84bd002201440e840198242006408c81ff01ea00a201dc029003200ec0ff83d5023208242e68128807700643b88119000e08240aa87050e0e00a41418010805f001c1b78e8900060f7473c402981aa006200fc06d0032082400f803f0052010c2958099038100a6003803d008200ec08c820909fa12f425d84a71c1e4a0c61b84ff0c71007e00c801f024603ac021802f008a060c003820909fa12f425984bb00ae15540b8816f031a00a40968e931d2e4dd44da405780da08249398099044500a6104818d00510116036811904123d4c27e84b30976048404c92731cce15540cc8f51025a168c0f689de805f006400f8123008603ac08c820909fa12a402980730eaa1d5c3bf8763008a015c01784bd031a380c7338095034e0bfa017c0070032007c0758123008613f402980730eae1d8c3aa877f008a015c0b785550952017c25d928305b200bc09e8a20805f006427e84bb096604b425e8803095e1a442548e2d1c5200bc71781df01c610ec24a91ca80af12a41048ec51dd6026425e8e4b119637aa029c4bd0a21011608c8539000e0dbc104939f02d605a47338103201d007e00c8539000e0dbc00f85551dca3d34074816b0302443a00fc0450032001c6a7806d0232082413e8e9105fe4ab416c84fd003d011600c80451e9a0464104863908b612f474880871c4d01167e5806d02320824021852b024218e422d8e9103da0cec0de402f8986144c28180f91c5d00a600881ec803300bc02180190c12001c1048029016e0114045808f138a03ca026c0070412271405b402f8aca00643048007041213f42cc9283016d0066026801900a607bc0ff802e80a7014c02b85650032114c27e8043038e09741078f4c80af159400c84530121014e00c810f16da07fc18c8fcf01d6089c6d99013008501366378c7d18ea098c532820f021e06a463c4027a6260d2a00cc01911a2001c10480b68033001c1048019139e02da00cc027000e08240148045016e030406580cd019e27144ce92d3003101162b280070412045c04580b68053001c1048381016d009e0038209138602da012c2650431007e0ff852a802f02bc0e94007803e082400b800702260094013829d039a065c3b8801101a9009e00f9361000d0096158877105563072003c025003e001c0e682410c4605da003c025002e007c013811902f203145a9804300a60484003919b04ed009e01282090c72005c2b283d3003e22ac01280d50b9a073a012c017003e00949b0833504b204641e9804f005617fc0a4845c804b005c12c8d3303fe1fc200bc01f002e0aa40e6936102ee05e401980d706263c9c190828b03fe0af200bc01f004a4d8400b82a3021205dc0bc811d16a6010c0c4860f000e0c6c2a3820f0fa5009600f8119002e009418d85470fa6188c1078173018a2d4c0158007008500960ff8017a152007c00b936102f203145a98052802f007c4558479021204641798705002e3e9412d82c3041e3d442d18fdc803f007c29c80250052009c23b8564804f00940ff8045004e0504148852a808b0094013825903fe00a4026805700a612bc022405380b2014c1a24057809a007c29c80290aca0094013825903fe031c2bf80ff02b5013600f853900521594013802503fe0b0c02680fd240e0b7406984530086039404880bb0685009e01281ff1a663c1402b401f804a007c13180271a6601aa022c0ff0afd009e012825904b6007e01281ff003e34cc1478029004e114c0168537263a02447758e9905220832013c01f0052159401281ff064217f4699824f03ea1c1414780290106113c9418232803f00a4104801f18ea04640138a8518c22f445cc82691921009e01281ff058632a200fc02503fe0b0c0138c7d004a07fc161802902320a74010819701ca1c14383844f25060b6400f804500d601f40468ff70a9e099a046c2c3057a)))) (q (q (ReplayFast.packedGroup 6 0x14cc147802f0b32079c00e8771089a11540fb80330056031c165801b095200f43b287cb047a0014700403d802200542998537051e007408c844d08aa07dc0198e1f0036002401e800702f214ec0d1818f0936090449a80410c2e43243df939d062d00fe2998015002200bc018828f003a114c2cc81e702ce1dc47b9801b0082185c02b401d8062002400e403d80620024064802b003b006c0b240158012017c0188011048200543b8801700a5005629a802f002a0f4c94c4015803e005400e802d8022070c0a0401f8a660044147801702cd0056004801d00be00c40088241028200b401d80150082066c0b2401d8012017c01882411c9228640318011051e14cc02781e10062004402085528037017c1208142801300c429b8011051e090423b805f005e14cc27e84af095216640f3844d08aa059c07f80792026002403f928303ee00cc1658019033639c47a58f311c1a3d04023876900090046120801120263dcc02f8143002200e43b8801b003a3cbc7a38f5d1c12010400f401d802200e43b882271c0a3cb47a28c1705aa010479a90d105f20874002881f205e3cfc7ad84cb1ec5006e00880390ee200740188f611e963cc4706802b0082031c79e801b0d1a3dba00fcf3905f208743249340803b4f5c008c01f0062046400881650a6e00fc1f3801d023e0d04005803d0086012c930931e807f00fc08c802f000e068402c8031002214dc005803f0232007c299845308b211447f0806105ce3b24032405980ce017c02c806480cf0464003803f005e068401880110a6e002c00f8061830e007202cc031002200bc29a816503ce0cc40cd80358cda08e2008c01f02322d4c128801109fa12a45a9801f00b2007c08c8b5304a200bc81d803108ee0cbc00482770069016608c8251005e40ec018852924c202a49ba8059020600243a7811f1c823db439e8eb0806b3db47b3856f1e21007e0308035003e11dc197401f80ce0464030803500be00c40b28537007a087c0f780a700d60cb400f406b820e36e40438e34803f04640188061006a059402f82e1022e498429b800b003a0b944fa821f000200f40f781b7003e06bc03584b9157d01ae0178a490cde079c0cd406780be00c406d806280c3017c018811900c2036c0e484e302ca00f4170821f03de00047f68fe903f636f2030c11900c2175c02f803116a6018a030c06107a6017c0328453006214cc0178289000e06b402f81b7016a059c15c816d00a501960188b7500c7050c0b24061836e00bc0c8405f805e01da02cc00b001215c202bce0d1e7a3d2c2148f3080a709dc0b2401d80a600747f281fb1b75014e7f88dc502463faa005c00b003e08da005c16512c604fc2b840018002001c3398bd48003000433983ca8003002c02986250c36018c02f80010cfa19fc36483e900ae480c032805903d21fec3fe87db102a2cdc83182430476030c076817f05a5014e02f8001067a19f433f800b2072182c029405f8cda0006000800b8ce607f2000c6730c2e1c44000800b151206ac8428b6d04821bea000c33d0fb241343f280012071002e5448c79210a046437d40018d9219fc33e800100c6188400592030c4a186c1f4833d0ffa226c20d8419118e077c1918279204619bc16b83590fbe1f6440b88050a7a0444101887120d608ac118400b87d21f9c3f487db0ffa3af2000c67303fa0cf433f86c907d2017c0308001001602b49ae90db0fd2091c3fe87b5064e106202fc05f07d20cf433e867f0d92015c81c920304de186c312806503d201643fd87fd0fb620541ad8b37008e091c3d8877f03e2493c03880c280b3106c02c841880bf0cf4339867d0cfe1b2402f406590aa016445b405f87d22a244ed805720bd01660ed80ee80af1d443f4889f0ffa1c6420d80750831014e2fb833d07d21b2409783771622077c3f587e9109a1ff4316841900ca03ba028c33d1132226c44f87db0fd220041ad93112405000e1df8002809b024c001404b849a000a022c9510005010e6ee800280830a6c001403f854a000a01dc295000500e61538002806306d4001402f822a000a014c28f1fbd008e083801f803e089c0fd8d42803f352c0918ea2803b089c0758dbe803300e400a401785de000a009cb5f03d60fa45d0400780f6000e00182c303fe001a008c2c709ba0cb2003c011003e007400b86230006001c00982b507160baa008c003055a001c150801d06ba006400b8623278a116c008800f046a3c6c359838901420b142aa810c803f007400b86230006003c0038a350aca0bac223828c8027000c1568007054200741ae8209031a004c00c8011061e3ec406e80f703962a5454d401d8006001c2048003000e004c157877b0721004e00b8003001e004c2e585648027000c1648019002e116c0098003058e137406482c9005602ba00cc003000e006420482ce8033000c00c8007064a0cb200cc003002e116c311801903660cc49ba40198006005c00781a50ac9005e00880070412046419c40118006003c045801d0062023c06080cf0a06004421c846102320b9c0268016802306ec001400d8b96137416340038032001c00882a905e22cc400882a9000e0ba408782090022001c120832905520bc400f8369029e12a4011800d05260a6474d8e891cf200a417e874b000500a60e084bd0085003600f80230412) (ReplayFast.packedGroup 5 0x360028209171e2e845bc8b831cfa07aa004c00d0012001c0eb400d8012003400782a9002a00440048007177e005c480836d25c1005e58e8017066e2aea00bd2b120ba029200ac005001a002462b8007000a0cdc044400d80120054008800d00122c040038bbe802b00140038bb6802300140068011041e00241ab8007176e025c564810b01f6067c3c5885300da052c0c285e5029e055c0fd857080230734004800f800e2f22006c0090006001c5ec4009800a00240af825e801713f40834009800a000c0af800900162c1c62b81cd18a1002e002800302be31aa004c00520c61f84419878d0fb21f940b0920306020614571802707aa0b4462b40038016003c0068003001213f40314009801a000c7b9877100110036002800b001e15940c581b3095600342cf81a5162e006a006c00711561002001c0050006003c2b2800b04120034008801700da3dcc3b88039008200543018c1d04ee00640c987a904910066002814f1ce238347a588931e61005e0088003002d0046002800f0aca007c00684450022172c1858003001608240a782ad202612f425d8aab003a00940f383b7006e0062006c0050006003c2b2800b0412053c1568a351dde118402a8025002e003425d8aab03ce29540e18018803f00140018447146a005c0028003088e28d4104800b029e003c14486b1044a015401282c1000e0ab431180450aca1abc2ad84bb0202079c52a86930166006600c8a9c800700140078565000e0ab4144802108ae0db42278333047e000c80984af097603fc94180e70571000e00282ad000e002c007820908ae0ccc1b6814f0512000c35786b103f21c3494180ab08f20b1c196844b0a95000e007800b0006018a00ec2ad0976064200bc005001608240a783690045002e1568017001607b4104815105c5002e002800f0aca00742aa801725ba051c104859d16ea054494a803904b2002c48a401d800a003c2b2801725ba001c14482ad003a167481a8213008a25d200ec0050512005c00785650162051c15690d5003a248c4168fa5215227fc12d401d800a42ba00bc2ad03da001400782ad0512116c06890d5002e331c12c81c50d620f041e1401b800a027200ac00518ba1dc400a804901390056002831480230a24162804d0ab5002601c8c1d1669001600280d901ae0044018802f00120c4c1e9803b0052154c1824009801200bc29a81e6801300c40048241000a2d4c0b280c500be017400f819b003200b401a4009a79a001600e89c5005e00441478533002a114c2cc81e702ce002400d803f0056001479682271e5d00ae01f801d1ee6006c0048f47044e3d12002c011002a)) (q (ReplayFast.packedGroup 3 0x6640df82151b91003e0028009001604d412f80511b3a000413a883f05fe049c3f487fd20d606640e68c511036016a006c0050016002409a825f07d22eda005c0030016001c009400b800a002c0018009024e00340b082ff174202042d4805a801b00340e68b82801b2e3c006820f03d50036004800d000a0bfa006cb8f0016000c004812717421b3483785a300b5002e0038b5e8013002c1048009001e0aa404f9098801708240048003000e004c0028007000600241048b8f001e002c448808502f62e840f5800d155a050c3668ac920de01bc1de400b800a0024104800b1b6e4bba005c3a90015003e10480090ced) (q (ReplayFast.packedGroup 2 0xc00090a8800700040018a8f041228740048005000e28b40348259067a0fa454290c103ba1a7c18f826b17563072004c001042d001647e80018412001c0028009001604d40018c6b000a002c004813504be00345db833d00a23674366906d0002135c007920319de0ddc0be815d18a20c1c05f81cd043a) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33659 : (runProg 6 (evenMask 217) (s33659,get4 s33659 0) p33659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h98 h99 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,(R Z4750 u76 76),Z768,Z768⟩,⟨Z1588,(R Z5649 u117 117),Z1588,Z1588⟩,⟨(R u121 Z2542 121),(R Z6934 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),(R Z4893 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,Z5823,Z1828,Z1828⟩,⟨(R Z2848 u56 56),(R Z7097 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4110 u56 56) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1143 7),(R Z5047 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6494 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3119,Z7284,Z3119,Z3119⟩⟩,⟨⟨Z551,(R (R Z4543 u56 56) u120 120),Z551,Z551⟩,⟨Z1373,Z5383,Z1373,Z1373⟩,⟨(R Z2342 u125 125),(R Z6791 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,(R (R Z7524 u28 28) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3670,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4798 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,(R Z5692 u100 100),Z1634,Z1634⟩,⟨Z2626,(R Z6982 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z292,(R Z3895 u76 76),Z292,Z292⟩,⟨(R u84 Z1007 84),Z4939,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1920 u117 117),(R (R Z5860 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),(R Z7153 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,Z5240,Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z6710,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3257,(R Z7377 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4610 u56 56) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1424,(R (R Z5416 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2402,Z6836,Z2402,Z2402⟩,⟨Z3454,(R Z7596 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R (R Z4844 u76 76) u100 100),Z882,Z882⟩,⟨(R Z1680 u34 34),(R Z5739 u117 117),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R Z2663 u99 99),Z7034,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4011 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1044 u29 29),Z4985,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1974 u118 118),(R Z6002 u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3019 57),(R Z7189 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z476,Z4331,Z476,Z476⟩,⟨(R u57 Z1245 57),(R (R Z5289 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2206,Z6739,Z2206,Z2206⟩,⟨Z3321,(R Z7432 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z685,Z4674,Z685,Z685⟩,⟨(R u93 Z1487 93),Z5481,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2438,Z6876,Z2438,Z2438⟩,⟨Z3503,(R (R Z7734 u28 28) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z4869 u76 76),Z907,Z907⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5780 u56 56) u120 120),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2735,(R Z7068 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4055,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5019,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z6194 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z7243,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z503,Z4443,Z503,Z503⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨(R u108 Z2274 108),Z6759,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,(R (R Z7472 u80 80) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4722 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),(R (R Z5614 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6899,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z7820 u99 99),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z773,(R Z4774 u76 76),Z773,Z773⟩,⟨(R u93 Z1592 93),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2560,(R Z6941 u80 80),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z958,Z958⟩,⟨(R Z1843 u44 44),(R (R Z5835 u56 56) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7118 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4195,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1149 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z6546 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),(R Z7293 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4570,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1379,(R (R Z5394 u56 56) u120 120),Z1379,Z1379⟩,⟨(R Z2347 u125 125),(R Z6796 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,(R Z7550 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4807 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1643,(R Z5696 u100 100),Z1643,Z1643⟩,⟨Z2634,(R Z6995 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z296,Z3955,Z296,Z296⟩,⟨(R u84 Z1011 84),Z4947,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1924,(R (R Z5867 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z7161,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z443,Z4283,Z443,Z443⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5247 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2136,(R Z6716 u80 80),Z2136,Z2136⟩,⟨(R Z3261 u125 125),(R (R Z7401 u28 28) u80 80),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z653,Z4619,Z653,Z653⟩,⟨(R u84 Z1431 84),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2413,(R (R Z6841 u28 28) u99 99),Z2413,Z2413⟩,⟨Z3469,(R Z7616 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R Z4852 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5748 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z7042,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z322 71),(R Z4019 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1054 93),Z4990,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1986 7),Z6022,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R (R Z7195 u80 80) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z486,Z4343,Z486,Z486⟩,⟨(R u121 Z1270 121),(R Z5299 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),Z6745,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3327,(R Z7441 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z696,(R (R Z4683 u56 56) u120 120),Z696,Z696⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5491 u56 56) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2443,Z6885,Z2443,Z2443⟩,⟨Z3519,(R (R Z7749 u28 28) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4876 u76 76),Z915,Z915⟩,⟨Z1768,(R (R Z5786 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7075 u80 80) u99 99),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1119,(R (R Z5026 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2035,(R (R Z6310 u28 28) u80 80),Z2035,Z2035⟩,⟨Z3069,(R Z7254 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z517,Z4467,Z517,Z517⟩,⟨Z1337,(R (R (R Z5360 u56 56) u100 100) u120 120),Z1337,Z1337⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6764 u80 80),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3378,(R Z7480 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R Z4734 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1560,(R (R Z5629 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2482,Z6906,Z2482,Z2482⟩,⟨Z3575,(R Z7826 u99 99),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z778,(R Z4784 u76 76),Z778,Z778⟩,⟨Z1598,(R Z5673 u100 100),Z1598,Z1598⟩,⟨(R u98 Z2596 98),(R Z6952 u99 99),(R u98 Z2596 98),(R u98 Z2596 98)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u84 Z999 84),Z4921,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1883,(R (R Z5844 u56 56) u120 120),Z1883,Z1883⟩,⟨(R Z2876 u120 120),(R (R Z7130 u28 28) u99 99),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4226,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1165 71),Z5202,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z6630 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3211,(R Z7305 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z625 u29 29),Z4586,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1388,Z5402,Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z6809,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7578 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4829 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1655 u80 80),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2643,(R Z7002 u99 99),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z305 7),(R Z3982 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1015 84),Z4951,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1946 u34 34) u46 46),(R (R Z5872 u56 56) u120 120),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u121 Z2962 121),Z7170,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,(R (R Z4303 u56 56) u120 120),Z453,Z453⟩,⟨(R u84 Z1219 84),Z5262,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z6721 u28 28),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z7409 u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4640 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1443 u76 76),(R Z5460 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2427,(R Z6846 u28 28),Z2427,Z2427⟩,⟨Z3488,Z7641,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z4859 u76 76),Z897,Z897⟩,⟨(R u98 Z1746 98),(R (R Z5758 u56 56) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2689 u20 20) u56 56),Z7050,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4028 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5006,Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6082,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7201 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4360 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2219 108),(R Z6749 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3339,(R (R Z7450 u28 28) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4697 u56 56) u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5500 u56 56) u120 120),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2449,Z6889,Z2449,Z2449⟩,⟨Z3546,(R Z7754 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,⟨Z935,(R Z4882 u76 76),Z935,Z935⟩,⟨Z1779,(R Z5803 u117 117),Z1779,Z1779⟩,⟨Z2825,(R Z7080 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),Z4082,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u118 118),(R (R Z5033 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2052,Z6382,Z2052,Z2052⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7260,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z538,(R Z4483 u100 100),Z538,Z538⟩,⟨Z1355,(R (R Z5370 u56 56) u120 120),Z1355,Z1355⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6780 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R Z4742 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1577 u29 29),(R (R Z5635 u56 56) u120 120),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u108 Z2491 108),Z6912,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3609,Z7846,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z783,(R Z4794 u76 76),Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5680 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z6972 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z287,Z3882,Z287,Z287⟩,⟨(R u84 Z1003 84),Z4931,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1898,(R (R Z5854 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R Z7135 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4243 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5214,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6650 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7336 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4594,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1392,(R (R Z5409 u56 56) u120 120),Z1392,Z1392⟩,⟨(R u126 Z2391 126),Z6818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,(R Z7591 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,(R (R (R Z4835 u56 56) u76 76) u120 120),Z859,Z859⟩,⟨Z1659,(R (R Z5714 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2657,(R Z7021 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),(R Z3998 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1019 84),(R Z4962 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u98 Z1957 98),Z5974,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7181 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z462,Z4318,Z462,Z462⟩,⟨(R Z1232 u120 120),Z5271,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2189,Z6734,Z2189,Z2189⟩,⟨(R Z3315 u120 120),(R Z7418 u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4663 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1479 93),Z5472,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2432,(R Z6864 u99 99),Z2432,Z2432⟩,⟨Z3495,(R Z7692 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3763,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z903 84),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u98 Z1758 98),Z5774,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u84 Z2707 84),(R Z7061 u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1092 54),Z5015,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2007 71),Z6126,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3047 121),(R Z7220 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z496,Z4434,Z496,Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5317,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2228,Z6753,Z2228,Z2228⟩,⟨Z3353,(R Z7459 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),Z4706,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),(R (R Z5507 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2453,(R Z6894 u99 99),Z2453,Z2453⟩,⟨Z3563,(R Z7768 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3839,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1790,Z1790⟩,⟨Z2839,(R Z7085 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z364 71),Z4094,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z6430,Z2058,Z2058⟩,⟨(R u108 Z3114 108),(R Z7275 u99 99),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1364 u28 28),(R (R Z5379 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2321 u61 61),(R (R Z6786 u80 80) u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,Z7510,Z3415,Z3415⟩⟩,⟨⟨Z759,(R Z4746 u76 76),Z759,Z759⟩,⟨(R u93 Z1581 93),(R Z5643 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2518 57),(R Z6925 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z769,(R Z4768 u76 76),Z769,Z769⟩,⟨Z1589,(R (R Z5650 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u121 Z2547 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z4894 u76 76) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1837,(R (R Z5825 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2850 u56 56),Z7102,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z387,(R (R Z4111 u56 56) u120 120),Z387,Z387⟩,⟨(R u7 Z1145 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6506 u99 99),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3200 126),Z7285,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,Z4555,Z557,Z557⟩,⟨Z1375,(R (R Z5387 u56 56) u120 120),Z1375,Z1375⟩,⟨(R Z2344 u125 125),(R Z6792 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,(R Z7526 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z4803 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1637,(R Z5693 u100 100),Z1637,Z1637⟩,⟨Z2629,(R Z6985 u99 99),Z2629,Z2629⟩⟩,⟨⟨Z293,Z3923,Z293,Z293⟩,⟨(R u84 Z1008 84),(R Z4940 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1921 u117 117),(R (R Z5861 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2951 121),(R Z7156 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4274,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,Z5241,Z1196,Z1196⟩,⟨(R u121 Z2126 121),Z6713,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3258 u125 125),(R Z7378 u99 99),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4611 u56 56) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1425 84),Z5435,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2404,Z6837,Z2404,Z2404⟩,⟨Z3455,(R Z7598 u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z884,Z884⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5740 u56 56) u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2664 u99 99),(R Z7038 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4014 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,Z4986,Z1046,Z1046⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7191 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,Z4335,Z483,Z483⟩,⟨(R u57 Z1250 57),Z5292,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z6741 u99 99),Z2207,Z2207⟩,⟨Z3322,(R (R Z7434 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z686,Z4676,Z686,Z686⟩,⟨(R u93 Z1490 93),Z5482,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2439,Z6877,Z2439,Z2439⟩,⟨Z3505,(R Z7739 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R (R Z4872 u76 76) u117 117),Z908,Z908⟩,⟨(R u98 Z1763 98),Z5782,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2745 u61 61),(R Z7069 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4058,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1110,Z5020,Z1110,Z1110⟩,⟨(R u71 Z2023 71),(R Z6206 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),(R Z7248 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z509,Z4450,Z509,Z509⟩,⟨Z1326,(R (R Z5349 u56 56) u120 120),Z1326,Z1326⟩,⟨(R u108 Z2280 108),Z6761,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3373,(R (R Z7473 u80 80) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4723 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨(R (R Z2479 u44 44) u64 64),Z6900,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3570,(R Z7821 u99 99),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z774,(R Z4777 u76 76),Z774,Z774⟩,⟨(R u93 Z1594 93),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u54 Z2573 54),(R Z6943 u80 80),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R (R Z4900 u76 76) u117 117),Z969,Z969⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z5836 u56 56) u120 120),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R (R Z2873 u117 117) u120 120),Z7122,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4215,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R (R Z5055 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z6550 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R (R Z7297 u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,(R (R Z4577 u56 56) u120 120),Z599,Z599⟩,⟨Z1384,Z5396,Z1384,Z1384⟩,⟨(R u126 Z2377 126),Z6803,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z7558,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z4809 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1650,(R (R Z5698 u100 100) u117 117),Z1650,Z1650⟩,⟨Z2635,(R Z6996 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z298,(R (R Z3963 u56 56) u120 120),Z298,Z298⟩,⟨(R u84 Z1012 84),(R Z4948 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1928,Z5868,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z7164,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,Z4286,Z446,Z446⟩,⟨(R u84 Z1209 84),(R (R Z5254 u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z6717,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,⟨(R Z3263 u125 125),(R Z7402 u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z654,Z4623,Z654,Z654⟩,⟨Z1433,(R Z5453 u100 100),Z1433,Z1433⟩,⟨Z2418,(R Z6842 u28 28),Z2418,Z2418⟩,⟨Z3470,Z7625,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z4853 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),(R (R Z5750 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R Z7043 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z324 71),(R Z4022 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1072 u117 117),(R Z4992 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z6030,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R Z7197 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4350,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5300 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2213 u44 44),Z6746,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3328,(R Z7442 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4684 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5495 u117 117),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2444,(R Z6886 u80 80),Z2444,Z2444⟩,⟨Z3521,(R (R Z7751 u28 28) u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4877 u76 76),Z917,Z917⟩,⟨Z1770,(R (R Z5787 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7076 u80 80),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4074 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u118 118),Z5029,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2041,(R (R Z6322 u80 80) u99 99),Z2041,Z2041⟩,⟨Z3071,(R Z7255 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z518,(R Z4474 u100 100),Z518,Z518⟩,⟨Z1339,(R Z5362 u100 100),Z1339,Z1339⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6769 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3382,(R Z7481 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4736 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1562,Z5632,Z1562,Z1562⟩,⟨(R u108 Z2485 108),(R Z6907 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3577,(R Z7830 u99 99),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z779,(R (R Z4787 u76 76) u100 100),Z779,Z779⟩,⟨Z1604,(R Z5675 u100 100),Z1604,Z1604⟩,⟨(R u98 Z2602 98),Z6957,(R u98 Z2602 98),(R u98 Z2602 98)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R u84 Z1000 84),Z4924,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1893,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1893,Z1893⟩,⟨(R Z2877 u117 117),(R Z7131 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4227,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5204 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),(R Z6634 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3231,(R Z7313 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z626,Z4587,Z626,Z626⟩,⟨Z1389,(R Z5404 u117 117),Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6813,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7581 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z4832 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1656 u80 80),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2644,Z7003,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z306 7),(R Z3983 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1016 84),Z4956,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u98 Z1951 98),Z5954,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2963 121),Z7172,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z455,(R (R Z4304 u56 56) u120 120),Z455,Z455⟩,⟨(R u84 Z1220 84),(R Z5264 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6731,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u126 Z3302 126),(R (R Z7413 u28 28) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4647,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1475 93),(R (R Z5461 u56 56) u120 120),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2428,(R Z6847 u28 28),Z2428,Z2428⟩,⟨Z3489,(R Z7667 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R Z4862 u76 76),Z899,Z899⟩,⟨(R u98 Z1755 98),(R (R Z5765 u56 56) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2694,Z7051,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),(R Z4030 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R Z5008 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6094,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z7205 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z491,(R Z4422 u100 100),Z491,Z491⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5308 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2221 108),Z6750,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3341,(R (R Z7451 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z703,(R (R Z4698 u56 56) u120 120),Z703,Z703⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5502,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2450,Z6890,Z2450,Z2450⟩,⟨Z3547,(R Z7760 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z4883 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,(R (R Z5804 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2836,(R Z7081 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u118 118),Z5036,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2053 u56 56),Z6394,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7262,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4486 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6782 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,(R Z7494 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R Z4743 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1578,Z5637,Z1578,Z1578⟩,⟨(R u108 Z2497 108),Z6914,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4795 u76 76) u117 117),Z811,Z811⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5684 u56 56) u100 100) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z6975 u99 99),Z2620,Z2620⟩⟩,⟨⟨Z288,Z3883,Z288,Z288⟩,⟨(R u84 Z1004 84),(R Z4933 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,Z5856,Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7136 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4244 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5218 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z6654,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3247,(R Z7346 u99 99),Z3247,Z3247⟩⟩,⟨⟨Z632,Z4595,Z632,Z632⟩,⟨Z1393,Z5411,Z1393,Z1393⟩,⟨(R u126 Z2393 126),(R Z6819 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,(R Z7592 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨Z864,(R Z4837 u76 76),Z864,Z864⟩,⟨(R u1 Z1672 1),(R (R Z5722 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u99 99),Z7022,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3999 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1020 84),(R (R Z4963 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u98 Z1961 98),Z5978,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7183,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z465,(R Z4322 u100 100),Z465,Z465⟩,⟨Z1235,(R Z5273 u117 117),Z1235,Z1235⟩,⟨Z2200,Z6735,Z2200,Z2200⟩,⟨Z3317,(R Z7420 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4666,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),Z5473,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2433,(R Z6866 u99 99),Z2433,Z2433⟩,⟨Z3498,(R Z7698 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3764,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z904 84),(R Z4866 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z5775 u117 117),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7063,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4042 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),Z5016,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2012 71),(R Z6130 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z7222,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z497,Z4435,Z497,Z497⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5319,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u99 99),(R Z6754 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3355,(R (R Z7468 u80 80) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,Z6895,Z2454,Z2454⟩,⟨Z3564,(R Z7776 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3840,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,(R Z4888 u76 76),Z943,Z943⟩,⟨Z1791,(R (R Z5814 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2840,Z7090,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z366 71),Z4095,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5041,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6442,Z2071,Z2071⟩,⟨Z3115,(R Z7276 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z545,(R Z4510 u100 100),Z545,Z545⟩,⟨(R Z1365 u28 28),Z5380,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2325,(R Z6787 u80 80),Z2325,Z2325⟩,⟨Z3417,(R Z7512 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z761,(R (R Z4747 u76 76) u117 117),Z761,Z761⟩,⟨(R u93 Z1582 93),(R (R Z5644 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2524 57),Z6926,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3621,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R Z4771 u76 76),Z770,Z770⟩,⟨(R u93 Z1590 93),(R (R Z5651 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2548 121),(R (R Z6939 u80 80) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R Z5829 u56 56) u120 120),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2868,Z7104,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),Z4119,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6514,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3202 126),Z7290,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4559,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1377,Z5389,Z1377,Z1377⟩,⟨(R Z2345 u125 125),Z6794,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,(R Z7547 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z827 1),(R Z4804 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1639,(R (R Z5694 u100 100) u117 117),Z1639,Z1639⟩,⟨Z2632,Z6990,Z2632,Z2632⟩⟩,⟨⟨Z294,Z3939,Z294,Z294⟩,⟨(R u84 Z1009 84),Z4942,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2952 121),Z7158,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,Z4275,Z436,Z436⟩,⟨(R Z1203 u20 20),(R Z5243 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z6714,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3259 u125 125),(R Z7381 u99 99),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z647,Z4614,Z647,Z647⟩,⟨Z1427,(R Z5439 u117 117),Z1427,Z1427⟩,⟨Z2405,Z6838,Z2405,Z2405⟩,⟨Z3456,(R Z7612 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R (R Z4848 u76 76) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5744 u56 56) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2665 u99 99),Z7039,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4015 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1049 u29 29),(R Z4987 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1981 7),Z6010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4339,Z484,Z484⟩,⟨(R u121 Z1265 121),(R (R Z5295 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2209,Z6742,Z2209,Z2209⟩,⟨Z3325,(R (R Z7437 u80 80) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z687,(R (R Z4681 u56 56) u120 120),Z687,Z687⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5485 u56 56) u120 120),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2440,Z6881,Z2440,Z2440⟩,⟨Z3506,(R Z7740 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R (R (R Z4873 u56 56) u76 76) u120 120),Z909,Z909⟩,⟨(R (R u98 Z1764 98) u100 100),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7071 u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4059,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5022,Z1114,Z1114⟩,⟨(R Z2024 u99 99),(R Z6254 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3059 121),(R (R Z7250 u28 28) u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z514,(R (R Z4458 u56 56) u120 120),Z514,Z514⟩,⟨Z1328,(R Z5353 u100 100),Z1328,Z1328⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6762,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3375,(R Z7474 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4727 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1558,(R Z5621 u117 117),Z1558,Z1558⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6902 u80 80),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3572,(R Z7824 u99 99),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z775,(R (R Z4780 u76 76) u117 117),Z775,Z775⟩,⟨(R u93 Z1595 93),(R Z5671 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6944 u80 80),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R (R Z2874 u117 117) u120 120),Z7123,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4218,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5197,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z6562 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3209 126),(R (R Z7300 u80 80) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4578 u56 56) u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1386,(R Z5399 u117 117),Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z6805,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,Z7559,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1653 u80 80),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2637,(R Z6998 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z303 7),(R Z3974 u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1013 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u54 Z1934 54),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2957 121),Z7165,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z450,Z4294,Z450,Z450⟩,⟨Z1210,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1210,Z1210⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6719,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3291 126),(R (R Z7404 u80 80) u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z657,(R (R Z4638 u56 56) u120 120),Z657,Z657⟩,⟨(R u84 Z1435 84),Z5458,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2425,(R Z6843 u28 28),Z2425,Z2425⟩,⟨Z3471,(R Z7633 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R (R Z4855 u76 76) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u98 Z1743 98),(R (R Z5751 u56 56) u120 120),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2674,(R Z7046 u99 99),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),(R Z4023 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R (R Z4998 u100 100) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6062 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z7199 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4358 u56 56) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5301,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2214 u44 44),Z6747,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3333,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z700 u80 80),Z4686,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5496 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2446,Z6887,Z2446,Z2446⟩,⟨Z3524,(R (R Z7752 u28 28) u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z928,(R Z4878 u76 76),Z928,Z928⟩,⟨Z1771,(R (R Z5793 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7077 u80 80),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4075 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1125 u118 118),Z5031,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2043,(R Z6362 u28 28),Z2043,Z2043⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7256 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4478 u100 100),Z519,Z519⟩,⟨Z1340,Z5367,Z1340,Z1340⟩,⟨Z2295,Z6773,Z2295,Z2295⟩,⟨Z3384,(R Z7486 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R Z4738 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1563,Z5633,Z1563,Z1563⟩,⟨(R u108 Z2486 108),(R Z6910 u99 99),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3579,(R Z7832 u99 99),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z780,(R Z4790 u76 76),Z780,Z780⟩,⟨Z1606,(R (R (R Z5677 u56 56) u100 100) u120 120),Z1606,Z1606⟩,⟨(R Z2608 u118 118),(R Z6961 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨(R u84 Z1001 84),Z4927,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1894,(R (R Z5850 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u57 Z2940 57),(R Z7132 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4231,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R (R Z5205 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z6642 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4590,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1390,(R (R Z5405 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u126 Z2388 126),Z6815,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7588 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4833 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1657 u80 80),Z5711,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2646,(R Z7017 u99 99),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z309 7),(R Z3986 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z4958,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7173 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z456,Z4306,Z456,Z456⟩,⟨Z1222,(R (R Z5265 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6732,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R u126 Z3303 126),(R (R Z7416 u80 80) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4654,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1476 93),Z5465,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2429,Z6853,Z2429,Z2429⟩,⟨Z3491,(R Z7668 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3760,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z901 84),(R Z4863 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u98 Z1756 98),Z5768,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u84 Z2696 84),(R Z7053 u80 80),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4037 u56 56) u76 76) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R (R Z5009 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6114,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z7210,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4430,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5310 u56 56) u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2222 108),Z6751,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3351,(R (R Z7452 u28 28) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4699 u56 56) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2451,(R Z6891 u28 28),Z2451,Z2451⟩,⟨Z3550,(R Z7761 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3833,Z163,Z163⟩,⟨(R Z940 u20 20),(R Z4884 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R (R Z5808 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2837,Z7082,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),Z4087,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z5037,Z1129,Z1129⟩,⟨(R Z2054 u56 56),(R Z6410 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u108 Z3105 108),(R Z7272 u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4494 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1361,Z5377,Z1361,Z1361⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6783 u28 28) u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,(R Z7502 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),(R Z4744 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1579 u29 29),(R Z5639 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2504 u80 80),Z6915,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5686 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6976,Z2623,Z2623⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨(R u84 Z1005 84),(R (R Z4934 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1902,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1902,Z1902⟩,⟨(R u57 Z2947 57),Z7140,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R (R Z5219 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3255,(R (R Z7355 u28 28) u99 99),Z3255,Z3255⟩⟩,⟨⟨(R u93 Z635 93),Z4600,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1421,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1421,Z1421⟩,⟨(R u126 Z2394 126),(R Z6829 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,(R Z7594 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z869,(R (R Z4839 u76 76) u100 100),Z869,Z869⟩,⟨(R u1 Z1674 1),(R (R Z5729 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2661,Z7024,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4002 u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1021 84),Z4981,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u98 Z1963 98),Z5986,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7185,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z472,(R Z4323 u100 100),Z472,Z472⟩,⟨(R u57 Z1239 57),(R (R Z5274 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z6737,Z2202,Z2202⟩,⟨Z3318,(R Z7421 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z683,Z4667,Z683,Z683⟩,⟨(R u93 Z1484 93),Z5476,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6868 u99 99),Z2435,Z2435⟩,⟨Z3500,(R Z7713 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨(R u84 Z905 84),(R Z4867 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R Z5776 u56 56) u120 120),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R u54 Z2722 54),Z7065,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4046 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R Z5017 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R Z6142 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3055 121),(R Z7238 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z499,Z4439,Z499,Z499⟩,⟨(R (R Z1312 u28 28) u58 58),Z5321,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2269 108),(R Z6757 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3357,(R (R Z7469 u80 80) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),(R (R Z5605 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,Z6896,Z2463,Z2463⟩,⟨Z3566,(R Z7777 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3841,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z944 84),(R (R Z4890 u76 76) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1824,(R (R Z5815 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2842,Z7092,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z367 71),Z4102,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5043 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6446,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u108 Z3116 108),(R Z7277 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z547,Z4523,Z547,Z547⟩,⟨Z1370,Z5381,Z1370,Z1370⟩,⟨Z2334,(R Z6788 u80 80),Z2334,Z2334⟩,⟨Z3418,(R Z7515 u99 99),Z3418,Z3418⟩⟩,⟨⟨Z764,(R (R (R Z4748 u56 56) u76 76) u120 120),Z764,Z764⟩,⟨(R u93 Z1583 93),Z5646,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2535 121),Z6927,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3627,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R Z4773 u76 76),Z771,Z771⟩,⟨(R u93 Z1591 93),(R (R Z5659 u100 100) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2556 u117 117),(R Z6940 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),(R Z4897 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1842 u34 34) u44 44),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨Z2869,Z7105,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),Z4191,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5053 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R (R Z6542 u28 28) u99 99),Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7292,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4562,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1378,Z5390,Z1378,Z1378⟩,⟨(R Z2346 u125 125),Z6795,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,(R Z7549 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z4805 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1641,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1641,Z1641⟩,⟨Z2633,(R (R Z6994 u28 28) u99 99),Z2633,Z2633⟩⟩,⟨⟨Z295,Z3947,Z295,Z295⟩,⟨(R u84 Z1010 84),Z4946,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1923 u117 117),(R (R Z5866 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),Z7160,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,Z4279,Z440,Z440⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5244 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2131,Z6715,Z2131,Z2131⟩,⟨(R Z3260 u125 125),(R Z7399 u80 80),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z652,Z4618,Z652,Z652⟩,⟨(R u84 Z1429 84),(R (R Z5440 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2407,(R Z6839 u28 28),Z2407,Z2407⟩,⟨Z3458,(R Z7613 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),(R Z4851 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2666,Z7040,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),(R Z4018 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1051 93),(R (R Z4988 u56 56) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1984 7),Z6018,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7193 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,Z4342,Z485,Z485⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5298,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2210 u44 44),Z6743,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3326,(R Z7439 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z695,(R (R Z4682 u56 56) u120 120),Z695,Z695⟩,⟨(R (R u93 Z1496 93) u125 125),Z5489,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2441,Z6884,Z2441,Z2441⟩,⟨Z3517,(R (R Z7748 u28 28) u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z4875 u76 76),Z910,Z910⟩,⟨Z1767,(R Z5785 u117 117),Z1767,Z1767⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7072 u28 28) u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4063,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1116,(R Z5025 u117 117),Z1116,Z1116⟩,⟨Z2030,(R Z6266 u99 99),Z2030,Z2030⟩,⟨(R u121 Z3060 121),(R Z7252 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z515,(R (R Z4459 u56 56) u120 120),Z515,Z515⟩,⟨Z1336,(R Z5358 u100 100),Z1336,Z1336⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6763,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3376,(R Z7477 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z722 7),Z4730,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,(R (R Z5622 u56 56) u120 120),Z1559,Z1559⟩,⟨(R u108 Z2481 108),Z6904,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3574,(R Z7825 u99 99),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,(R (R (R Z4781 u56 56) u76 76) u120 120),Z777,Z777⟩,⟨Z1597,(R Z5672 u100 100),Z1597,Z1597⟩,⟨(R u98 Z2589 98),(R Z6949 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R (R Z5840 u56 56) u120 120),Z1879,Z1879⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7128 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4219,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z6574 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7302 u80 80),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z621,(R (R Z4579 u56 56) u120 120),Z621,Z621⟩,⟨Z1387,(R (R Z5400 u56 56) u120 120),Z1387,Z1387⟩,⟨(R u126 Z2382 126),(R Z6808 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3439,(R Z7568 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4828 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1654,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z1654,Z1654⟩,⟨Z2640,(R Z7000 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z304 7),(R Z3975 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1014 84),Z4950,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u54 Z1940 54),(R (R (R Z5870 u56 56) u117 117) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2961 121),Z7166,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z452,(R (R Z4301 u56 56) u120 120),Z452,Z452⟩,⟨(R u84 Z1213 84),Z5258,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6720,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨(R u126 Z3293 126),(R Z7406 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z663,(R (R Z4639 u56 56) u120 120),Z663,Z663⟩,⟨(R u84 Z1438 84),Z5459,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2426,(R Z6845 u28 28),Z2426,Z2426⟩,⟨Z3472,(R Z7636 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3757,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z894 84),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u98 Z1744 98),Z5753,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2680,Z7048,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z326 71),(R Z4026 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z6074 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z7200 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4359 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1276 121),(R (R Z5304 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2216 108),Z6748,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3337,(R (R Z7448 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z701 u80 80),Z4692,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5498,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2448,Z6888,Z2448,Z2448⟩,⟨Z3545,(R (R Z7753 u28 28) u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z156,Z3821,Z156,Z156⟩,⟨Z932,(R (R (R Z4880 u56 56) u76 76) u120 120),Z932,Z932⟩,⟨Z1773,(R (R Z5799 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7079 u80 80),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4079,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u118 118),(R Z5032 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2048,(R Z6374 u99 99),Z2048,Z2048⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7258 u99 99),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z535,(R Z4482 u100 100),Z535,Z535⟩,⟨Z1341,(R Z5369 u117 117),Z1341,Z1341⟩,⟨Z2310,(R Z6779 u80 80),Z2310,Z2310⟩,⟨Z3385,(R Z7488 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4739 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u29 29),(R Z5634 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2488,Z6911,Z2488,Z2488⟩,⟨Z3606,Z7835,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z782,(R Z4793 u76 76),Z782,Z782⟩,⟨Z1614,(R Z5679 u100 100),Z1614,Z1614⟩,⟨Z2613,(R Z6964 u99 99),Z2613,Z2613⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u84 Z1002 84),Z4930,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,(R (R Z5851 u56 56) u120 120),Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z7134 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4242 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5211,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z6646 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7325 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z629,Z4591,Z629,Z629⟩,⟨Z1391,Z5407,Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6817,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R (R Z7590 u28 28) u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R (R Z4834 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1658 u80 80),(R Z5713 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2652,(R Z7020 u99 99),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z312 7),(R Z3990 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1018 84),Z4960,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u98 Z1955 98),Z5962,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,Z4311,Z459,Z459⟩,⟨(R u84 Z1225 84),Z5266,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z6733 u80 80),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R u126 Z3306 126),(R Z7417 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4662 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1478 93),(R (R Z5470 u56 56) u120 120),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2430,Z6855,Z2430,Z2430⟩,⟨Z3493,(R Z7671 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R (R Z4864 u76 76) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u98 Z1757 98),(R (R Z5771 u56 56) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u84 Z2701 84),(R Z7058 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u54 Z1089 54),Z5013,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1997 7),Z6118,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z7217 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4431,Z493,Z493⟩,⟨Z1288,(R (R Z5311 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u108 Z2225 108),Z6752,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3352,(R (R Z7454 u80 80) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4702,Z705,Z705⟩,⟨(R u126 Z1539 126),(R (R Z5506 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2452,Z6892,Z2452,Z2452⟩,⟨Z3551,(R Z7762 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3835,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z941 u20 20),(R (R Z4885 u76 76) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1789,Z5810,Z1789,Z1789⟩,⟨Z2838,Z7084,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z363 71),Z4091,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5038 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),(R Z6422 u99 99),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u108 Z3107 108),(R Z7273 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5378 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6784 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R Z7505 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z751 71),(R Z4745 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1580 93),(R (R Z5640 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2509 57),(R Z6922 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4797 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1633,Z1633⟩,⟨Z2625,Z6980,Z2625,Z2625⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R u84 Z1006 84),Z4937,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1919,(R Z5858 u117 117),Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7143,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4263,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5238,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6682,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3256,(R Z7357 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u93 Z637 93),Z4602,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1422 84),(R (R Z5415 u56 56) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,Z6830,Z2401,Z2401⟩,⟨Z3452,(R Z7595 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z881,(R (R Z4842 u76 76) u100 100),Z881,Z881⟩,⟨(R u1 Z1675 1),(R (R Z5735 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2662 u99 99),Z7026,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4010 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1022 84),Z4982,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u98 Z1968 98),(R Z5990 u28 28),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3018,(R Z7188 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z473,Z4330,Z473,Z473⟩,⟨(R u57 Z1244 57),(R (R Z5282 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R Z6738 u28 28),Z2204,Z2204⟩,⟨Z3319,(R (R Z7427 u80 80) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z684,Z4671,Z684,Z684⟩,⟨(R u93 Z1485 93),(R (R Z5478 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2437,Z6875,Z2437,Z2437⟩,⟨Z3501,Z7725,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R Z4868 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u98 Z1761 98) u100 100),Z5778,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨(R u54 Z2723 54),Z7066,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z334,(R Z4047 u76 76),Z334,Z334⟩,⟨Z1105,(R (R Z5018 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6162,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3056 121),(R Z7241 u99 99),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z500,Z4442,Z500,Z500⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5324 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2271 108),Z6758,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3359,(R (R Z7471 u80 80) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),Z5611,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6898,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3568,Z7789,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z194,Z194⟩,⟨(R u84 Z945 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1825,(R (R Z5820 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2843,Z7096,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4109 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),Z6486,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u108 Z3117 108),Z7278,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z548,(R (R Z4542 u56 56) u120 120),Z548,Z548⟩,⟨Z1372,Z5382,Z1372,Z1372⟩,⟨Z2336,(R Z6790 u80 80),Z2336,Z2336⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩,⟨⟨Z765,(R Z4749 u76 76),Z765,Z765⟩,⟨Z1586,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1586,Z1586⟩,⟨(R u121 Z2541 121),Z6930,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33659 ok33659)
