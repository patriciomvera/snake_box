import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s27711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837768496066019380) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 1026926274868150326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15637995657) (lf 7674566185375712411656) (lf 15637995657) (lf 15637995657)) (lf 1108019663920054450)) (node (node (lf 1138699) (lf 981890280943468608) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1035933474928508992) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 828744804740546580) (lf 16040714439) (lf 16040714439)) (lf 3195149)) (node (node (lf 1812111379) (lf 126451891093515) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1103472077786349576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070927) (lf 6125057710773940551712) (lf 14967070927) (lf 14967070927)) (lf 3375425)) (node (node (lf 990895282853200012) (lf 8043699245025388494892) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 141300197744801) (lf 134702523777060) (lf 141300197744801) (lf 141300197744801)) (node (lf 66528037642341) (lf 7453376411968333201450) (lf 66528037642341) (lf 66528037642341)) (lf 3424633))) (node (node (node (lf 1335429) (lf 98965107114036) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 125352379449398) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500821782538) (lf 5903624713299868942348) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 25233924200)) (node (node (lf 11610988677) (lf 1026932874555457612) (lf 11610988677) (lf 11610988677)) (node (lf 16040452267) (lf 112158239883340) (lf 16040452267) (lf 16040452267)) (node (lf 1794259) (lf 8781541973183208931348) (lf 1794259) (lf 1794259)) (lf 3293463)) (node (node (lf 46732801122323) (lf 98963563118616) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844221098) (lf 1103473177566429196) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1892579) (lf 891813892027105312) (lf 1892579) (lf 1892579)) (lf 3162443)) (node (node (lf 53330676293663) (lf 9371927868729675431980) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 134702523826218) (lf 5033730115) (lf 5033730115)) (node (lf 925797) (lf 1044949475108126800) (lf 925797) (lf 925797)) (lf 126452897726475))) (node (node (node (lf 1409392645) (lf 9060483126) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8412634134196832010298) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 7305586270103599759372) (lf 5436448837) (lf 5436448837)) (lf 141304358756543)) (node (node (lf 1433745) (lf 9329115220) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 126451891093588) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 828753600967917590) (lf 14967005383) (lf 14967005383)) (lf 3227941)) (node (node (lf 13745439023113) (lf 139646433361944) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244535) (lf 1103490770289606676) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099005867797004484) (lf 7453250307880231714852) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359067)) (node (node (lf 12013838499) (lf 8412553066105004310580) (lf 12013838499) (lf 12013838499)) (node (lf 11953868503918561476612) (lf 134704134553680) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 17114718439) (lf 9060679704))) (node (node (node (lf 73735) (lf 102263641767994) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 1144016568390189114) (lf 3020251173) (lf 3020251173)) (node (lf 6376005711) (lf 7305676342096147333132) (lf 6376005711) (lf 6376005711)) (lf 3252619)) (node (node (lf 3288604689) (lf 139647037456480) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 8053981280) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 8191246163922941165590) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326257)) (node (node (lf 981886983751221386) (lf 94566053494828) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650863194286) (lf 1103478676064174106) (lf 139650863194286) (lf 139650863194286)) (node (lf 131407143526567) (lf 891813892429758502) (lf 131407143526567) (lf 131407143526567)) (lf 3228009)) (node (node (lf 125906229436579) (lf 1026919678603984948) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 1103509466953613406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129454063665) (lf 981879285827190828)))) (node (node (node (node (lf 548869) (lf 918833289358835764) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 112155823800374) (lf 15503581351) (lf 15503581351)) (node (lf 1908933) (lf 828753600028393480) (lf 1908933) (lf 1908933)) (lf 8523817079)) (node (node (lf 614411) (lf 1026926274868150283) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1144019866925006912) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 828750302298767380) (lf 62128917192721) (lf 62128917192721)) (lf 3326221)) (node (node (lf 10134659219) (lf 9060679792) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 134702523547656) (lf 1531963) (lf 1531963)) (node (lf 139652943790286) (lf 7674584212968361459744) (lf 139652943790286) (lf 139652943790286)) (lf 3522881)) (node (node (lf 2214846487) (lf 918828890037256236) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1103509463061299236) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257893) (lf 7453376415266868084784) (lf 15638257893) (lf 15638257893)) (lf 3187075))) (node (node (node (lf 1597575) (lf 1144013270459334708) (lf 1597575) (lf 1597575)) (node (lf 15637880997) (lf 1144040757645852726) (lf 15637880997) (lf 15637880997)) (node (lf 13758980291) (lf 6493920523659648335884) (lf 13758980291) (lf 13758980291)) (lf 2007261)) (node (node (lf 7527046280383705464964) (lf 112159246712908) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9371972922318135263308) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 6493974572352735019030) (lf 14698569875) (lf 14698569875)) (lf 3522841)) (node (node (lf 10182836929063844724740) (lf 1026926274868150296) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855786745484361882) (lf 1103486371706159116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 1071957877122252832) (lf 1859747) (lf 1859747)) (lf 3342667)) (node (node (lf 10625612834976808763408) (lf 8486529189186280128556) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624713411) (lf 1103486374122078256) (lf 13624713411) (lf 13624713411)) (node (lf 827437) (lf 7453376422963449479230) (lf 827437) (lf 827437)) (lf 98965106622488))) (node (node (node (lf 4630683653) (lf 126452897726518) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 1144016568389894202) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 6493947545257412608012) (lf 121510062301387) (lf 121510062301387)) (lf 1153061708850118878)) (node (node (lf 1433735) (lf 1026940568519524363) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 8486529214475047567450) (lf 3691421747) (lf 3691421747)) (node (lf 16577519767) (lf 7305676347593705472022) (lf 16577519767) (lf 16577519767)) (lf 3260711)) (node (node (lf 1261025489527685128) (lf 810742497369554988) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823350956087) (lf 1103512760522489876) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099005867796758692) (lf 8560081973902582349860) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3162463)) (node (node (lf 12013887651) (lf 864790092018352180) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 1103509464806129726) (lf 15369543875) (lf 15369543875)) (lf 17114718383) (lf 810742500255236140))) (node (node (node (lf 1122439) (lf 1035930177937129530) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 8412634137495366893632) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7010555458514021908492) (lf 7449731147) (lf 7449731147)) (lf 3350935)) (node (node (lf 10805715085) (lf 125353386180708) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 125352379547748) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810651) (lf 8560226081394077073430) (lf 1810651) (lf 1810651)) (lf 3506485)) (node (node (lf 10403094669) (lf 837764094328520748) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028272) (lf 1103473178908606496) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 1044936279760633894) (lf 131407143297191) (lf 131407143297191)) (lf 3244399)) (node (node (lf 12148056197) (lf 1035926878395613236) (lf 12148056197) (lf 12148056197)) (node (lf 1695943) (lf 6493920521460625080328) (lf 1695943) (lf 1695943)) (lf 679987) (lf 1026915279751708683)))) (node (node (node (node (lf 548875) (lf 981883680853491723) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 112157702848566) (lf 11208532105) (lf 11208532105)) (node (lf 1712265) (lf 882806691161735176) (lf 1712265) (lf 1712265)) (lf 8523800631)) (node (node (lf 1663115) (lf 105562176946240) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1035940071327039564) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 8560009907512451268628) (lf 14027448525) (lf 14027448525)) (lf 3260687)) (node (node (lf 10403111059) (lf 139647037456504) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814563866) (lf 1103492968507588616) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556703776) (lf 7231871362397781671968) (lf 193520556703776) (lf 193520556703776)) (lf 3227973)) (node (node (lf 4228112411) (lf 94565516869676) (lf 4228112411) (lf 4228112411)) (node (lf 7121298999747529801888) (lf 1103486373450989606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040878251) (lf 909831590682116158) (lf 16040878251) (lf 16040878251)) (lf 3383707))) (node (node (node (lf 1597587) (lf 105562176487478) (lf 1597587) (lf 1597587)) (node (lf 15637815433) (lf 7527136375461634375738) (lf 15637815433) (lf 15637815433)) (node (lf 14698537163) (lf 7305577262904345001996) (lf 14698537163) (lf 14698537163)) (lf 2089087)) (node (node (lf 385035) (lf 125353386082388) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 1144026463994773580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728711) (lf 7305631311597431685142) (lf 1728711) (lf 1728711)) (lf 3277083)) (node (node (lf 1237015) (lf 1026940568519524376) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 1103464382010146836) (lf 1548475) (lf 1548475)) (node (lf 6778806309) (lf 8781541979780278698016) (lf 6778806309) (lf 6778806309)) (lf 3260753)) (node (node (lf 12886220944) (lf 1035922479812231212) (lf 12886220944) (lf 12886220944)) (node (lf 15235342531) (lf 1103496269726875696) (lf 15235342531) (lf 15235342531)) (node (lf 62129856897071) (lf 8781587032269226901566) (lf 62129856897071) (lf 62129856897071)) (lf 105562176487448))) (node (node (node (lf 10000375941) (lf 7516635147) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 1026922977138868282) (lf 12550791339) (lf 12550791339)) (node (lf 990906280989769924) (lf 7674566187574735667212) (lf 990906280989769924) (lf 990906280989769924)) (lf 1148553160883421374)) (node (node (lf 1187857) (lf 119854284357643) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 1035947768579670106) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 882806692101259286) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195179)) (node (node (lf 50031738707987) (lf 9371756731943835041836) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 134702523662358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273252903) (lf 7674737337554715590692) (lf 57731273252903) (lf 57731273252903)) (lf 3342687)) (node (node (lf 55528894341157) (lf 918833287546896436) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1103492972668338246) (lf 15369543813) (lf 15369543813)) (lf 7584211049) (lf 837764092583575563))) (node (node (node (lf 1122313) (lf 102262098051083) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 105560633147456) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 936849886958714892) (lf 14027448523) (lf 14027448523)) (lf 3383707)) (node (node (lf 11879456905) (lf 125352379449355) (lf 11879456905) (lf 11879456905)) (node (lf 9002857885867424759956) (lf 1144040757645934694) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701915) (lf 6493992588950267789338) (lf 69825498701915) (lf 69825498701915)) (lf 3424567)) (node (node (lf 10805747853) (lf 837764096207568940) (lf 10805747853) (lf 10805747853)) (node (lf 106115691421881) (lf 1103489671583268896) (lf 106115691421881) (lf 106115691421881)) (node (lf 8781695141208057757862) (lf 7305703380186586021930) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342703)) (node (node (lf 125905692565637) (lf 102260219002934) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027382981) (lf 828744803935240200) (lf 14027382981) (lf 14027382981)) (lf 2007251) (lf 94567060602924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026919680415924276) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 1026940568519524406) (lf 15637815463) (lf 15637815463)) (node (lf 1663051) (lf 1044936277747367944) (lf 1663051) (lf 1663051)) (lf 2023655)) (node (node (lf 9887797121270329483274) (lf 981896874993221643) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819243183) (lf 981896876469731404) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 936849887495585812) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 14161240211) (lf 94566053412888) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276715) (lf 1103512759717183496) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 828755800662294560) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 6375858207) (lf 8412697176895033917484) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933327044768) (lf 1103503965637296166) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15973761194) (lf 909835988728627270) (lf 15973761194) (lf 15973761194)) (lf 9059893259))) (node (node (node (lf 872488965) (lf 112155286749195) (lf 872488965) (lf 872488965)) (node (lf 1044931881714614408) (lf 864793390553235514) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921925) (lf 8559955859918876213260) (lf 44535388921925) (lf 44535388921925)) (lf 1720444884563509310)) (node (node (lf 647215) (lf 126450682986507) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 125351842578516) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826967) (lf 6272631657866327261206) (lf 1826967) (lf 1826967)) (lf 3244321)) (node (node (lf 10256524826167014998022) (lf 1144039658134208536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685058221) (lf 1103478675661520916) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 6494019616045590200356) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 6644080675) (lf 1144008871808794668) (lf 6644080675) (lf 6644080675)) (node (lf 1613893) (lf 134702926594110) (lf 1613893) (lf 1613893)) (node (lf 13503521126143398363182) (lf 8781560015069509140550) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 9060483096))) (node (node (node (lf 13221666949) (lf 139646432886795) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1035930176930496570) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989720716) (lf 6272640659568023879692) (lf 990906280989720716) (lf 990906280989720716)) (lf 3187075)) (node (node (lf 5435957261) (lf 126452897726560) (lf 5435957261) (lf 5435957261)) (node (lf 837768498751226002) (lf 125351842578528) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510733373595) (lf 1044936278686892054) (lf 121510733373595) (lf 121510733373595)) (lf 3178801)) (node (node (lf 12550627475) (lf 94563637575724) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866543) (lf 1103492969447112726) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726957799) (lf 828755801064947750) (lf 135805726957799) (lf 135805726957799)) (lf 3490145)) (node (node (lf 11611185315) (lf 981883682330198068) (lf 11611185315) (lf 11611185315)) (node (lf 1468216364241534982) (lf 1103496271471706186) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 62129856716849) (lf 918828891312324652))) (node (node (node (lf 1188963496369373188) (lf 1144016568389681163) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 846773498580123788) (lf 8486529200181396406336) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 7674737324360576057356) (lf 13893198023) (lf 13893198023)) (lf 3260681)) (node (node (lf 14027202705) (lf 126452897808486) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 1103463281693196296) (lf 30239992635415) (lf 30239992635415)) (node (lf 12913153249393756454942) (lf 6494019610548032061466) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440955)) (node (node (lf 14832279693) (lf 8412580083304722071596) (lf 14832279693) (lf 14832279693)) (node (lf 106115691389089) (lf 1103512761327796256) (lf 106115691389089) (lf 106115691389089)) (node (lf 1908841) (lf 855785095679164458) (lf 1908841) (lf 1908841)) (lf 3506547)) (node (node (lf 56628540137507) (lf 102262098051126) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712327) (lf 828750301493461000) (lf 1712327) (lf 1712327)) (lf 2023603) (lf 98965106638900))))) (node (node (node (node (node (lf 90117) (lf 864790093561856052) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 1035933474257109046) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712325) (lf 8560009900915381501960) (lf 1712325) (lf 1712325)) (lf 2007269)) (node (node (lf 106507) (lf 981890277923356683) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1035933475465379904) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 7674521155976508391444) (lf 16040845519) (lf 16040845519)) (lf 3244301)) (node (node (lf 5570207763) (lf 126453166309478) (lf 5570207763) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 1103473177297993736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 17114587355) (lf 828752502127362080) (lf 17114587355) (lf 17114587355)) (lf 3408193)) (node (node (lf 990895282450497676) (lf 8412634126500250615852) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115557171377) (lf 1103489671851704356) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621357445551800420) (lf 7674737340853250474026) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3449251))) (node (node (node (lf 1597573) (lf 98963563118603) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 1144039658134208566) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 6051198665889813790732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105589)) (node (node (lf 13758472325) (lf 1035940071326973963) (lf 13758472325) (lf 13758472325)) (node (lf 12819226791) (lf 8486529206778466173004) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 6272586621870053474326) (lf 1728707) (lf 1728707)) (lf 3326231)) (node (node (lf 46730922074117) (lf 125351036895256) (lf 46730922074117) (lf 46730922074117)) (node (lf 855787295844221082) (lf 1103475376589717516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007363) (lf 936849888300892192) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 35736342700049) (lf 1026915279752134700) (lf 35736342700049) (lf 35736342700049)) (node (lf 6644342851) (lf 1103490771766001706) (lf 6644342851) (lf 6644342851)) (node (lf 925773) (lf 1044957171689521246) (lf 925773) (lf 925773)) (lf 9060679691))) (node (node (node (lf 2483134469) (lf 125353386082358) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 918836586081779770) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 7674521151578461880332) (lf 44535388872717) (lf 44535388872717)) (lf 140204310388959)) (node (node (lf 1695889) (lf 139647037456468) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 8053981268) (lf 12953460881) (lf 12953460881)) (node (lf 16577716423) (lf 7674593214670058078230) (lf 16577716423) (lf 16577716423)) (lf 3162407)) (node (node (lf 18143619768329) (lf 7527082324569524437036) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 1103496267847827476) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099005867797004452) (lf 8560054952304818077732) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391835)) (node (node (lf 15235063971) (lf 837768494254080052) (lf 15235063971) (lf 15235063971)) (node (lf 11953940561512599404548) (lf 134705745166440) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040911055) (lf 9329115160))) (node (node (node (lf 188423) (lf 102260219002891) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 918839882737614912) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 7453250294686092181516) (lf 7449747535) (lf 7449747535)) (lf 3285391)) (node (node (lf 5436088337) (lf 1035953267681312868) (lf 5436088337) (lf 5436088337)) (node (lf 169328347742228) (lf 1035953266137808996) (lf 169328347742228) (lf 169328347742228)) (node (lf 999920078253801626) (lf 8781541974282720559126) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375413)) (node (node (lf 10805797013) (lf 1144008871808253996) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044462) (lf 1103496268250480666) (lf 139650796044462) (lf 139650796044462)) (node (lf 127008828350631) (lf 909828290939273254) (lf 127008828350631) (lf 127008828350631)) (lf 3309929)) (node (node (lf 12148121765) (lf 1026919679140855860) (lf 12148121765) (lf 12148121765)) (node (lf 13893165251) (lf 1103512766159634536) (lf 13893165251) (lf 13893165251)) (lf 974931) (lf 981879282806915083)))) (node (node (node (node (lf 548871) (lf 98965106884660) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 981896874993221686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613961) (lf 6494019600652427411464) (lf 1613961) (lf 1613961)) (lf 8121147495)) (node (node (lf 1155211) (lf 1035933476472012864) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 1144019866925072448) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 7231844334202947633172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162383)) (node (node (lf 10403094675) (lf 8053981195) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 1103486371437723656) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 8560027928508030550048) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 4228128799) (lf 9371864818334892130348) (lf 4228128799) (lf 4228128799)) (node (lf 141300197695665) (lf 1103512761596231716) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908967) (lf 8781541988576371720240) (lf 1908967) (lf 1908967)) (lf 3219847))) (node (node (node (lf 1204363) (lf 1144013269854748683) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 8053981238) (lf 15637717129) (lf 15637717129)) (node (lf 14698520779) (lf 828743704692031500) (lf 14698520779) (lf 14698520779)) (lf 2007229)) (node (node (lf 253969) (lf 112158239719435) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 1035940071998275660) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681647172) (lf 828750302432985110) (lf 186922681647172) (lf 186922681647172)) (lf 3162395)) (node (node (lf 12147925139) (lf 1026932871938015256) (lf 12147925139) (lf 12147925139)) (node (lf 12953559227) (lf 1103490769752735756) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 8560145022098342395936) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 10625756950164884619280) (lf 1026915280557473836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 1103489672657010736) (lf 14161584323) (lf 14161584323)) (node (lf 630829) (lf 7674737351848366751806) (lf 630829) (lf 630829)) (lf 9060139032))) (node (node (node (lf 4630814725) (lf 126450682740747) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 8412697184591615311930) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 7453178237092054122508) (lf 114912724082829) (lf 114912724082829)) (lf 1153061708850118846)) (node (node (lf 1695879) (lf 1035947770123173978) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1026940569324912730) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568218308758) (lf 7674611229068567592982) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3309863)) (node (node (lf 1261025489527668744) (lf 8412526040109193527340) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 34638576148527) (lf 1103469879702585366) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 855785095276511268) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 15235113123) (lf 8043699249423435006004) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 1103490773510832196) (lf 125907840311491) (lf 125907840311491)) (lf 140203773452495) (lf 94567060127788))) (node (node (node (lf 1237127) (lf 1035930175722176523) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 918839884616663104) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 8560081960708442816524) (lf 6375989319) (lf 6375989319)) (lf 3449251)) (node (node (lf 11879456909) (lf 125351842578443) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 1144039658134306916) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810637) (lf 8781587010278994346006) (lf 1810637) (lf 1810637)) (lf 3522869)) (node (node (lf 14832328853) (lf 8043618180232095678508) (lf 14832328853) (lf 14832328853)) (node (lf 175926223028256) (lf 1103478676466827296) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 1071957877524906022) (lf 135805189808295) (lf 135805189808295)) (lf 3260783)) (node (node (lf 15369412773) (lf 98964100481076) (lf 15369412773) (lf 15369412773)) (node (lf 1892551) (lf 828743704423596040) (lf 1892551) (lf 1892551)) (lf 1666396739890462770) (lf 1026915282369413164)))) (node (node (node (node (lf 286739) (lf 98965106982964) (lf 286739) (lf 286739)) (node (lf 15637733541) (lf 125351037141046) (lf 15637733541) (lf 15637733541)) (node (lf 15638077577) (lf 891813890416492552) (lf 15638077577) (lf 15638077577)) (lf 7986798647)) (node (node (lf 9887652990688889487364) (lf 1144019867529101376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 112157702914124) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 828753600833699860) (lf 14027432081) (lf 14027432081)) (lf 3293455)) (node (node (lf 12013723795) (lf 981879282806915096) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 1103496267042521096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 7305658338692754096160) (lf 1859683) (lf 1859683)) (lf 3342661)) (node (node (lf 6375596059) (lf 94566053740588) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 1103489671985922086) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040681643) (lf 936853188446388286) (lf 16040681643) (lf 16040681643)) (lf 3408255))) (node (node (node (lf 1597603) (lf 105557411676171) (lf 1597603) (lf 1597603)) (node (lf 15637880969) (lf 864793388674187322) (lf 15637880969) (lf 15637880969)) (node (lf 14698504387) (lf 7453151215494289850380) (lf 14698504387) (lf 14698504387)) (lf 69826438225983)) (node (node (lf 647179) (lf 125351037141003) (lf 647179) (lf 647179)) (node (lf 11216124835161333678096) (lf 1144026463994839116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728663) (lf 7674566193072293806102) (lf 1728663) (lf 1728663)) (lf 3293467)) (node (node (lf 30238247673875) (lf 1035953265466703896) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559221) (lf 1103469879568367636) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 7674755349754201849888) (lf 7047258181) (lf 7047258181)) (lf 3293521)) (node (node (lf 1335331) (lf 1035922480349102124) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1103503966308384816) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574767) (lf 7453376426261984362564) (lf 69826572574767) (lf 69826572574767)) (lf 112159246352408))) (node (node (node (lf 11074117765) (lf 9060679734) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 1026922977675739194) (lf 12550758563) (lf 12550758563)) (node (lf 936861435992506508) (lf 6272631652368769122316) (lf 936861435992506508) (lf 936861435992506508)) (lf 17249067201)) (node (node (lf 1140957193) (lf 119855828107354) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 1035947769116541018) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 891813891356016662) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244331)) (node (node (lf 10404224882845061103626) (lf 837764092583657516) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691405487) (lf 1103486372377247766) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808365607) (lf 8560181053094384680996) (lf 61029808365607) (lf 61029808365607)) (lf 3375457)) (node (node (lf 10773132750418740527108) (lf 1026919677798547508) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 1103496271203270726) (lf 125907840311429) (lf 125907840311429)) (lf 7584210993) (lf 837764098019508268))) (node (node (node (lf 9739988966106397196292) (lf 102263910432826) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 1144019866924777536) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 7305766414088694906892) (lf 14027448519) (lf 14027448519)) (lf 3178761)) (node (node (lf 14026940553) (lf 125353654681700) (lf 14026940553) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 1144040757646000230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034719) (lf 828752501724708890) (lf 53332690034719) (lf 53332690034719)) (lf 3522871)) (node (node (lf 14832378005) (lf 837764096744439852) (lf 14832378005) (lf 14832378005)) (node (lf 106115691421873) (lf 1103490771094913056) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076843046387410583718) (lf 7453277332776530870314) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359091)) (node (node (lf 125906229436549) (lf 981886979388424246) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630405) (lf 828747002958528520) (lf 1630405) (lf 1630405)) (lf 2007219) (lf 94567060668460)))) (node (node (node (node (lf 1106053) (lf 1035926879402246196) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 119854284357686) (lf 12416508041) (lf 12416508041)) (node (lf 50033081278531) (lf 1071957875511640072) (lf 50033081278531) (lf 50033081278531)) (lf 206716307161192)) (node (node (lf 11611021453) (lf 112159246516300) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 981896877006602316) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1044936278552674324) (lf 5704933443) (lf 5704933443)) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 1144008871808172056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1103463281961631756) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 7674638256163890004000) (lf 1876195) (lf 1876195)) (lf 3260743)) (node (node (lf 1318945) (lf 8486484153190006341676) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 1103509463195516966) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15973564586) (lf 936857586492899398) (lf 15973564586) (lf 15973564586)) (lf 98965106622475))) (node (node (node (lf 1409359877) (lf 9060384822) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279761125512) (lf 864793391090106426) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436448843) (lf 8781316788803793485836) (lf 5436448843) (lf 5436448843)) (lf 141304358953183)) (node (node (lf 81605370723245044590002182) (lf 9060614228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 125352379449428) (lf 12953460911) (lf 12953460911)) (node (lf 2023623) (lf 828752501456273430) (lf 2023623) (lf 2023623)) (lf 3277089)) (node (node (lf 10256632915856606773254) (lf 126451354222616) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548469) (lf 134702523645972) (lf 1548469) (lf 1548469)) (node (lf 128108474425509) (lf 828755800930730020) (lf 128108474425509) (lf 128108474425509)) (lf 3424597)) (node (node (lf 2886000675) (lf 1026919677798301748) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 134703329247300) (lf 55531042021443) (lf 55531042021443)) (node (lf 13503584177088541343790) (lf 8781587036667273412678) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 125353386082328))) (node (node (node (lf 13221798021) (lf 864793392096739386) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 9371981919621785370682) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 828753600296828940) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 2214731785) (lf 126450683084811) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 125352379449440) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 1071957876451164182) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 14698111123) (lf 981879282806997036) (lf 14698111123) (lf 14698111123)) (node (lf 105565935583406) (lf 1103496267982045206) (lf 105565935583406) (lf 105565935583406)) (node (lf 131407277777095) (lf 828759099599880230) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 12148056227) (lf 1026919677798645812) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 1103509465611436106) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584161873) (lf 94567060373548))) (node (node (node (lf 1188963496839159814) (lf 918839886160166976) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 846771849111306380) (lf 1026926275673751616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 8560181039900245147660) (lf 14966972619) (lf 14966972619)) (lf 3293449)) (node (node (lf 7674638256168252833928) (lf 126451354222603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 1103464381204840456) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424664121374) (lf 7010528444612839030810) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3506491)) (node (node (lf 846764701211852940) (lf 864785693971841068) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 141300197744825) (lf 1103473179177041956) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129454243941) (lf 891813892698193962) (lf 62129454243941) (lf 62129454243941)) (lf 3252619)) (node (node (lf 56628540203047) (lf 102262634922038) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077639) (lf 7010483398720960593928) (lf 15638077639) (lf 15638077639)) (lf 1859795) (lf 98959670804491))))) (node (node (node (node (node (lf 155653) (lf 864790088797028363) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 105560632983606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077637) (lf 6272631650169745866760) (lf 15638077637) (lf 15638077637)) (lf 2007221)) (node (node (lf 221195) (lf 105562176749632) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 9371981922920320254016) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 6125039689778361270292) (lf 1712209) (lf 1712209)) (lf 3260685)) (node (node (lf 1812127763) (lf 1144040757645852683) (lf 1812127763) (lf 1812127763)) (node (lf 12953526453) (lf 1103475376321282056) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612367) (lf 7231862355198526914592) (lf 140202699612367) (lf 140202699612367)) (lf 3440961)) (node (node (lf 990895282853150860) (lf 8486421102795223040044) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115557171361) (lf 1103490771363348516) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361844068098150) (lf 8560181056392919564330) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3506553))) (node (node (node (lf 1204359) (lf 98965107179572) (lf 1204359) (lf 1204359)) (node (lf 15637815461) (lf 126451354222646) (lf 15637815461) (lf 15637815461)) (node (lf 13893214411) (lf 6124985642184786214924) (lf 13893214411) (lf 13893214411)) (lf 2105565)) (node (node (lf 112711552835717) (lf 112159246647372) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1026932872743518284) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 6051252714582900473878) (lf 1728659) (lf 1728659)) (lf 3408153)) (node (node (lf 46732801155093) (lf 7516635160) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844155546) (lf 1103478675124649996) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007331) (lf 999900283084193824) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 53330676293657) (lf 94565516967980) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 1103509463463952426) (lf 5033746499) (lf 5033746499)) (node (lf 925741) (lf 1071984267011932264) (lf 925741) (lf 925741)) (lf 94567060045848))) (node (node (node (lf 4630618117) (lf 125351036895243) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1026922976333430842) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448781) (lf 6051225687487578062860) (lf 5436448781) (lf 5436448781)) (lf 140204310388927)) (node (node (lf 1433739) (lf 119855827910746) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 139646433362004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966907031) (lf 6494019608349008805910) (lf 14966907031) (lf 14966907031)) (lf 3211559)) (node (node (lf 18143619751945) (lf 810742496564248620) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956091) (lf 1103503964429336596) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003056068993060733092) (lf 8781415881189735350308) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440987)) (node (node (lf 11476983971) (lf 7527136372163099492404) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565910645915652) (lf 134706147819630) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040911023) (lf 139647037456408))) (node (node (node (lf 319495) (lf 102263910203450) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 8043699256020504772672) (lf 3288703013) (lf 3288703013)) (node (lf 5302214727) (lf 8560054939110678544396) (lf 5302214727) (lf 5302214727)) (lf 3318163)) (node (node (lf 5436219409) (lf 1035953265466703883) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 1035953266674679908) (lf 101716973740197) (lf 101716973740197)) (node (lf 990912328639266970) (lf 7674755344256643710998) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391797)) (node (node (lf 10805797005) (lf 7084387488397454164012) (lf 10805797005) (lf 10805797005)) (node (lf 1581121) (lf 1103509462390210586) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 936849888703545382) (lf 135805726941383) (lf 135805726941383)) (lf 3342697)) (node (node (lf 11611185285) (lf 9371972909123995729972) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 5460866824533992112136) (lf 1630403) (lf 1630403)) (lf 974899) (lf 981879286095626284)))) (node (node (node (node (lf 155659) (lf 98961684070411) (lf 155659) (lf 155659)) (node (lf 11879637157) (lf 1026932871938015286) (lf 11879637157) (lf 11879637157)) (node (lf 15637979273) (lf 828755799051681800) (lf 15637979273) (lf 15637979273)) (lf 8121147447)) (node (node (lf 1269899) (lf 105562176880704) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 981896874993287244) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 7305631310497920057364) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211535)) (node (node (lf 12013707411) (lf 9329115248) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 1103489669972656136) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556818512) (lf 6494001599448057430048) (lf 193520556818512) (lf 193520556818512)) (lf 3178821)) (node (node (lf 6375612447) (lf 981879282807242796) (lf 6375612447) (lf 6375612447)) (node (lf 141300197695649) (lf 1103478676869480486) (lf 141300197695649) (lf 141300197695649)) (node (lf 1908965) (lf 882809992917844030) (lf 1908965) (lf 1908965)) (lf 3416479))) (node (node (node (lf 1335435) (lf 102258474139659) (lf 1335435) (lf 1335435)) (node (lf 12416589961) (lf 139646433361974) (lf 12416589961) (lf 12416589961)) (node (lf 120410416439491) (lf 7010429357724455305228) (lf 120410416439491) (lf 120410416439491)) (lf 1810621)) (node (node (lf 385041) (lf 119855827861588) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 1035940072535146572) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681647124) (lf 7010483406417541988374) (lf 186922681647124) (lf 186922681647124)) (lf 3195163)) (node (node (lf 12147925125) (lf 112157702848536) (lf 12147925125) (lf 12147925125)) (node (lf 12685107381) (lf 1103496267310956556) (lf 12685107381) (lf 12685107381)) (node (lf 57731139264581) (lf 7674728328156437577760) (lf 57731139264581) (lf 57731139264581)) (lf 3211601)) (node (node (lf 10625756967207516225552) (lf 1026915281094344748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1103490772168654896) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 8560181067388035842110) (lf 1957999) (lf 1957999)) (lf 102263641554968))) (node (node (node (lf 9463472261) (lf 7516635143) (lf 9463472261) (lf 9463472261)) (node (lf 12550774955) (lf 981886980865081402) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 6125039685380314759180) (lf 112713566560397) (lf 112713566560397)) (lf 1153061708849987774)) (node (node (lf 1695919) (lf 1035947767908483083) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1026940569861783642) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 7305703369191469744150) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 1269787) (lf 810742498443296812) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1103473178237517846) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 7305766427282834440228) (lf 61029942616135) (lf 61029942616135)) (lf 3277151)) (node (node (lf 8338730055520019054755) (lf 918833286473154612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 1103496271069052996) (lf 15369609413) (lf 15369609413)) (lf 140203773452463) (lf 94561624227851))) (node (node (node (lf 1368199) (lf 102262098051079) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 9371864829330008408128) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 855785093665898508) (lf 7449731143) (lf 7449731143)) (lf 3514795)) (node (node (lf 14026940557) (lf 125353654616164) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 1144039658134372452) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 7674566195271317061658) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 12684845197) (lf 837764095133827116) (lf 12684845197) (lf 12684845197)) (node (lf 1441187619047604256) (lf 134702523744288) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870068535266394310) (lf 7674701309857208188966) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3285391)) (node (node (lf 15369281669) (lf 1144013269855240244) (lf 15369281669) (lf 15369281669)) (node (lf 15503777987) (lf 5903633718300100444168) (lf 15503777987) (lf 15503777987)) (lf 2023669) (lf 1035922481355735084)))) (node (node (node (node (lf 548883) (lf 1026919680147488820) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 7516880950) (lf 12416589991) (lf 12416589991)) (node (lf 1908873) (lf 936849886690279432) (lf 1908873) (lf 1908873)) (lf 17114783975)) (node (node (lf 9887797105876965343236) (lf 112155823800331) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 112158239785036) (lf 11879702699) (lf 11879702699)) (node (lf 114912791199888) (lf 7010510426915794632724) (lf 114912791199888) (lf 114912791199888)) (lf 3326223)) (node (node (lf 14161207443) (lf 1026915279751708696) (lf 14161207443) (lf 14161207443)) (node (lf 11584834533905444192282) (lf 1103503963624030216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913040483) (lf 7674593220167616217120) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 4228112407) (lf 1144008871808499756) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545760) (lf 1103490771497566246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15235375275) (lf 1044939579503476798) (lf 15235375275) (lf 15235375275)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 112155286749191) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099600830600) (lf 8412580091001303466042) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 7674512144379207122956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1720444884563640414)) (node (node (lf 385055) (lf 125353654517844) (lf 385055) (lf 385055)) (node (lf 11216124835161333661712) (lf 1026940568519524436) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1827015) (lf 8560009908611962896406) (lf 1827015) (lf 1827015)) (lf 3326235)) (node (node (lf 30238650343447) (lf 125351842578456) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 1103472078591655956) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 6272640672762163413028) (lf 7047258149) (lf 7047258149)) (lf 3342673)) (node (node (lf 2617548835) (lf 94566053969964) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1103509463866605616) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 7674755370644922777670) (lf 69826438291535) (lf 69826438291535)) (lf 9060384792))) (node (node (node (lf 13221601413) (lf 9329115190) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 9371972912422530613306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989769868) (lf 7010501415318493364236) (lf 990906280989769868) (lf 990906280989769868)) (lf 17249059008)) (node (node (lf 2214731789) (lf 119856096542810) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 119854821408858) (lf 12550824099) (lf 12550824099)) (node (lf 1558295504352788506) (lf 936849887629803542) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260715)) (node (node (lf 10404368998033136959498) (lf 864785690750533676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117051) (lf 1103489670912180246) (lf 140200686117051) (lf 140200686117051)) (node (lf 56631493189671) (lf 8781541981979301953572) (lf 56631493189671) (lf 56631493189671)) (lf 3408225)) (node (node (lf 10773348923200854310916) (lf 98963563380788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 1103509465343000646) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856913489) (lf 864785690750451723))) (node (node (node (lf 9739988966106397196292) (lf 102263642062906) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 846773498580123812) (lf 8412697187890150195264) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 8560145011103226118156) (lf 14966989007) (lf 14966989007)) (lf 3211529)) (node (node (lf 11879587985) (lf 1144039658738401380) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 139646433427568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701903) (lf 6272640667264605274138) (lf 69825498701903) (lf 69825498701903)) (lf 3359035)) (node (node (lf 12684894349) (lf 9371783753541599313964) (lf 12684894349) (lf 12684894349)) (node (lf 106115691421857) (lf 1103496268653133856) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266164902) (lf 8560081977201117233194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391859)) (node (node (lf 8412526040113556504708) (lf 1026922976333217846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637995717) (lf 6125039683181291503624) (lf 15637995717) (lf 15637995717)) (lf 2023651) (lf 94566053412875)))) (node (node (node (node (lf 1138821) (lf 1035926877187244043) (lf 1138821) (lf 1138821)) (node (lf 15637880999) (lf 1035953265466703926) (lf 15637880999) (lf 15637880999)) (node (lf 99739700883462732043010058) (lf 5534689831825006821388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 206716307161192)) (node (node (lf 13758505101) (lf 1026932874287022156) (lf 13758505101) (lf 13758505101)) (node (lf 11745452199) (lf 9371927886321861476428) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 7305766418486741418004) (lf 5704933395) (lf 5704933395)) (lf 3227927)) (node (node (lf 1220629) (lf 918833285130780696) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 1103464381473275916) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 855785095008075808) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 35736342749209) (lf 981879284283686956) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 1103512761730449446) (lf 1597507) (lf 1597507)) (node (lf 15168258218) (lf 1044943977549987910) (lf 15168258218) (lf 15168258218)) (lf 9060139019))) (node (node (node (lf 2483101701) (lf 119855827861558) (lf 2483101701) (lf 2483101701)) (node (lf 1044936280432230536) (lf 918836584202731578) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535388921869) (lf 6272568601973985820684) (lf 44535388921869) (lf 44535388921869)) (lf 141304358887647)) (node (node (lf 1187979) (lf 7516880907) (lf 1187979) (lf 1187979)) (node (lf 12953460909) (lf 1144039658134208596) (lf 12953460909) (lf 12953460909)) (node (lf 1630359) (lf 7305649325995941199894) (lf 1630359) (lf 1630359)) (lf 3178789)) (node (node (lf 10134634630) (lf 126451891093528) (lf 10134634630) (lf 10134634630)) (node (lf 1548461) (lf 1103486372243030036) (lf 1548461) (lf 1548461)) (node (lf 125909316706469) (lf 7010528450110397169700) (lf 125909316706469) (lf 125909316706469)) (lf 3490133)) (node (node (lf 11208532131) (lf 1035926877187260468) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 134703463465030) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361578709332299202606) (lf 8781650087062056714310) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 126452897726488))) (node (node (node (lf 7231862348606289805445) (lf 864793387331960843) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288703019) (lf 102262635364410) (lf 3288703019) (lf 3288703019)) (node (lf 5436465227) (lf 6494019602851450667020) (lf 5436465227) (lf 5436465227)) (lf 3219847)) (node (node (lf 3288473609) (lf 9060614240) (lf 3288473609) (lf 3288473609)) (node (lf 169328347856932) (lf 126451354222688) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 7453376400973216923670) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 14698373275) (lf 1026915279751790636) (lf 14698373275) (lf 14698373275)) (node (lf 139650863194298) (lf 1103509462121775126) (lf 139650863194298) (lf 139650863194298)) (node (lf 128108608413863) (lf 855785095410728998) (lf 128108608413863) (lf 128108608413863)) (lf 3539297)) (node (node (lf 15369281699) (lf 98963563479092) (lf 15369281699) (lf 15369281699)) (node (lf 1468229558381068294) (lf 1103509466014089296) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 7584161841) (lf 94563637493771))) (node (node (node (lf 1122437) (lf 105562176651328) (lf 1122437) (lf 1122437)) (node (lf 846773498580074636) (lf 1026926276210622528) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 8781541968785162420236) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 1204243) (lf 126453166243942) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 1103466580228128776) (lf 65424633159703) (lf 65424633159703)) (node (lf 12913288357932668928030) (lf 7453376403172240179226) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3244351)) (node (node (lf 990879889287708812) (lf 9371810775139363586092) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115691323553) (lf 1103475378200330276) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 1044936280029069354) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 10846928735012479320070) (lf 918839882200645686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1908935) (lf 7231844327605877866504) (lf 1908935) (lf 1908935)) (lf 1859763) (lf 837768495797583924))))) (node (node (node (node (node (lf 286725) (lf 918833285130780683) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 105561169854518) (lf 15503515811) (lf 15503515811)) (node (lf 14027366537) (lf 828752500516749320) (lf 14027366537) (lf 14027366537)) (lf 2023543)) (node (node (lf 352267) (lf 1026926277217255488) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 105561170247744) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 6493974571253223391252) (lf 62128917192781) (lf 62128917192781)) (lf 3293453)) (node (node (lf 5570224147) (lf 8053981191) (lf 5570224147) (lf 5570224147)) (node (lf 12886417588) (lf 1103478674856214536) (lf 12886417588) (lf 12886417588)) (node (lf 17114587343) (lf 7305649331493499338784) (lf 17114587343) (lf 17114587343)) (lf 3506497)) (node (node (lf 2214846491) (lf 918828889500385324) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 1103496268921569316) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257893) (lf 891813893100847152) (lf 15638257893) (lf 15638257893)) (lf 3539321))) (node (node (node (lf 1335431) (lf 98965375615028) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 126451891093558) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 6272559594774731063308) (lf 120410282221763) (lf 120410282221763)) (lf 2105533)) (node (node (lf 13758734477) (lf 112157702848523) (lf 13758734477) (lf 13758734477)) (node (lf 16040583343) (lf 1026932873280389196) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 6125039690877872898070) (lf 14698569923) (lf 14698569923)) (lf 3490073)) (node (node (lf 46732801122309) (lf 1026922976333217816) (lf 46732801122309) (lf 46732801122309)) (node (lf 846779546229620890) (lf 134702523580428) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859779) (lf 1044936279357980704) (lf 1859779) (lf 1859779)) (lf 3260747)) (node (node (lf 53330676293649) (lf 94566053838892) (lf 53330676293649) (lf 53330676293649)) (node (lf 13356277955) (lf 134702523875376) (lf 13356277955) (lf 13356277955)) (node (lf 827469) (lf 8560172060188781084734) (lf 827469) (lf 827469)) (lf 94567328481304))) (node (node (node (lf 2483200005) (lf 125353654517814) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 102262098264122) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082885) (lf 6272586616372495335436) (lf 114912724082885) (lf 114912724082885)) (lf 140203773386943)) (node (node (lf 1695883) (lf 1026940570868416602) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1026940568519573594) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 828755799991205910) (lf 16577716375) (lf 16577716375)) (lf 3227943)) (node (node (lf 1261025489527685140) (lf 8043591158634331406380) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356211743) (lf 1103509461987557396) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099004218327990436) (lf 7010555471708161441828) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490139)) (node (node (lf 12013854883) (lf 8412580087702768582708) (lf 12013854883) (lf 12013854883)) (node (lf 13758931139) (lf 1103496270666399806) (lf 13758931139) (lf 13758931139)) (lf 17114718415) (lf 810742494416699403))) (node (node (node (lf 581639) (lf 1026922976333217803) (lf 581639) (lf 581639)) (node (lf 3020201997) (lf 918839883542921280) (lf 3020201997) (lf 3020201997)) (node (lf 6375989323) (lf 8781415867995595816972) (lf 6375989323) (lf 6375989323)) (lf 3326211)) (node (node (lf 9731940489) (lf 1035953267949748324) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 9371981942711529554020) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832853197) (lf 8191264178321450680342) (lf 14832853197) (lf 14832853197)) (lf 3424565)) (node (node (lf 14832378011) (lf 7527109346167288709164) (lf 14832378011) (lf 14832378011)) (node (lf 35738356162593) (lf 1103472079396962336) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 999900283486847014) (lf 135805726941351) (lf 135805726941351)) (lf 3162479)) (node (node (lf 15369347237) (lf 1035926877858742324) (lf 15369347237) (lf 15369347237)) (node (lf 15503777987) (lf 6272523563778688778248) (lf 15503777987) (lf 15503777987)) (lf 811091) (lf 94567060471852)))) (node (node (node (node (lf 286731) (lf 981883683873701940) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 1035940071326974006) (lf 12416508069) (lf 12416508069)) (node (lf 1908945) (lf 855785093397463048) (lf 1908945) (lf 1908945)) (lf 8523800679)) (node (node (lf 1400971) (lf 105560632983563) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 1026932871938080844) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 7674566191972782178324) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3244303)) (node (node (lf 14161191059) (lf 139647037456496) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 1103490769484300296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818464) (lf 828753601639006240) (lf 193520556818464) (lf 193520556818464)) (lf 3195205)) (node (node (lf 2080595991) (lf 1026915279752036396) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 134702523793446) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040878283) (lf 891817192172601406) (lf 16040878283) (lf 16040878283)) (lf 3359103))) (node (node (node (lf 1335443) (lf 102263909990454) (lf 1335443) (lf 1335443)) (node (lf 15637881009) (lf 139646433427510) (lf 15637881009) (lf 15637881009)) (node (lf 13893198019) (lf 7231790286609372577804) (lf 13893198019) (lf 13893198019)) (lf 140753864720572)) (node (node (lf 647185) (lf 9060483156) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 112158240014412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681532436) (lf 7231844335302459260950) (lf 186922681532436) (lf 186922681532436)) (lf 3244315)) (node (node (lf 98966046916740) (lf 112158239719448) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685107373) (lf 1103509461450686476) (lf 12685107373) (lf 12685107373)) (node (lf 6778806341) (lf 7674737335355692335136) (lf 6778806341) (lf 6778806341)) (lf 3244369)) (node (node (lf 12953329809) (lf 9371972904725949218860) (lf 12953329809) (lf 12953329809)) (node (lf 13624729795) (lf 1103492971191943216) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574823) (lf 8560226103384309628990) (lf 69826572574823) (lf 69826572574823)) (lf 102263909990424))) (node (node (node (lf 10000343173) (lf 9060614198) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 8486529196882861523002) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 828750301761896460) (lf 114912724033677) (lf 114912724033677)) (lf 1153061708313116862)) (node (node (lf 927837190414745734) (lf 119855828041818) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550840499) (lf 9371972930014716657754) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 855785094336987158) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 50031738740763) (lf 810742498980167724) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 1103478675795738646) (lf 69823216672799) (lf 69823216672799)) (node (lf 61029942616103) (lf 7674701308757696561188) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 1351717) (lf 8412634130898297126964) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 1103509465208782916) (lf 13758931077) (lf 13758931077)) (lf 1144045712428351662) (lf 94567328563244))) (node (node (node (lf 1630343) (lf 102263641997370) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1026926274868314176) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 891813890684928012) (lf 7449862223) (lf 7449862223)) (lf 3547567)) (node (node (lf 10805715081) (lf 125353386246244) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424759972) (lf 126451891175526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690034767) (lf 6272631660065350516762) (lf 53332690034767) (lf 53332690034767)) (lf 3408183)) (node (node (lf 14832328845) (lf 8412553061706957799468) (lf 14832328845) (lf 14832328845)) (node (lf 175926222913568) (lf 1103486373048336416) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266394278) (lf 7010555475006696325162) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309935)) (node (node (lf 99517413499013) (lf 918836583665713206) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843527) (lf 6493929528659879837704) (lf 15503843527) (lf 15503843527)) (lf 2007267) (lf 1035922479140667403)))) (node (node (node (node (lf 548899) (lf 1026919677798285323) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 139646433132598) (lf 11879637129) (lf 11879637129)) (node (lf 1044949476048404616) (lf 999900281473581064) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 2089207)) (node (node (lf 81000834017446539126980612) (lf 981896874993221639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8412697194487219961932) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8191102047635353419796) (lf 1728595) (lf 1728595)) (lf 3227925)) (node (node (lf 12013756563) (lf 94565516541976) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559979) (lf 1103509461182251016) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913024067) (lf 8560036935707285307424) (lf 6913024067) (lf 6913024067)) (lf 3211591)) (node (node (lf 6375596055) (lf 981879283209945132) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595480224) (lf 1103496269055787046) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15973761226) (lf 1071964475802632260) (lf 15973761226) (lf 15973761226)) (lf 3539327))) (node (node (node (lf 1089541) (lf 112159246352438) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230564) (lf 8486367067296275890234) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1679437) (lf 8191020978444014092300) (lf 1679437) (lf 1679437)) (lf 1720444884563640382)) (node (node (lf 647199) (lf 126452897726548) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 1035953265466703956) (lf 11879702701) (lf 11879702701)) (node (lf 2023647) (lf 8781370837496880168982) (lf 2023647) (lf 2023647)) (lf 3178785)) (node (node (lf 84022336846697872777953286) (lf 125352379449368) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581245) (lf 1103473178103300116) (lf 1581245) (lf 1581245)) (node (lf 57731139018789) (lf 828753601907441700) (lf 57731139018789) (lf 57731139018789)) (lf 3375445)) (node (node (lf 2885984291) (lf 1144008871808729132) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 1103512762401538096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291503) (lf 8191264204709729747014) (lf 69826438291503) (lf 69826438291503)) (lf 119855827861528))) (node (node (node (lf 11074183301) (lf 139647037456438) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1035930176393625658) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 8560027917512914272268) (lf 990904631520952460) (lf 990904631520952460)) (lf 3162371)) (node (node (lf 3288473613) (lf 125353386082400) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1144034160576168026) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 999900282413105174) (lf 122610379350171) (lf 122610379350171)) (lf 3309867)) (node (node (lf 85232590957989897410068490) (lf 918828887084285996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 1103490770423824406) (lf 140200686117039) (lf 140200686117039)) (node (lf 61029808136231) (lf 6494019617145101828134) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)) (node (node (lf 10773348927598900822020) (lf 8412697181293080428596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1103512763877933126) (lf 1630279) (lf 1630279)) (lf 62129856913457) (lf 918828887084204043))) (node (node (node (lf 1188959098322862084) (lf 102263910498362) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 792728653582860428) (lf 981890279399964736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 7453376395475658784780) (lf 16040730831) (lf 16040730831)) (lf 3227913)) (node (node (lf 14027071633) (lf 1144039658134208523) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 1103458883646619656) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701855) (lf 828753601236353050) (lf 69825498701855) (lf 69825498701855)) (lf 3391803)) (node (node (lf 14832377997) (lf 7527136367765052981292) (lf 14832377997) (lf 14832377997)) (node (lf 106115691389105) (lf 1103509462792863776) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870067985174806694) (lf 8781442906086034505770) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627)) (node (node (lf 1368103) (lf 1035930175722176566) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 6493974564656153624584) (lf 13356277897) (lf 13356277897)) (lf 2023635) (lf 94567329103916)))) (node (node (node (node (lf 1204357) (lf 98963563118599) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 125351842578486) (lf 15637733513) (lf 15637733513)) (node (lf 12175202411205714526218) (lf 5682263784414951669772) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 25233924214)) (node (node (lf 112711552868493) (lf 1026932871938015243) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 112157703012428) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 8191246162823429537812) (lf 6107586627) (lf 6107586627)) (lf 3277079)) (node (node (lf 46730922074131) (lf 1026919677798285336) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816351084699) (lf 1103472078054785036) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 882806692772347936) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 53328528793625) (lf 981879284820557868) (lf 53328528793625) (lf 53328528793625)) (node (lf 4765294659) (lf 1103478677137915946) (lf 4765294659) (lf 4765294659)) (node (lf 130857051963562) (lf 1071965575314260038) (lf 130857051963562) (lf 130857051963562)) (lf 9060384779))) (node (node (node (lf 4630585349) (lf 119852807667723) (lf 4630585349) (lf 4630585349)) (node (lf 1044936280432214152) (lf 8043699252721969889338) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 42336231399437) (lf 828744804203675660) (lf 42336231399437) (lf 42336231399437)) (lf 141304358887615)) (node (node (lf 1187975) (lf 9060679764) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 126451354222676) (lf 11879686289) (lf 11879686289)) (node (lf 2023575) (lf 7674584207470803320854) (lf 2023575) (lf 2023575)) (lf 3195173)) (node (node (lf 18143619768341) (lf 8053981208) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 1103489670777962516) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 7305676355290286866468) (lf 128108474179749) (lf 128108474179749)) (lf 3539285)) (node (node (lf 11476967587) (lf 98963563135028) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128261) (lf 134703731900490) (lf 46734412128261) (lf 46734412128261)) (node (lf 13503584176538181550126) (lf 8191291228506517274698) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9060614168))) (node (node (node (lf 1105927) (lf 918836583665713163) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1144016568390123578) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 7010528436916257636364) (lf 5436465223) (lf 5436465223)) (lf 3227907)) (node (node (lf 5435957257) (lf 9060679776) (lf 5435957257) (lf 5435957257)) (node (lf 169328347856916) (lf 126451891093600) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253867210) (lf 7674737329858134196246) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309873)) (node (node (lf 120409073868947) (lf 94565516623916) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689390) (lf 1103512760656707606) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 131407143526599) (lf 882806693175001126) (lf 131407143526599) (lf 131407143526599)) (lf 3178857)) (node (node (lf 125905692565667) (lf 8486529193584326639668) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468229558850871302) (lf 1103512764549021776) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 7583965233) (lf 94567328809004))) (node (node (node (lf 1187977) (lf 105558753935371) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 9371972915721065496640) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 6493929535256949604372) (lf 14966972615) (lf 14966972615)) (lf 3178765)) (node (node (lf 1543675923) (lf 126452897874022) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 1103469878763061256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357382577569822) (lf 8781541976481743814682) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3350935)) (node (node (lf 990895282853200020) (lf 918828887621337132) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197744817) (lf 1103478676735262756) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642343) (lf 7305766430581369323562) (lf 66528037642343) (lf 66528037642343)) (lf 3408249)) (node (node (lf 10847144907794593103878) (lf 105558753935414) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630345) (lf 7305631303900850290696) (lf 1630345) (lf 1630345)) (lf 1728691) (lf 837768490630152203))))))
set_option maxRecDepth 524288 in
private def p27711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180c2a142f38c0a0bca6e7c06d1b9d082e036820a84ab023c12a4dd1811e37422a4c6030a91151630185448a8f180c2a342f18c0a0bc217ac60505e90bbe30282ee9bdb18146f64dc180da3702722c2a71d151b3e367824480e73a0403946778a4e00d20bec6770ef61b7415785a5056505ee0be862d02f51b5614286d48dfb03f409e46d581c20d9c15746d19cc61b42358c509094213921ccc6d50d610d46147806503220d441cc8e448d8f1894316839287331b1c3bd86fc87230e6431383908e531bfc39446ab8f121aaa77cc08301ae098c02180929def00c41ea4ef5811a3bb2743c03307a939067438246817702ec2ec8e409de714dc57141ff80ca07fa348c69101753bc607c8eef88e6033a776c0f91dd711d40674ee98576033a773c5d9091906a61b381a89dcb021c73d4ee38e2a19ca770c6ad0e2d3b360308ecc9dbf0e942114e579cae02ea76ec2891c893b6e07c8e5c9db31c5c391c78b0e4539760478295019d1a2e03080bb0d161e243398077000e1e3238cc0bb1cba04e2347c0bb0d161a3c3c4877b0ce61c6403a800907b13b5605d868b0d1e1e243bd86730e323b541ec4ed780da0a5c0674ed5801201da365c2fb0d953b4e17d8e7a9da300e404b4ecf81ba11943304ecd856637e47224ecb88ba018473543db80c20f6a764c72b09191a5634a80ba9d8f02ec34587890ce601da762c061028604e26f2c50b1bc93b0e73f872e8cc301843304e478d1602ea720ce4105651e3672381fe8eeb1e343ba85ea9d77018475d435186160d42760ce7f0db93afe0a18ebd81b601ee030807a9d7700f40394eb98286036c14186ca9d6f018471f4eb580c200fc03a4e6786ce0aca726c50b091d1b2e0308e670e9e1b2c0fe8013000e3932733c0610cf61a847334e579cae080a759c69d0d5d197600c80bb0cba196a36bc74f0dad1c463bd87109d6306fc13c4eaf821204f238fc6ff0e3d19fe33f80ba8d1b1a3405d4663861602ec33181529bcb02ec2478de50d153ab674f836e9d033a040d44eab80c2034c04980751d5339fc34142438616090a753c08704853a961a283689d471e4c37bc78d0ded1b563b686d49d431cd437f86888d0f1b5c3a786869d3f1e043824e3b893238ea74ece050a1d3a6e304861c8e871e343a147818f061e02349c69301751ce63c687389bef0b2c16f46cf8d9e37dc157470186d21bd638086f49d3338c416e4e9785960b7274ac6eb0e163a4e3c38dc49d230b74747c6eb0e161e1c30f4e8d859a0d34187478f8f221e3c7194e8b88ee033a744c4830a1104f6035813c9d0f02ec32e86d09d0b1e243674e838ef61b1a740c6b91cff1dec33b4e7d828606a273dc0630176397409d4e798db20aca73bc7910de939d6718861c9cdb1b4473182b08d031e2c3404e439c860ac272dc78b0da1395e72d86c68d870194736467f8d161e2433f4669809a013c0c146658e3e02ec33486948cb31b0c36586590cca19cc38e8e569ce71a3c05d466181761a2c34786590cc219cc38c8e579cae01da738c77b0e3139be365874f0e3939b60dd81fe9cd70e941f04e6981ee06c2733c073000a04da732c093055e1a04731c78b0db539860488e5f88e2033a72cce5901751a763bd869c9cbb1a7472dc77b0d1d39663488def026d1b7e33286de9caf00241ed46998f121a6271fc073017638fc3394e558eda1ac2725ce4b0d85394e0c781369ca31e2436146ad8f161ab238ac7890e29393e0aa87278176198e356865d8f161a32005c1550d5a1ac432e86630d1a1c9c05d800b08391a7e34f876d0d91393609b80730d32392e3c486729c9319943654e478d9602ec332869282c302340b04e45837607f20b0c11102c1390e05d8e418db238fe3c4868a9c7b07ac5554dcd811a0582379c6091b9919be33786f29c2f385c37a4e0d866e13ac7064e3b895a19b639e861f0cda1e1271cc6711c3d38de3048e330ce319c43c74e35813a1162719c6090c71383e70786f49c631dfc372c78d0dc938be3bf861e8cd71e04335870506d119c6338877d0c3d38b62f482de9c57182430f4e29838600d2713c1a50a1d1c0633887009c4b1cec2564e238eb219b4383836a9c4312642694e1f8c2218e270ec1a506d5386e1b583011c331c04376c7910dd9385e3c886e29c2b0b2416f47778eee17aa39dc7830e75384e08c81170c011a9e33686a69c231cdc3a0c7910e81383e3c8877c8dcf1e0c3734e0d835e02740c04dd58bde3752705c29f04a93826273842b08a1381e2868e058f021e0c3ab45418c061502701c61106920bfa136c1bf04da0952700c355064537fe26284c1023537861d78de095571814182833305dd2a8e5518aab0af616045564aab955e15f45554aa3954e2a942bf8aa29bfb001c000828303fe37ee1588df98d8637de3c486d89beb0cbc1934df38ca60cd43174df18e3637be3b6869e9bdb0cb416782ee9bd7031c0658034838707040e186009bd3120c06747498f121d226f3c48b0e2a37963c4872a9bc70a6c2e74de1812211e421a4ddf8c0a07ac2a4444781220ea42234ddd88ea1422223c44708e210d20f0c1f303c200d26edc5f11bb313ac19e862e9baf17c46eac3371ba713ac3174dd1838a09526e7c5691b81373630e8dcb8c6e37263be8dc78f221e3a6e2c60d0c3d370e1668341061937060e2829d0415) (q (ReplayFast.packedGroup 6 0x233431d87550e7212bc1dc84411c12228a31dc11d1c4a233431d88fa9c4b02140448fa9120b12643d0ce250e8918ee08e87a110d618ec48286091c5e021404386f70e7212b4625c5e906251e86274850b033618ec4828609066205740c080510c3e047431d89050c121e84040877f0efa1ce46e384ad095e18e424b833f09ca0c8c08682d5006a109c22088a291f7047431d8905010a021c28784ed09e22334250884b0efe1bdc39c84ad0bd2239627483131f8a13823f7c7550eae1ce43c084ad0bc6187a31dc8fb1f823ee44728fb711f618943d08081010a022404185a50fde029c31d88cd08563cdc22b8c4b04960f2c1e9815b006918ee31d86fb0e8e02140448fa911713ece7e582de8a3b147c28e80348c773ef431d8503119918ee7db8fbd0c7618f447d8623010a021c7e485a50b421fbc472851b0c021664163824d1f653ef604280891f7a233445c8fa90e8a1e04480884b9b8a212a7e5c5e50c3d3f267db88db11f6189c31280850112125c26a87450e861cec3aa85a30b4a228c3f780a71f8622e27e3c4850a193f0e25684ab023a0ee40c28459033612142884fbd9f6e18943d080811f8617ec7de88a3085616742cb82a10b8e033c04e849308a93f0e7db88fb0c4a3f0c26f4fc582ba21aa40ec085010e0cbc19c881c9d3f3a7c1b54fc388563f062d188a29f6f3edc2758fbf91463ef62d188fa9f7709342cc4fb79f6e23947dcc5a111f53ede301862f067a3ed63f785a511f53ece189886a9f63146c2a14faf849a0c8240ec86b103a3eb616583129f570af41c94315859a0d3418a4fa9893213527d3c29f063a0d8a7d2c6170ca13e8e032871d1ce23924739800f03fd3e8604484690eb53e7e04580e9019d3e7627384e49f371a0438b4f99874a3e5e1f08f959dc601da7c9c0f71dd53e4603187791be204ea7c7c03f1f1b037403b4f8b8a42165a7c4c03f07c23e1e77180749f0b044409e45018a02128426f4f838baa15342dc4f8186ce062c0394f7f832a0bec09b4f7d81b2011422180969cdb09640db8e6c9ef70df40d84f7982ea18ba33bc5290ced3dd601e80769b7f3dd43c44db59b7e11842358db49b7f36fc22f8db69eef157c2b286009eeb168c2454f7387123dc607a81b09edf1b0c1858f6d9ece1b127b5c0870516198a7b4c33b05dd3906043828b061639027b3ce5b048d3d9672581fe9cdf0bec07f8e630d3e04da1c3c38f070e18ba3b3c7670e8a1342100ce6f04013d8e230875a9ec30a641ad4f5f870618ba7aec039088601d47adcea901293d6614d82c49eaf171c3244f558a3615027a9c37706b53d4603580ce9e9f034c01c80749e9b194c3254f4b861606440a94f4985323bb2766c1b7048a3b340ea4f478b9e3d16290859c9e870e7c1ec4f418dfe1b3279fc06b1c893cf60ff8f3b802e0f82799c4831e653ce6141854f0bae16e26f4c2a71bd13cde28d859c9cdf39bc1ef4f358a4215ca799c6471e493cc6165830c9e5f110c04a4f2d8ce601da78cc75b1e3109ce139862e9e570dec3174f2988be3b52793c00907b137ee141854f0bae37ec0ff4ec98eb63b22792c2a70b9d3c8e01781f49e4304ac0ed80349e3f19043174f1d82723acc0aa45bb8e9e16ea786cf0d06b53c6e2ce851b0a5207d278cc67300f53c5e184835a9e2b13340aa4f138612054a29fc53f04793c4630283069e1f154473586c29e1b0a9c3244f0b86ca06c2784c39f07c13c1e2d089149e0b0a9c781c481019d39b61408e6d04893c063238eff854e0d8277ec3cd1baa150277dc2a7019d3bc6184836506b53b7e0c3803b00e53b76076844f01513ae673f807a8d9f021c12c81b70d9d0eb601c8eb887570eb41d586009da3064c3ad4ecf854e18fc1b046d381ba0a0401e8259036e091473386d29d9b1b043694e6581ae010c1318e649d73024c73386829d57392433d80769d03080c735ce6f07c1399e73f80768017022400546cf85021b3a732c0831cc91e36032878c9caf019472b4e4d81ca3b9a723c0891d9d1e461418ecc8cb3019c32c4243810e090a3c5c0df09151e262308e4c8f070a14733477b81123b7a3bcc4671cd51dde0418eaa8ee701bc778477183123b123b7c1891d710f6e22f83da8edb020c768407780c201da03cc06100f101d6030807482a702140a941fd80ca07f204bc083012d0916043824482ab02140aa4157810a055a1eec06707b9024e0418092883f022420f43d980ce0f621f0c06707c10f7e03383de84030194100420580ca0812101c065040504ee031813a8273018c09c413780c604da20ec089083910860448420812b020c04a409981060262123c087048d108e04484228ecf1e0c3bb46f18f061bc232fc77b0cbd1d863bd87608d831dec36046978ef61a5a3adc7891c8d195e3c486568e431e243b3470b8f121c82384c70b0e111bae38586ea8d531c2c35447598eb61d623a3c75b0e8d1cf63ad873c8ccf1e4433346ff8dfe1dc23b2c6ff0ec91d4637f87508e6b1bfc39a47138dfe1c4a3a7c74f0edd1d8e3a787628e9b1db43a646bb8eda1aea32dc78b0cb51c3e3c5870e8d7f1e2c35f45eb8ef217aa333c7730bd5006633380188cbf197c00c465b8cb6006232bc657003101ce06d806100e5398e0328edc9ca704140318e529c17023c705426d811e09b221ac091086902a604580a88a87) (ReplayFast.packedGroup 6 0x1c243cb4f45867a3f2278ec4e902ba05fa77bc6e505bd34ae17d8d2a9d3f0cec6e94e9590c21ff409287ac9d1f13a43174e7980de01ac0348cd31826399e0a18d209a4701ac0348cd5182a050c6914d7780de01b46b9c5190ae535c633c871b07b2002403a4d6f8b2616542b64d5785061e3232cc65903fd351e2fd85ff0399351608b810d02fd350614881fe9a7f122c69ece670e5d34e638887249a6b030c0d84cfb8b8614842b64cf985460d8a359c44d0d0f0ea421a4685850e035c73942438616096c1218153000a004c34342438d66395436b86850486001c0494cf5815233be1988dd2998b133c0ab468785021a1a65cc18f020a04ea651c063032e1a4a1c2c379070a0c82634c3b50c01319e26e8de098c70a241024c6180b20f5262fc18f020a04fc78e4c5d834a3a7c3104c5982163732296c6e30dd6199c3c3852d0c35314e195862e989318543244c478c16186a622c5e30bca40ea61ec18102fe01440544c0b8856115a3fbc5190fed301628d82490b312f9e312842508a9230627884d091430cf4053827887a3027422a43c987920f4401a4877803e3bda439c091011e3d1213bc7c30116023c15e81e304ed21960f182f490ab3d9403b47c38f8621ca3fbc5870a811f0e3e1902b0fed211e19982ee905f05cc1c347e58122023427484e28bd717ac39e84aa8fbf13ac22a47d98efe37123e9c5ab10ed1f0e81487c28f9f02440478f368f871f0c3e747c983d6150a3e1c7df059a1834048808f0c3e1dfc3e987d90f861dd4289859c8f870244046849709323e743f247af8efe1b946fb47a78fa61f62016c7c3005a1ebc81687cf060a1f243d382cd0c1a1f7c400c1250fd51f4e048808f0fa51fae74782de8fa7169c79b87ea8f5f00b43e987c3105e40c40e787af023a0bb440082c91d2a0b823d7c3350116023c046817b071209e2016c7c3005a20bc182880105921ebc6e2877f0dca0b7c0928864805b4074045808f011a0c14678838906f222844238c45060a33c41c4837911420314048808b0102023c016885517ce23046028263187a0bec62c4c05998a0bec6ab48c1843a082c10d88c097cf022c0478d6f04c6317a460c54b03220d2c1a68c0518c630f462e8c6517ce018c72380dd18c215a463385d7118130162a58263008633146058d7300c6034c7cc8d710ad235dc7d08f2c918311a42de874f0d2521561828cf107120de44508365018a0244045808f005a230469e88551972314c6a08d3903220d2c10e820b0436018c06b8d430a9630147238d3f0ad235142eb8fa11cf1230612b8091003a023c01690349143095c048808b003a023c01688c10616312481a88a0988b311c6518cf919f60bec1318cf5041e33ba460c25701220074047802d118240d46224c55869a1bca624c25f04b231a246ac77f0dca3a5a460c08b011a097c12c8c489143315412d8d4690ef024404785a91141215669e8cb905f634d2413c49909591f0e43b8855059a0cdc045802b003a023418287c3104e23040978182918313a446088d5207b1264092903b895a40e616f90378dd61cfa678c08b00560074046812f02f53116045808f011a3114677825b19e140d679b81f4a0670cdc045808f04f140c619b902f8116023c13d502586724092816c3350116023c813502b8b4a2432814c091011e169479b85a911d93e662328f988c5b023c045862d204d228679b88a0a04f0af413c502583c609ea811c60d204540868108300a0470c0430f90218cde1e1a423c091011e16a4423501f89e2134a423cf37108d386e30682cd0682386a80ec02b027921ce3e985a510e5406e02a80a8839707240e58600a03311941d28ed987c23b64211501781f2125280ac065036a195a809c46920230e942ab83e0a01f041438c500d851e0664739500b836a074a804c0eb04d602a2803c60f0c6d401607a80cea0070a541349001837e09527ffc29906fa0d6a3c7c78f0ef923ee25088fa9ffb3f8c067808d064d3fee21e8439185d3fe674f8dc49f0f3e1c1ec4ff781ee03a461a4ff588be3e541ef4fed86f23fb416783069fe700e421e80948d0f096c3434ff180ae04ba343c0930d0e3a9a7f7c56904153fb61ad8feb818206c27f4ce550d0a02527f3c18f020a054a7f2cec309193f8e047829f019d3f8607f8105183d3f7e08b8dcc9fbb196c33a471980c61c627edc05b00691b4614082af0da23a9a7ecc281036e09641224fd788da15341f04fd58bb20aca7e9c31d053e0d6a7e8c31d1c153f3e07580a89f9b1b9c3824fcb872a05cc3174e39869a38e27e4c4eb014e06127e1c29906c53efe0f182ee9f6b12842704901879a150231dc63b1201312e14f836091b703b424a48cd814e09f245cc0ed015121ae2fe8546909713c4287481d859e0c9a31dc8db1f7e3ed4044884b0efe1d0c042863b11723ea446684e70f0a1d6439c86f7010e20740538fc91f86312c4354fc989ce029c0ae81829f83139c304851b0856137c7e085969f8b0ccc0f582f49f8316b427686349f7b0ccc178463b8c76236a712c24d1be9382628d859691cb0cfc191463b917204743f7811d0c7622e47048e25119a1434276884b0efe1bdc39c84ad0bd223927dcc4e70856137a472c085010e23927dbc4e911f5382671284a1119923ee0ae84e091471444702861e8c7722e4242811d1c4a))) (q (q (ReplayFast.packedGroup 6 0x45ce27684caa2e3083c2b94c4b864e312c1915133829a44ca8b7c125104d45a630c91688e1b195c38683c2a2db0fac886516b89da19328b4c3eb0ae5459e30b91408cdb183433690809c0f381c30f516582fe060c07480a8a03f126480f516383da15228b0c50311f5457e1e6913ea19f13ac05190cea2bb0b2430682fea2b745341904e3581ee38d28acc6090c1a182c514515580d201bc05f80cb22a9455e1ca8221072d455624a8416a2a70cc48a2515186460c94047914ca29f0234047832499e302f40d88cf0a29b0b5416b8034a29702340458182a29306c40c0514786aa0e5282bd0570fe545160bf818301d206c28a1c2a10c95450632983550c9944fe2c68540a27b180c16a851f0c0144ee0d78396a273180c6774f65a1f20d247b25137823a1faa89ac14d09a944ce0cd817e9c2312647085131827a132a897c1a51d3944b608e8574a25717f41904e9d9d3a187a894c51f03ba150a472ce33029a2392335c66b0c39449e1b08320a2330aa488c4e3589d638d2892c125095938be16487751c5d448e0928c44a24317b42f7856ca07340e4257511f8ec61c7288ec2c90c26199a4dec60b1379446e0e88e999d323712748c2c91d2144660cd836ea22f074488ac2c905b931a61d98c68a22717c4317511188fa033a887c2c9221d38b61548274988f15f46234c45988a38b2887c1cf05b9443630c856ca19b0ea48664e9985923a62885c6170c0144266fb82df059227d286dc33521b515d62ba861e9c0b143c702861aa20f0d047fc510586923fe27d6c14d1f59440e0188023025d0b8616482e0a203124c06750ff894600d287ecead0c3d43ee0928e3aa1f318441a48636a1ef03dc0c050f58ca6192270bce171e6143ce1a28e9b1c1e3cc2718cdf71c623a6a1dac3b507521502869c57f21da434c3ca50f18afe311a3fbc3cd0fed162628c85889c5b187c3bf86e50e7238b22c4c5890ad943be74c8620920b241487550ed8c1e16bc31a45758aea1dfa875c499118143a601a82d721cf12943004e11918238442554fcd9f9a0dba3a9c0e51d911d063a08752a1cb17b431750e384520e4a870c66d095d437e160827ca1bb3eb470b8e96a1b70af413e50d98b12150a86bc05b08b141468288dc4a1ab0f4c0f88546a1a71e0474d50d18b5e401a867c3d308b143360f38546a1971bdc6e150c983ce1522863c1e70a85205640a85a1104143162c58570a1870afc13e4ea39d4618da716ce2d095934fe06f8d3e84870a141214e398c2238e2790c1e91e413dae0c88f6a9c8306447204d7181be35c2342c0830d093f560728fd4a01b01948064ff581be3fd27c8c1971f213e0e2368f829cdf06547374e4d88c639323c8c0dd0f21426604590989ef703d47bd5069808641a2839c06520e533160c98cc49817139c605500b807a402a797c0d91e5d430614c90049ebb03647ae4edf828a3b7a3c4c0e30f111e0e07087828ef711943bd477980ce1de285bc4e9216d41c60209070a08b13ac8224fef854a3fba85fc3491c3d23ee27488fa9f8b0c147e2476d81a61db2700c32b1c0142a616790a884db0a7c1364dd1853a374285ec05303e942ee8598866a173155c32c50b782ba138a85ac4e10bfe0c9a859c085010e3eb2858c483215f0a8406750ad890e1432855c3550c9542a619683208d1f1a3c00180111f0d3d3630b8f4ca14f037432c50a5859e0cb419150a3873e0f7236ac2590da919667cb8658a143120c323850898c706ec631509f8a063ed284ec2b703e9426e2c0857f149d1dde01c8776a13301a40738de8a12f06d414781fc8a4b149401a509586c60d841958326a127012c29b83c2a12311ec26e8508a11f149c2148596a11b06f4105508b849a09d2844c65307293ace75981568cbb0214082818f0cb935062ab8d40a10f13ac0c250858e16107a841c5f10bda132a840c499095541fe74687ac8ce319c431a50798cd6188218bc22f20f109b618b826ca0fb062407087188e0f1d64383507b832e04e2360c2630506399483d83650d061b0480582db060d41ee1318092a0f308842a15077828a00ec0c48072a0eb139c22a5073810e06ec32d507181aa0252837c551050603847d183e10022005c6ab506d80de01b430c8572a0d70bec3b7506984c6025a833c71720cb1c8c20f4f5f87163d7a831c1b503f94186037806b0bf617d4265505f8b5e0d24803505d8bfe17e4265505b81ba0a0c3ad87190ce6001403a505983761e32361c2890d85415e48482ad11211e3e3c78e9aa0ab009400d8605025d414e28d8546a0a31dfc3728e14a09f1c6c7388def1ce6003409c4e9f8c0a3a7a365c28f0d9515d637282e28ae315d42fa85709a3f02fc0d84cd199a2050c68f504d80220f826bdcd7b04b6361a825c141191941263048634a08f10ac2cb5045814e1162821c2fb06d541061bc81b0a07f06d46ab503b86620d7a20ec3a50839403e0c7900ea06b1fcc41281d111dd1ebe3d78620a06302fc0d88bea9f2f005c0038f969e3b0cc478e502b8b42235a5f5c06b00d22faa814c6730e2a0f6280ecf9b01293e2609284ae99133aec33981fb0eb532061cf8f8897e33b041584beb990232245f5806b00d204fc5f84c8980d632040348bf8990332240a1814519013226644814119553f26102869f027534960a18d249f430cdc0d84f6586d2) (ReplayFast.packedGroup 6 0x6c43d48307034a347246fc0e506dd23762c688d99086168442748af8e6e22bc05f81b1004a006c183812f17d5235e66b8d25182d22be45787370f6238dc1a487aa919f185c3e248af8c2e181c3dc8737115d23161988322917711b40da8e6a915f224c89787c4910b10642cb48378dee20da430c8bb0b4222c2420c42b1f39041e08380ff095920de165830e9043213c24388369037163440a48138b4223ba3fec14d1d191f9e2d385a311d11cde30b86190c0e12dc3f3855591fe209442982c90f72244445f806f00da009400d87c1025e04943fe855511f6234a2aac12509e245bc24c8c97193e155439b47fd90a62444064806f00da21d41b18df7069a1b8c64a8c9d1b8e155c80347e7896e185c30c86070bf21ee43f3880b1052206c30f83370ffa23ec40784f111c91ff630f877d1b8e20a43fc87fd069a434441047e78fce20ec89187aa8fcf181c30f877f0dee1b9430c88130fce2104467877f0e7222ec8b787be908312dc30b88fb09d23ed40a6886f1bee3a3446181250f89204e30f877f0dca22dc8c287bc8fcf0b2430387b90c3e1df46e384b70c2e15fc3f388c30b5e43b462a84f110c223ec45647e78f72185c303861f0efe1b9416f81250c0e187c3be8dc70bee1f1487685a10b4613c43dd87b31f821eda3dcc8130fce17e43f382c70bfe1ee444288df11ba479c46c857f0c1618743be8dc70efe01bc03588af099613b487688e11136231424c8e3b0eea047428a8fc511ad1f9e3dc888511ba38f481547b991be23748f388d90afe182c30e877d1b8e1f9c420836520be2384457889b118a126446f88dd23ce23642bf860b0c3a1dfc39c84ad0f720474818489b8c2e01bc03584a123d11f9e42088df23ce236446e857f0c160c1430e88850efa371c3f3861720be23823f3c8df11ba479c46c857f0c1618743be8dc70efe1d0c39c8305110a01bc03588af0fce47ac26584ed21da238428188c50932420471d84d3077204740a6833b228a0bcc27585fd0a8e226c1de88d6a3d70c1444288df0fce479c46c860b0bfe12844628e3b023a0cec1794813915e204c46f91230f7147a628184ca8fcf0d943f38306a3cf162c836c52120d91f9e0f581e311ae16a43f351e5828204fc60151e38596199a8f0cc090aae304a796c03d202a3cb27eecfdd00ed477e166834105fd3ebe1978faea3bb3eec126912a9ae3117c6b84fd5850e3f527c3c13f1f0d451e329914694c313b453051a7814e469a8cfc4e9233d422e197908aa0d3035c83450b589d242d28dbc32d236d1b0606986c0991301946444e5980c639627e5c3371f95413e031904e9cd7155c7358d409f0f06246da4005828635c46f78771002a00147c34fcd9f9a37da15cc2c10572033a7dfc3391f7d173630a85cd0c95476e2a091290791476619c862ea3af03dc74551d5853640128e9c357019d451e19591468f9314643e451d189e2387a86fc09b21bd473e02a805902f515de2cc8dd10aed4526046808b22914736045809108ad107623384cf0839472e2fb85f90235472607380a88487035c121450189d214025f7c145027e2fba8e3c5670c01140628080ce8a3f147c0ef8542a38b06140c0810b1fe12a2e02c812e945f28bc5455151806a05648a841f389460eda0f0c1f303c1470e12c8368a1cf186487351c1a35e06c28dfc08d011e0c9a8dec6270309452605e9148a36702448d9495386920d144a950b582b642d28ddc6b109c546e614a829b0b313cbe0228f2ea36f0b3c17851b3875200d26dac0ff027129862338db487670ecc21a4a338c72387c51941e186760782517ca61068228ba8d5c34506d5408630490211c5507860f0905b2365281e8d58a06a36b0a5c2b751b382560bc28d8c03b00e946be060835ea35b04ac01a505b85a20b4c01a4edd80aa3b726e5c6091b9519c630486709477019482d4a0794760d345034ea3814e1f7a188c3451d460c42519c60f144d27ee87c89fb0c6d1a3e033868e93ff28cc1a689fea3570d244fdc34513f546a6086810f0c01469e2758456a34713a426f50cd91aa3a6a720c1bb1c8142d625484e08aab15543334587867a146c12685990b0e43340ae84e9216a3c0419250cda19a093489cc33d014e079c13d45878a3609342cc859d08fa02448d191390bf2469c8668603049a146c2ce859908fa468c89c85f9012213ac86a88a1085237cc8a685871bc5469e8d1833d02ba13a485a83251bd23ccc2c3c5871aed4336126851b0b3a166423e90cd086946961a980cea273024419e8df5064205741a980cf005210d489c837f1141468e19e809b058209e28c9c02b23254686304860d1459279e2be858113cd467e0ae84e4a33b073c11a519b887234fa8ccd1590c35465e14c8360a32b0d241b45193803a04bc8a55191936a07444f5514386b2450c1905189a31212b28c7c4090471149630c86010a461492296c60d0a5946360ae832291cb12643bf877d0e86371c47284d2a317076c0f48034a313047418282f0a30f3a8424545eb8a0e1922296c2c90cce17ac296877d05ba14dc30d4e2f8c1a38ba89dd13b019d46161649183824a0b7a8c0c14d02fd3c8e02b8f22a20312448804f0380de3c0a0b5c16b0c5d45fe0bf818122fb0144097517b859240f26e5cdcb0c3d45e61508f4ca2ef128c885454583d615128bac0550305)) (q (ReplayFast.packedGroup 6 0xa1c07290b9184a4ab4957c20f18554ab661492ad18720a1c0728c23007a01dc3398f838e423e0a956c28701ca42e461292ab843a30aa954c2a70c8e39ba953c13d254b0444951cc1f03264a8625c8c36a53f3e1460f529d9a8230c294dc23318554a6647385d50bae30d461482990ee528d62ab839f08da0f82514c33d013606124bec95312fa16a44fb4a039406296c1a08a2893ef288c53f834114a925f62d4896592ca28041a68a3492cb0d241a289f492c7280c1a4834513ed255625d84b10c01254e4a9895512ca0d344be495392a6258c1a08974945f423411f4a07940e28ba73ec0db1cf94a5e2d38988a52b1324300529389d61162948c4eb08a133466688c109a7b037c69e91e8a51f0e7c7eb528d97c62f542ab8b9aa517016c1ea525180aa180c1d49250a3d310e48f44e878c060084743528985221a2a5cacb950a9e15445eb4b95973a15345ca4ea19d4212328ddc719209e005600a83d89a5732d46958d169cdf17f42c890948f4312643d084d094e705047374a498a1246ec0674a178856166a47eca1714920d0453948e78f9e239a476c1eb21b1239e43988f311fa23b42bf88e691fb23f44794e0f9b8a383c6e150258116023c81248fd8afa160447e5287818a0d8c81351bb818e024404691ba9a3b1894313914884ef207413b490d8bf217f42b648f3921a16843e788f2999f34740a18cce9af7031405e82c498df35ec6375285843615ca941cc230a6e30ba940c873018a031c2e78091011e166a93fc6b50e52108a93ec091011e1672813c08b011e49ec3e18335204d49ee047808d1dc13eae19a8faaa4f3023c046802d1dc30cac192481d811e0234196881c8ef31de47708cc4a44f185429092269e8f031c0628f46a4ef3d1c2cd513b806600c416c4df5867a44ea0afc51b0062093416b8fbb1e6e37d423e815f086949d619c81e304e949ce1538598a4e311f479252378c0a27ac91b8ac2a4df13b47dc526d884a165a935c57d1275277e4f389df0afe2782934c0ff20f5499e302883b0f5604943fc526581be03745d852639dae15ba73ac60d1cea445289dc2b92275498603c8ee32055497e2d0893ea4bb1684490525b836a496614181fea4af2c5c92ac2291611494e7718078953f169c2d08a9ea4a311341ea501d81b240ac21e901ca2eb18a4301862b07521a1c1ea84dd22e9493e0ca8db4a49b03d413e524b81be3ad2924c43d1a7d491e2f9862b018a46fc1ad52458c064902921c57f1269490655d8ac30af62b0291fc5a115c948ee301923b247b15fc2c08ab6a477180c91ccab90afa2afa91bc125127d02ee07280baa46b14842cc52339ad2336417d8d94a46314842e085989c5b0d046e18369048238b2917d1a9006948b62909228a4570fac886522987d61704886c58b2219489e2e0856ca3ab120c8ea50b7885642da912c307046d488e30a85c10add488606e80e101ca300290fc18f030e2fb20d6c50b0359346e06f80db1a3539961b382851cc931fe63f8ebaa09313c482450718082035404985ab20e134e61d0841f1a720f0a8e4c04d239148761a682cd0619486e22580511171486604782a123ad485e315862902fd48566c785511ab93a061418a858aa247d251bc551051e3a02501ca85146e0d3450150b988da42e2909c0d300ed1c066e183410e01484632991d30c993cd679a85cea41f00e4049520d820a04e2905c10502a9482619b81808397072c12a5207899a11ec34352058312050c0395203874a133c2114ec18396382a63fcec1055d2fbe1d2846507c10c3e166830e97d331fc5f78be881770a1c05d46d1836e096436846cf9852308c3678c26a40300cc01882d9075547fe09f8c2aa3fb358417d8d8ea3f71c4c34451f9809e04ba8fbc0ef036147d67d183e100221e3600b878ca3e716942dc51f188de118c28645bf88de16fa181c06300ca0c0a8f7c0dd17e201da8f6c2a52119261602d8e8703e9148e29189431312261c2bf89850af216044c1851912ae150c8f5c1cf1d3147a622e848ca33b016c0fa45238a4626223e4c32d05e5148e29189850afe261a291c5790f92260c2c0898687db148c1f68572a30b11ec21a516b8b5e15fc62a50d98a36436289bc43309bd44be02d91b291b7112c46d50c78aae153c6ce50a78506429a862c331064617cc6774e5f811a03dc72f4f7982ee3de2763c0611d8d41fe07282b1091a1cd43704eeb81e601a4775502b88ca401e1d283d89f830e041ba862e9f3b065c09d4c7f828a050c63f4efd8b1a3ec2748c58d0a36431a735c51b0b3120de41b8702982f183460b8e909a4b01b40348cd7881208ea64fc33f22d5327677e9154992f034c7cc4c958a8e1eea470c7a50b4a1efa467c67900e922be037806d218921be2908fba8e6f118c0d38ec88aab1cdc25b86070c32185c2aa47378e6e21bc3d888030c0e20c418382c9226e40c2437c8af0f7221bc47087b709e2233a470c6070f72238430f87870e121cdc0368069034a0dbc1548307206204748ce857490df13a430387b90c3e1dfc37b88af09da17dc270814d10de06943d585f70c2e3edc83f87c490df21bc4574c17839e08e2437c6070f72187c3c3870906de1e143ac85110bbe181c30f87870e120dac27685f71f6e213c1a0886e91c31cdc4708617105123863fc87b9019202fc318834906c2) (ReplayFast.packedGroup 6 0x3b6461b846b08ce30c461991c78b1e4a5276ccb1b098a30c48e3846518651b262df876b0222307c0c8856b184a019404282c10d223b6461b86c908be131461846c9822604542df8111183e064404282c10ad63094032876b0d22116c76c8c370d922c6c96d8c3108ca30cc8e3854b0d864c428e3c5cf0b1e190c3004ed988c211ac97b476b804a00ac06892ff019e11dc61a45bf8222307c0c8856b184a0b0407e8025005630ec76c80d125fe033c61a847308ea30c461b85570c66471c3b585bea38f4bfc61a8475186e11c461984cf1caa055276ccc3b0222307c0c8856b184a019404282c10d6a39cc73884bd1862155c3c6c78d07c11ad6089811108de11b461b8dff186115ae08a8113005e2c6c10586b51862158e2b1856b0c011ad658d8115022600bc10584211876152c0888c1f0582471c35a846d25fe30d42388475186630dc1d284cf1db11ad696286b517c9471e58d8115022600bc10584211876009401580cf238e2f9410b80f31869471e0158025019e034408a8113005e082c0888c1f05821ad658d8421187611b42a58085254e1982160c02f163609fc16086b51876082c8e38c1d0226045421051c7805609fc01286b5187600bc160820b0b86033c2a591c7186202e405a80fd264a01fc5f2813902860f7c6158c210e3e083c33e92cd18454c9613f802f0582082c2a591c7186202e435193238e3e0f7a974cc351fee03cc6108be5028601ea8e3c2c11ff61ad461d4ffb805e3fba35ac6b505813bbe012802b01e63bba35ac28725e915866628c32884315848e342c1984a0a24613828f185a0b0418e80310056009400f914d052230ec0178b1b0b22108461b84a521d2131c08d4421984a0a2461382911876164c619828f185a0b0418e8c1f0612009476d8c35017203f42678cc50d6a1ca42118421074a3fec93fc3f318610b066128283185200ac13f927f051e30b401280cf0512309c0178e0b05820d6a93fcc25051e30b413f92e906c60a4461d847d1866120461883a5090630dc1448c27051e30b405c80fd06120c7460f84cf24fe3312974c2910b8e30ea76dc291187611dc76d4de5831a379237fc54f052207fc36687350dfe4ba2990c46308da11a461a8c31186602443b9531f8a9615a41ed8c30a63b118c1498e72a63715441198c38a6330a6c74540798d9a394438f867307c2002403c504fa09e0f6298bce4918c54c562ed8788a5ff037c07192fea6270ffc5f253118b26309a987c48b20ca1cb2986c08701124c0c613530b846647fa84bc2fb212d4c2694d8be4a60f103c61c4a3785f6154451b801704014a261489288a60b14842c9856ea607164c619530181c2037497fcc211e0a2f92977c28725dd4bf606e807aa5f70fe461852f988da118c97bd2db18614bd69788c28a5e74aac61c4c7f97ca30b41b3828501b64abc611803d18fe09646138dcf1b8230c42a585931f3230ca978c21518554bbe2eb82b2a5db00fc975c3f3185d081603788e7019e3f8c13f82a30532309c6128c29037608140ff86cd0dfe3ce2974c29108b611fc23984790b7a30dc61a8c3301be4ac427b848ea5cf037c763508d817202b413f83a525ce152c8468c23007a40a403b52e7815a3e6401e92d8a5cb03d47a8528388ba0e8420f4401880230e210fcc2f073e4a0a10bc217043e30a43b48c389e0b3c14962c21b18553c1678283ff18613c3e07285e123d13c16612929b187215442058c2f073e3c3c61b846b07c21c7472486c3184e4b14615822d1e0a30a2962d29b187210441ff8c35258a30c27e4c22f18553c16150808f01de01a490c8c3525a2033a102c8e70aa2153c6188f051875004e25a8c36801b065403182fb001a39cc73d8e8300260812006c00d001e3f226fcc5d901ca09fc151829f184a309c95a8c230d8637e495f4d57810e06ec6ab4cb984fe0a5c14c8c25185a06ec17d82050d3e32e23a9c5d90ea54b8e7998c3aa5c30ddc78052df82863bc609e8c1c9d4f0a0412c8c7f1de23a9a96ec7151b9e3704618854b07bd37962308de4a5b70fe461a4f539ea630aa96ccc2b041e308a96bd2b318454b5603480f1019d4b4e0c582850eb50a2e043828b1ce53b6e141828918523b6c6134e4b9c9601ea7edc3ab1fb53c3e03480ef081630bc1ff8411186230d41cf845f082a30e447392c50906033c13f82a1054a309c7878c24a5a30a0c072848308fa30dc619808908be019c9688e711ce64a7e0cb8193253e3072968c3a5082a0f842a88c38a59f30a4072803d00ee19cc38a92ad187611f48158c32a59b03bc7fb8be5259700f49634eeb88d63bac61b52c986120d8a963c0df00ed447e88f83e0a58b102c617839f18761da42ea8c2904464a0a961cc29045a30aa960c0e50bc2123a95fc25905614a0e2a692831fae447e88f8582a0b3021c82c52bd984e3f4c60f52b5a5724ad295dc0171a814ae607292b7852242e2775c46508be30cc61a80911dd53e0e2eb854f05064adc0078f82a56f0a0c03286930e9e16e2944c54f10aa4a2295acbe52567089c61548558006003c42a52b18112117434551f396363ccc6168191032a307c60e84dd02223734677863d21213e0e2dc8f419e8207fa3b4c5d9050e03947c182b10a9a117c958876923e54ac62ec828701ca3e0c158854d0ec216a42c14f83850e3e0c36c52ad9852)))) (q (q (q (ReplayFast.packedGroup 6 0x2f940a18c7e82730ca409b814d0af2046c152876b0a960ca460e818f010a04dc61882c11856086c3308be48237472c486856d0bf6046a09bc329183a018c1608b1b026e15ac2a581390abe30942b4855d187630e42b18c1f010a063c34586930dbe1d3c3c68c2d25e230a42eb92ef069216f23c6c329183a018c09c8b1b0ad6157c6128563183e063c16080850d161a4c3a7855d187215a461d854b253216e2345c56b0abe309410480250056034497f80cf08e630d22b1c1170232158a2afc55f17ca15ac2a581370652307417d868b185a30ac0558189031e04d46108c1f06f23f4c6138e4b0d851a2e0158329183a04dc17d8c2d058215ac2a581390abe2f942b28c2b0d1630a41bb8773186a4bfc82c878d184d1a2e2af8be5027215ac2a582c126022154345478d9fa6307c042868a8acb0a6414f8c29184e4c0482c455f826e0ca460e878d0e5215ac09c8329183a3c146108189119e3bbc61a92ff0a962c6c615822d044e08cc6148c23187240fc7c180851876307c2b2855f1c25233e2a5829904120a7c6148c25184e4c046ab478d985a0bec394d2c5184904e6989856b026e0ca460e8031003e0094015802f163604e40a192f91856308461d8fef0aca157c61282fb185a0a9c1bc90e906b504e609c80af00f504e605b8329183a03f4339869902711c9e1948c1d004a00ac393456b8ad64b6a393cf4901f230b476b82fb184915ae2b580128d8b176497146b5807e4bfc69e848d186610dc633456ba5fe0ca460e819708c24c4c1948c1d058203f42b581390d8a1c622b5c4a5026e0ca460e82c102860fcc6158c21185e00fc3198c2505f615ac6168c3b1d8e0de47f682a7010e0d6c08d831d184d18ce1608dc1184e021c763456b87fe2f9494483fd187104de1948c1d00c60b0409b845b08fe11e42398481186e30cc61a8c3b032e022497f86950e6a0fcc1fe8c2f187217548f441378ad637bc33c83ff17ca1ad4612813718520fcc7c78c2e826f04dc14b93210c651ad61ff8be50ad637bc33c86a11c920b0436886b5185202bc09b46b585821ad403b46d19f1a1ad600381fc8ad70ca460e86b50652307407e813a826f0ca460e8063058203f409b8299052a30b46138195010e15ac73992ff25b51b2634f8c62826f0ca460e82c101fa009401580cf25aa034407a8be51842050c0c481371cb21b166f78003119d1ad60cb80128d234bc461246339ff630ea2b5c69d0275108e3578e830376100617d81fc86530b0407e8b1b0222044c08a8c1f010a108c952832918760a6c15382a1054a30a46168c27184a4c041858065080230c42628c37238e30cc66284670e4d1006211832918760a9461284010542309c0dd82c101820a6c61481ff0aa230e41538c2d1856044460f830b260208a461186d106ca0d9c0d88c208803108c1948c3b054a30940888c1f054e30b41508c27061606ec1608f6c8653108c2008c29052a0a5c6138c250ad61b14194854b0d850ca62b586c5084610046148297184a0a5461381bb253a108c2008c29052e309403292a50222307c04282c10ad61ad434692ff186a0a646168295184e0c2c08983290b5a37fc7d283fb186e30e4319854f14b515ae0888c1f084610046148299185a0a54613830b052e30940dd82c11ecd10062638401184a15ac5f280610222307c21182a3185a0a74613930101fa11b47b5456b8222307c2118401184a0a8c616829d184e0c2c6168f0518420d9c98086d10422308a200d301254a044460f8085097230dc237856b17ca1b2461886910a9e1002348d3010d211b2698085570d2340fc96b456ba54a01940888c1f010a0b047398e710d2639242b58c310aae16fe79d8d408ad74a940888c1f010a0b047639289007e30e41fa8c2e8847108c263c4bd1861108e2638c3b0056009421180cf01a215ac6128111183e0214160855708da16fc61081871f461e322dfc0d109933c1485c8be4898f16fc21185cf163604440898115098e30b42648c330b7e3ddc3488c308993163c2c984c90c011a4601580250846033c06884c7185a15ac6128111183e0b0407e84652542019404281930d2239541b18309198916fe01580250846033c06884c7185a15ac61280650222307c042811502260b0458d86310c8a191c3008c370326163c6198467099e1a443a684fe8993191484a44238846131c616811125fe30d42648be501ba036c6148c2106fa39a2264cf0502f5108e953845b0ad630940328111183e021416086931ce61a547248e710e52132461d842308f230c42ab92bb08b60f82211c111183e0214160845b0ad6309403286950e5213246198c3b08b6021416080650d2a1ca47398e710846133c61b847f202230c2211c45b08460e941d092eb1861132622d8481090611f46188c37240630ca263c56b184a01940888c1f010a0b040c885bf0ed6131c22d8481090611f434a8c31186e30cc3949202898f16fc0888c1f0ad6309408a81131636131c2a586c90992309a364c2c103763dba264c5910c321802263c5bf09921dac0888c1f0ad6309408981151db2019458d84c70c02164472044c98b7e1dac0888c1f010a0b040c8856b184a019408981151db21a5439486c91caa03f458d8c37252a30cc2678cc50616309c2c8860108460e942648c30a52b307c03285931c8339046134ed99636) (ReplayFast.packedGroup 6 0x30d47fb8ef501e630846148be5028641f210bc00d027230dc09d8c3b261a158410b8c25026e30c41948c1d058203f42238c21031200148fa871917ca4c6c8ff4447801a04ec61d930d027230dc2b08217184a04dc6188329183a018c160802500563c148ea8be518523b54223871d0e3e392433e86d1026a01ea223c1371862085c612802b004a04ec61d8139186e47546148f0517ca429c2a58329183a0b04031800d0ac24c3476a84830236307c018902b186613748f984348277003409c8c37026e30c410b8c250aae15841948c1d058247d40c484c91841003610b8c25026e30c41948c1d0582158c09d85651876155c0068c2d05320a7c6148c271bf21b0c61a86cd0e3e404c51a8c33088e30ba09dc0cd042e309409c8c37026e30c41948c1d01fa02ac97f9301186a30a4393829b052a04ec61d8c270d42155c98b4565842e30941948c1d058203f415382a1185a309c0ca82fb1dc9158e10b8c25027230dc08d8c1f0652307416080fd09ba30cc04485630aca30ec1538c2d032a3b4a2b2c11b183e04e461b84dd1866133410b8c25026e30c42ab90188ac7033409c8c370652307407e80ab25fe4c0461a8c290e4e04ec34d87230ac510869848c38842f085c14e8c27010e0b0414b8c2926020ca460e8063054630b40ca8e730d3a03f42108c210e321dc48ff821b17c9158e08d8c1f026e30c426684dd0ef630ca210cf0517ca085c14b82a3054a30ec0608139186e046c60f813718624ab40ad81b1186a3d346ee42178236307c08c8117005e2c6c2108563042e2f9409b8c3125e24ab2210cc3b0842082a10bc137042e30c22b1c139186e15841948c1d004a00ac61a8f9308ea3084067818901e62f940a1813718620b043474561804a00ac06892ff019e11d461a41579fa63e9c3298c48827304e46128329183a065c09b8c3105824bc46148c2b2602086c1078be5184600f403b867d0c663b1c38f854b209904e60ab8c29026e30c42b08c3b0aae16fc1948c1d0aca158c09c82fb1ea630b22dfc329183a03f414a8299184e30b417d86c91f39159608d8159183d158e09b8c310ac230ec2ab8329183a065c16091f48ac3055c6148329183a065c08d8c1f058203f414d876b261a39ec2b082fb184230b41be815906b515860ab8c2905361dac1948c1d032e0b0407e8719028647fc1168be482af0ca460e8197026e30c416080fd2602055c5f28f05184241bc61c856118764c3498587188ac34c041948c1d032e04dc61882c10847155c8fa4157a6020ca460e8197026e30c416091f50aae154461d8c39261a0ca460e82c1032e30ac08d8c1f022e03f438c8e7b02860bec6108c2d06f20c1c153835b04521f2208dc11b0aca30ec1948c1d010a04dc61882c1004a00ac14d876b02ae033c96a80f501f22f946108c350286117c8074247a5c230b20abc56518760ca460e818f010a04dc61880630582116c23e869518661c7c803411b8aca30ec1948c1d031e021409b8c3100c60b0461493010b7e1a5438f811b08fa401c619411b98524c041948c1d031e0b0404280630b7e1a543a8868d1cb6046c612842318560bec61681570aca30ec0a691cb0062007c012802b1636198461b8561184e158c08d8c2503760ca460e85651876063c1608031163618c431f84ff09fa13342678c33086a091c184835b06f20dc4610862f0a16112461a45618652307458d814d2396159461d8c2902ae108c08d8c2505f630b43308c372602063c160808500c616fc34a87510d1a1ab407e85610c6213fc26793028ac30d8c2c983090ac1198601580250062007c0178647255243a41b145bf8652307408d8c2508460bec6168c2902ae159461d814d026e30c4018801f004a00ac2358465186e30cc32385930ac70d8c8a69094884730a40ab811b184a04dc6188329183a0094015842308b6117c77580cf1fee2f943b78c20884730a49808329183a063c04282c101fa39ea185cf33186d055e98085651876046c6128329183a063c09b8c31058203f415382a1185a309c18584230ac6055c23584cd186e17247444565823630941948c1d031e04dc61882c10aae11b42df866318524c0433082fb0aca30b2331c5bf026e30c408d8c250aae0ca460e82951972309a2dfc1371862046c61285570652307407e8025005616fc06892ff260204e40678c3518520bec23a8471185a30ac61b8c3306ee3c5c3bc45bf826e30c4236811b184a155c1948c1d031e021403182c10d261a54724871f0b7d198609b8c3108da0ca460e818f0582021408d8c250aae395a09cc13718620ca460e80fd004a00ac06892ff019e30d423a8471186e3e44619411b805e046c09c9301185215ae14b820a8273046c2b58329183a063c042813718620b0409c8c3b1856087410d8c3917ca15343304139823600bc09c456b826e30c4017846d187604e6152820a82370534194813702724aac08d41398cc630d40a68139054615ac1948c1d031e03f4012802b08ee475c0678c2125d203cc3398be50d323b12331c14d02720a8c2b5854b065230740c78085026e30c403182c108be4c8c34a456b826e0ca4980876b1852086408d413982724bca2b1c329183a02140c780fd0582018c3314139829a04dc6188329183a0094015857902360a9409c845b08be033c61a8ff701f203cc6108c290abf)) (q (ReplayFast.packedGroup 6 0xca209dc21f17ca00fc09d4247985a081460e80b7017e003404380890006003c6138c33048e308c0df912f185e04ec3398e5108024abc612413b816e034410f8be5001a11cc03a8ff70275091e1548205183a30b40ca80b701a2087c5f281cf07ae30847fb8407184a0bec1238239081230ba203c0b7185a0f5c6108ff7043e2f940438c270022000c0688dc10a9630ac10e8c390bc201dc339867b0e2a1c8436f8763263e0acc2c28c3b0b7a441442843d7843e2f940018205183a050c7c04329843e2f94185c329016d091e01f84731d8e19cc0078e5103f9085e28584fc827302dc068821f17ca01848fa83d7027230d2102c00d027904e676a8003258d02de05b8c31080e04e423f929f186d04e62038421186a02dc618806f042e309409c821f17ca091c60e8195031e065c0c48c2d183e30dc6108fe3011a37a46138c3b0bb208141f78f0b0f21081605b8c310272085c6128407048e30740ca8c2d0616063c60f808d00de065c61b8de91876081461c8421186a17647f18c2705064c04263867b0dbe4afc61582291845131e10f8be502724c0403d4407884230d418580b7186201bc09c8217184a0a0c10f8be5260200342af8c27098e30bc01f84731d8e19cc044800f1ca230cc0fe84791fc6101c61644c78abe309c047830b016e30c40378139042e3094141821f17ca4c0403084c71ce602246198479019e0a8461d85610a9621522b0c0b71862085c61283f50c76153c61c455f861604e410b8c250506087c5f2930100c2021c73984c7843e2f942108c351cfe11cc61780b724fd11ce01f92c6884706246104421816e4bea185c0b718620c2c61b846125b50c2e05b84b51861091e26380b7848e02dc18543ef801a04d47784247848e30d410f8be502724c0410b8c25050619641ebc551260d0c2e09c8217184a0a0c980830b187611b4211430b848e30d409c8217184a0a0c10f8be5260e15447238c330b26309c3618e510ce63e3c2018c2e848f0f5c09c8217184a0a0c10f8be526024ae4210845f187619642a583ef184e023c15080cf00d630741858247088d0c2e0ca830b18590fbe10b8c25043e2f9409c828308be4c0432c854b257230ec1eb842107de30b41538473061630747a8808d25450c2e0cb830a88e7085c612808708be087c5f2813905064c04223c0611da90fbe10b8c25010e117c10f8be502720a0c98080611daa06549538c1c842f085c14e8c27054a30ec09c9301255630e42eb92af1cda308a10bc06d042e30d47308c33088e0fbc6184447842e30d40368473019e239c1fd8c3887df085c61a806d07de30dc23a80cf11ce4c1a1f7c217186a01b49838139043e2f9447380cf08ee30ec2a68287253e391a10bc06d02720aa49558c3911ce033c2238c39042e0fbc618421782721da42e18c3a827330a409c821682774b7c61041398d2204e4473854f0aa230ec618829b1e0504e610f8be5027601b40378139184a30c46158221184606d401e80770ce61c5472881ff01720f7a26bc03d1d5504ee34884d71876087c5f282910abe3974613813b0d8639443398561186211b432c4561843e2f9497680768abf0a44473821f17ca033422d855f0cb230c43b9847f08f230d461b8c330baa4ac437f8193033206ec60f8c2d184e0c7480181b51845157e10f813a89af239c10f8be502360a6c61a80cf25fe116c240847d090630c46198c371d960224738871f0cfa3e6401e8c23041a30942e3821f17ca0034806807b185a4b7c1b0837d1841087e96192b3253630e42af8c3b11ce01a426b8c3501e6087c23980cf18461ca494d8c390bae09fc9808f051842153c0da81ff1bf63a0c12c86dd184e1e0c14f8c2c8abf4a6c61c88e700d2135c61a80f3043e11cc067930105523c1461082a1054e30b41b392b30d9d101e17d8ef0843f135c61a80f3253630e44738f05184201a4618855f043e30ec23b80cf054a0a841538c25184e30b43618e830dba1b5496b421f9862135c61a929b1872175c9598407043d157e079929b1872239c03485510a9a309461d82a51d15135e394929b1872157c60e84d7098e0a0c22f855125821cbc7388e831e79157e1419301253630e47828c2103120ffc618845f1509135e7828c210a164a82264c45f1e1110866188c2509ae308c2648c3b25721da421044d78506019c97f845b256a30ec23e8483186630dc04483a5253e39cc73883d889930aa496892cf17c9111e61485e12602082c0de81c5184639b4613432981a201da160cc390ab630ea123c593011230ca10bcfc9187104ee5f2813981b630849808c291ee630aa08dc0f9263104666108be50286046c08c8c291856091c05780b700da04de3658c24823704dc08d829b1dd904de04888e7186630e423283fb1861046608c806d00de3094618906b08ca30b46198647212204da08dcc2117ca30a408d8c250abe30845f2811b184a116c3238139212230cc2328c310ad23c9209cc647023204de7f08c1f259204da08dc11920d630ac61686471e020d8c1bd830902363f8460f8137816e42842668eb30ee1046e58d90a109ae314a08cc2a5054e30948358c2c801b2c6c09b8c310236307c08b8119001a11b42358465187630dc619858f0c02190c848400d8236307c1948c1d058203f4012802b027230dc006813b18764c3424180cf042e) (ReplayFast.packedGroup 6 0x24b24b2c96513ed1a7e187830d184e1a7c3614c6b869a387a632c0f71c8913660f584d888030a3c2004c63866e437a121c1910485315e21c928298a7117c7a14c4981f23d6261dc521244530e628d913e986f48ec9224c3581ba346a619c03924250fb630c83ec91b711c446d4c3186624542519ce3314651976031865c985f0d5c8bc4c2d81ba3e62615c5970b3a12048574a2f945e08f2614c0571c51309e0c7920c984b096c907437386e60dfc3174c238a1a1344242841925213086305861e82db05b483a46f18de20bfa364c6530d9114762c6851c983f126441384d3023a460260ec2b7114130561e6858d21912f96152823c8f231e446e083209637333c6074a859a52336c0a18c1a94b710ac312859d0b3617ec31e84de94ab033c282c5050b8e43d251ac5010862033a497c5c11f150b6608982d8919f16742cb886b8542173a42ac25303991f266878cc1028630223c8c2a304151b26364864c8f1b386417f477b86aa1b248a04779869a25ca3b9c2cd0ee91dc6281876b89423ee23b4c45f09191d4602283c123f602523a7c2470bf621023a0c8d51c55158603385608d9f34dc6a582fb19751b3615386470d9a1b3c1b1815d21411ca62d08a548e4f168452947198b422bb237fc6191e69001622f80048da306240d546cf8302482481d46cd89d24282365c58d1bbd172e2e586488d93194c1ca839323aa192a362c2ed1fe11ad630a864c8d433c34326469188e210d2345d2c708be40a2028c18100a205fa332c05700a6060a331cf952055198608790fe8cb30c148db46338c0a416c30045bf8a1e1d0426845bd8b3a09ec2b2c47d0d65158e01982550542423a2b0d28f08da199206ac04501aa3fa40aa455f849a0cbc13d41ef825a07ba28ed1db225214741e4916289fb0ce482d82f289b321ac71e44c78b422b5a261c621028e1a9c3c241ef83de04ea260c331064111fe048806d054a4442211c09108f6033a0fec1fd18d6315c12c8c648843335464c81411829101e54c85a715950fbe2d185a1152d0f5e49f85a3125d0e661449058865318148ec430b81c2390a160d21d1d1a09141cc815484db09342ce42478856167210fc1e721b1081623081990eb507fe19b839683fb07f46ba825f1a9107f6131825b1a85071631291bc8387038c7b1417d80aa46ca09cc5cf08fa167208cc08b0662046209bc0db000904660519150816f10947c54013889a406a006c137184a4bc409b8c25043e2f9408c800d016e30a407d82870502004c61d8c2718624c1c6e0908d0af2159c6b78c32826f30ac006828f185a0a4461d80b7017e3b6c61a82831852081460e821f17ca0464610814301a204dc6118ebb0cfa1cd41178c3925c24c5461b4137801a0a0c1108c288233003405b80f518520a04613828718760a0c61280b902324b743394119816e03d4614800d0506309496692d8802700341408c27050e30ec1418dcf1849003605b800d023230c409b80131fed04de10f8137016e03ec006811925f504de00680b701f230d408c8c31002711840094119840a307405b821f08be11b42358c351fee30ec08c8c36801b04e46128137040a307405b80c1043e2f94006814318563084107837906b60c1c09dc2cf0f9100361028c1d0276108c05b813b084219cc7428205183a063c60f813702723094006824718520344060821f17ca070c613817d25b1070e0d78fd282fb06dc753413b826e04e4612800d048e30a405b80d1043e2f940308e3f006e00fc01e83d7185d003605b80c1001a2c6c0438089010a309c6198c1f038a0c747e88dcd09b228a47e0835a827304dc1028c1d043e2f9409d86790d7630ac09c836506f230840c48e7c8273087c5f28139184606d405b80d1018204dc09d86731ca207f40be8e85080e30a47538c2703fe081460e83291fa632240c78c1e82fb081460e8139184606d409d86731ca207f46158137016e034410f8be500c2050c1f78c210eb60de4194413b8272308c10f8be5007a0c2a09cc13b02fa19cc09c86cd0e3e087c5f280b7040a30740a18c211fee11cc61783f318623c9c9634139816e081460e821f17ca04ec0a18c211fee05f43398473185e070c0fe83ef027249fa0e1c21f17ca001c963417d826e087c5f28205183a04ec615814318420de405b80d100c22c6c72883290eb60fbc0c781971cc6307c61b8c2704da0c740b38f1f235d04ee05b80d1080e30a409d836502fa108209dc407185204dc1028c1d016e087c5f283290276065c0c48c3718423fdc210867d0e6a070c61892b91e0230ea0e1c0b7040a30740c48c211fee065c61b818f183e04dc05f80bd043e2f940068b1b0982070c61786b50bc2176416086c48387016c1d380350986070a210c0b701a2087c03d8be4827704ec05b4407826e30ac1bb82470653021c04292bc848f081460e80b701ea30840c4813b81a2087c5f280611e3104de1028c1d016e034410f8be5185a065409d8c2901ea30840a1813725ea04ee05b80d1043e2f940308205183a30b40ca82471ce63a0c3ad86730276309417d86d08277081460e8c2d032a087c5f28061016e0344123875b0ce604ec6178329006e00f41ebcc23037a02dc06080bf017a087c5f2800d0416152c01a91b3074e30cc7238c308653081460e8c2d032a087c5f28061016e0344123875b0ce6))) (q (q (ReplayFast.packedGroup 6 0x1ec406480bf00de01b403481d3117e04740928123023e209442981fb036207e40a08bff17ea154417d91e517f608a409d835a83f31e8c037806d00d601a402f8ca717da32c40fc8551196a08bc2c6840f081230d44778caf07763f720e9c1d30f621f040fdc1a50f71074e3dc81070f6202fc012801b036222fc0e985110eaa1d7439c8709104e234c44d8911235621d478e833102ba04bc1738c4a83a702fc0d8810700de01b40348025003607ec6898c8517ea1b140978d0105b600f4963868b0cea005c35f81d3068f16a40eb41fb8f461f0405f81b10f62041c037806b00d2009400d834717fe32c464686c5025e341c16d803d10a64b1c0fd813505f619d497386bf08c2402c132836c868f1e8c05f81b1020e01a4012845f0aae154441890550d8a214c0fd83470912342c601803d25cd122622f87a3017e06c4083806900be08bc2c688ef1212169c24488a91daa13d482b8bf6868f214c3e080bf0362041c3d880cb019201ac0148347026a32b465b8cb506c23c04767835b045e226c8308cef1952415c21a826c9063041c648822f0b1a08a464388ef20ae169c27a88a8902707ac0f187bb0b521e923edc1eb1df91f161a091c31b851e6648785a111e91c1e2bf88e28d1f204c48444f5867a2332279c3cd18710db6287870706d902ae0558074888f1f6c2d488b08343078c11a4107820e1ed408387c10f7206843d88107017e01bc036806b00d21e640d887ab195634846878bf90c1a371417d8e9d0f0e11ac0cb870914760db20d0c7b109e6041c0d381a10f521eac3068dc50efe1df439c8dc70dda13d408e91b70f5a317c22344f5820e1eac3d880c900de01a425688270bd21edc44d87c506c242fc87c84f50692380c60782910d1e363a279c10709e61ec23d9c5a1078513ce16d85550f721f0427984ed088e18343d544479c0e187c3bf877d0f0a1ce43a18dc70eb2111c3e2889b0f6e126484083b90882308c3d944f380de01ac26590610f56125c250860d05923a646e287b7039e1dfc3368775077214bc64a4447a17e1eaa083c107004a006c0979030820f1ec4064806b00d2347c43e8107088e230c41d83611061111e41d879f00d601a473c806d0f9237143c287870eb21c24440846b11361ee445681a509e632ac5fc851105f6037c223836c910337143c287591c4e1ee2083cd1f020e1ec443e8beb023a1ee43f78e268f3b0b3c8c6410789da21f468f8beb023a01ac0348e7900da1f240379061020e185c2658497095a1cf43c28dc50c4215e42a885731091041e0348d1f0f6201ac3dc81a517f221f45f5811d0fde144406f8cab032e39e4235806d0f9203241b08b1b051e0bec51b879d0c4239ec3bf8739020d111e141844690fb21f444081eb11dd22062d0890890fb347c3d880c900d601a46f6885306b621d41a08b1a90f701ac0348cd090b71834870483186922c6a401c06d00d648ca3d8c88d1062224c42d8891110e226c44087b90c421ec443e877f0f0a1ce43a18759104e45bc71090ad023a200c0a6887b067613ac8a248878afe222c30a888690b7224442d888b0b16216c4458831112601b461d488780de01b42bc85811ae6221a745d0470bf63ee242dc60b0afe18743bf87430e7220c4449889b110221f43d89081104e43ec3dc811d0092200c2d184ef067621ec27591450b42053469c8fa8906301bc035888d0f72224474584ed09e2220425084cb0c3220c4445916b11f6216a745c88d1122182430f877d1b8e19c487685ad115e222a742c253064d2a961268e25064a17cc2fe862f1d9e3eea0e5c601063e072a3bdc32b06aa453c3bd49ab935616ac5524e7d9c1616626d1d1d30d912a8656d85a715413686301913d21d1367621e876c826f368c6ce846b1b3a349c6d08cd9026e3062736c08d019d398e1ad90f506c5339e8dd8011209d136e26d847b076513062608dcc99c311b41ef4cdd99ce33742338ce099cf11ac2328ce69cbb12a42538034891f118c2ec848e9cb303d41be82c49973146c65c88ce9caf14a412585989cab37042cc4e4f865e093413c486586722192725cc531f363df2723c08f216139160428ed09c8302147274dfd850603746fe91ee97e303745f88f8e91ab235430d4e3d86560c826e4cdc51b9243e2719c069009e48ba6d2cda5218e35a2714c9ad0b4226d23a9c4630ea538765798af50af62bb270cc9b3136a15ec4d64e138bf6165a6ffc64b23aa19320bdc17b030a13a46e64dfb9be2309a6fcc03b01b6051403a4ddf810e0a047394ddd9e8600fc9294dcf9b9e2a9c2d589ac9b9f16a494b4d7588fa1a1a0e6c24b039920de0a688368c73183c27886389aaf2b342d08ad48f1b1e341b54d498b4229f26a1d037104d17961b790fd0e06179477b4d3d94822942695c39f0d1534a620c82411e6d327e53785a114e1195e3aa8703034a327c70e41d58cae1af40ea4c9f993e143a41bc83706d5317e1a082cd1b8a3fe4811877f0f0e04fc0c680ff1f0e1bdc384869d1b860c3c1b486b9010e0a0462f80e120fa13bc0d54d1b80da01ac42b890f122223d42c08d2a9553168c2d08aa899b7090491a4ccf9486169c5284a418b42168c5204cc58b4e29aa65cc5c51f1532660ec81e5006932261b587030e0a1b943c08fb298ff0d0418749f78b4227422a1c54707ea150a495c92b0b42) (ReplayFast.packedGroup 6 0xd1e1dd858d017608942bc80b9057a111c81a835f0c361dfc3728489102a02ec05c82bd05920d1a244c7f9108607443e5444780d601b405c80bb003600940978beb06fa1b3c46c43bb8036009409780bb01720af40368069004e08ec0e781f506da2fac1c78c9c86db1f043d48e990f550d3e05d822500da01ac0a4923284071f0410188030f55097605d80b9057a2382101c0b90f7e0c1403680690af2160411d81eb0f7508061cf88ba829307ac10081490e0e08062be858111f105260f588e88177080c429820100d201b411c81cf0f82052441280bb090a01bc03588bf024a0b84374873d0eb2209c46987b90aaa12848b9850c84070804034806d0472052405d8403090a032c05f87b9092a006c012812f004e080c12e851109da066c83085411e8a07d212ec50d04071d543ab87390f02187c2f1860d0ff21eac892883a8403103c05d41498176103c10040bb817605242048201817201b403483050479052605d80b904020c140a484d9088d0806101806900de105c2bc80bb06be186c3be8dc70f7202e41998201092e126412e8e0503360c1426c858b07360e44329833f14661e6212ec0b909da0c14302906103f2442c05c80c91f7a09742748fb71f6a0d8c0b1839084bb02e40a484d90fc216a446342018f7215e41af861b0efe1ce405c83330402194c1a7839b0336381427681f904ba12b21afc60d0c16162c424434f860a02e2100c7b90af202e41998201069e1dfc276873903f246221a7c0b904021dfc3c287390eb212b4287811d0336196405c80c906c60c141c8425d823a3ef2100c61b1d36080205dc20300de01a4012801b04ba1fe4306861f0efe1df43c287391b8e1d643d4880b025e1ee42aa80bb0772206c20b40bb8c1a1e6c05c836500de01ac034805f210212ac40784971136132c41484ed1c3e18d4287850d069e47c405d8be884bb09741af806d00d2237411c81e711b10d7e3e585a5109d0d1e1af836d11610976101860d0c3e1dfc372806f00da01a4014801b004e09741a3841704720f540e781f5014e3a5c1708e4f1d290d1e20488610c1a187c3bf86e505921f9c1a3904506be0db68c187ba86bf445c2d087f0868f22942d0889c84bb080c03680690b1a305a101c68f00de01b4034858d082e08e41e681e7115216ac3f942018c1a215a0fcc06f00d641720ebc4f1183d06860a1813f15f1052605c806d00d20af40d0411f917e420444d88d2820f073c77e40b9820e02e43d8811f23ce1ef430581490f5a187c3c387090efe1bdc18387ab0682370c1b4824104ba0aa493a87a48293041c0a4811d060e0cc405c82cf10260bca0a4c33101721ed408f91e70f7a182c30f877f0e72209c62287b70f52226c0ae82cf1895051e72886731f1902e60a380b90f62047c8f380bf0f7206c40d28149090a075c08e85110eae1fbc3c08c21116d075e0eb85110eae1e043108dc50aa221220ebc06f00d2412c5ff414982921ec43dc81a5017e06c40a380b9023e479c064806f00d2075c6008bff17fa117c2048c030aa222dc1ef871b0e9a212430681350cda0bec74e84ff11962fec276863111f60d7a0ebc1490f621ee40d280bf036202e4065806f028207e40eb86bd0d7e1c543558675186608046478d2f1a5a314481581691a6633b4359818f020a3c52100c10700de00949638009007a07ec64686c51a0d07ee22f83d883f302e40a087b10f72069405f81b1028e047c037806900be009400d82db025e32242f28c45191a323c0ca828f24421e7c79441d7817205043d887b9034a02fc0d88147020e00940fc81d7002e001c0da868b191e1b1468441d7828e1ee405f81b10f6206940a480b9028207e4083802503ae08043628c8f1916117c20481fb0aa23242100cd0908be07ec68285510812342a0fdc11f23ce080442d88b683af075c0a341f9820e01bc0128c8d0d8a341c0da81d7807a0d1c80541498f621ee40d280bf0362051c05c811f020e01bc03480250772105c2bc86210f0e1c240a48bff1a5e05042398c8d0ce639443628d07036a10041b541498f62047c034806f0772105c2bc86210f0e1c243c287590d4e1ee40d280bf0362051c05c81491802052c07f8c530e3637bc71390431f39052601f839f0f62047c034806f0772105c2bc86210f0a1d643dc81a50d1614420a3c0b90f6202fc037806d00d21ee40d881a51a262fd40a08c85028e34540a48d1103a700fc6954149817e06c4036806917ea01bc689811f020e00942048a8b1a2e1b1416d8d01007a4b2c7fa868b0cea15f400b86bf03ad051e05f81b100da01bc68987b9023e12142018d11028e19cc38a90a30c16228a0a3c0bf036201b42018d1100d22fd406580c918663e3c6268d0d092a236c8d382c48247133421a40b980da01ac05c80bf03a606c465340b98f6207ec0fc80af017205248f381230f62047c083836d0f0a1a9c0a3811d007601dc3398e510406386c18388690276078c0f587ed0b52238a1b6d1e7023e371442441f98292048c08f8107017e01bc03581d3036232c48538ca9044232940da81f91b8a08020fccead0f61074e0fd87b082931ec40fd80bf00d601a40d88bec82471ec40fd80bf00de01ac09181b11961048e08f860b0c3e1e143538147029200ec05f8551036201ac65a840f081232cc6958cae823f041c8f388ff0f82)) (q (ReplayFast.packedGroup 6 0x1fac810877f0efa049437b86ed0d3e457217fc34d059a18246e48dc5220e1dfc3be87871c72063437b86ed0e1211bc90e82ff1d4a03841cc434f89d60d3a3f3c5c30b8a033a3f0c5c319f611e47c547cb834a441a3e0c2b7057e033a3dfc6150b8219423dec507019d1e66329837d0f311eee1408d588f731f0c31a45cb8c2e141c2e547b79b9a060a3d5ce990c1a073c3d590fc8f6b445470a81cf0f6304743d6cf45223213d23d5c2a909e907e619e81f88f530a6c5f2468f85861a3a00dc01b1c8d1e9600d8e6c8f47006c6d1479f803639723bdc01b0ef51e7600d8da08f37006c6144799803637fa3aec01b19311d5e00d8c2a8e9b006c51a471d80363192383c01b14a91b2600d86c889fb006c27e44238036108a330c01b0cc1149600d85248c67006c31941198036046237fc01b1cc105f600d817c8d9f006c7ed46bf803644ba08dc01b02351af600d8efa8d67006c6fa46b180362922347c01b1dd11a2e00d92108cef006c90c46598036456a15cc01b057118d600d91d28c37006c8eb45e58036397a2bbc01b23a9147600d851c8aab006c6184501803614022a4c01b2365078600d81e08a7b006c8d2452f8036416a27fc01b2201136e00d918a89b3006c8a643c980360f22261c01b200912b600d8ffc8913006c860444780363e7a210c01b1f250f7600d8f208777006c6f443b380363bd21c4c01b1dd9033e00d80ce806b006c01a437f8a4e45da1b6c06d1f750d7e1b48241055222821a8d0810772308a1a7c33d014e469c0c1841922690d1e290857684bb09042cc42038ee614bc84041f9814e09ea0d0c2412195054e089813c829346142cb4133a44e3784497411f8bee0ecc26d8f5681970cbc55240c9849a44ac13640bb81760c7442040bf89061ac205dc42b048e166c2908f328173006c72e9137006901be300806d803619da035c1eb1f6101a62e0886e80bf0d642e4864a8053375c7dc40279c461442012c01b025a46b200dc06d0266006c01480bf07aa02e4012805f025e0cdc05d82bd0192009c0a980690f3a095450b40698172006c012805f025e0c1405d811f044a01ac1018149026601a42018d230f720cdc8ab865300da22bc05f80cb0a12235c2858d1b09e2234c1a7883c80db04cc00d8029017e0f54275805f20aa02ec05c8373029202ec08f822501720cdc06580c900de01b48ab86530dfe378a0a9c133003600a405f83d509d6017c82a80bb06e602e20a4c0bb0266006c01480bf07aa13ac05c805f20aa0e1a08fc133003602e4012805f025e0c1469240bf8172006c012805f025e0c14036806903d6163411d405f826602ec014801b017e088402f8efd07a9017e05f805f017202ec2758f5e817f02fc05c80bb057a2fac47040bf826602e405d802900360e3c05f8fc51d3e0f5205fc0b90f7201ac05d806d07120e3c02f8133066e032c03480290aaa02fc2c683cd1aee08ec80b81cf0a7a18bc274836d086a108441088cf01721ee405d838f06fa066c09983b90c9a13b428787550eae1ce43c08dc5023d02fe05c80bb026600a400d83d509d60e1a02fc133017602e415e806d00d2006c01386050c0607d402f838919ad017e05d80b9057a009c09986290bde0cdc05f9217030a004c02f8fd10b39017e05f80bb01720af40998629066e0614009806900be05240a981a111c1054e5998b6f05f6499a0a4c01b0c0a02ec05c82bd004e180c0fa836500da01a40a9413381720cdc05d836500de01b40348025003604cc182822f07120ddc110812f082e45542758549210e23642258f5f00be052417d815396d22c0c5bd803d2409052605c80bb02660e241bb801b004a0c14097806900de08bc20b9155066e421c22584eb1ebe017c1b28b6f167a41dc585405f80de01b4035806900be2d645a58b3116ae2bec5a9808908ca036c01d8145031638fc1478b4c826702ec037806d00d60d1c0fc825d06a208940998cd3198233642a8906d029223fa099c06f00d202ec1a381f904ba0d4411280b909b201b41af8c191822304c6048551073e2364034806d181201bc60980bb01720af4064802705f604cc09a83dd181e1c5c38e86ad1c921b0c60682551fa20c240a98bf286bf01a405d834704ba02e4302806d00d605041af87c90776324a1afc25d01720d1c26c806900de02ec0fc8351044a050c46c81330c0a0af4064806d00d6009c17d835f246647f458d8d8d22aa48541cf838f007e33bc1ee82550e2e41cc6bc435f81760d1c0fc825d06a2089430280b9057a032405f801b004e0df41bf887b1cf2349c01f839f0aa20f7438b871f20e619f468c8c3304aa33d4627435181720cdc05d82bd06ca0324036806b00d2009c17a8ded197634dc6038255028634ec681837d02c6352c367835119e507e61a380b9066e073c17a8027019202ec15e8ded04aa111c0b8837d03362aac0fc84ed0f7201b4034823b081e097408e806f06be12b48fe848905f630246b281d31abd12b60368069039e08ec2bc80bb01720af40358cc7098630fc12f87f28913303c6c681d31b250d7e429835f1d39111e05c8347039e2aac0fc806d00d20974035887b088e1f241008e78888f01b403481cf0476162c223806b1509111e05c83370176032c6f18f3321110eee1be838f1f950d1e05d80b9057a0eec2c683470f4a1eec3d481d106d9) (ReplayFast.packedGroup 6 0x17fc2fe811d076e0ee41e4840b081215ac11f854b055219542a2826b11ae2594503877b095e1cfc39e87090f0a16846e289f9145a3a9450246f1811e3d1a0f9c50100461bc429381f3081610243d485cf10ae28ba378c8ed0f45140628081e30122164c23e827b04ea026c15b80ce8a8b09ec0bc83288a0315142808f688a8b02442a287a28c23184431b86f10f2924366d78dad1b4e392c63a47198e322bd2418c8310b4e16a44bf48fd8b42169c55748d798da303c6a58d8f1b22010c64b43e3876e0f8c1f3c3e7119d22de2d08ad7158a19b45164893954e168c574485b95522baa3e9ca1d21a2287a3d3d23915851dee47e89ff068a0d244f8456b847e15ac11d46c98fa61e9a2f5c59d137a165a2a4caab1e0e245a09bc1371c3914be2bd893e894720bc2d185a1154d0f9618089f887bb25944498a06872324ac2d185a712690cce2d085a714222ac41a68a42860b169c2d08a1084ef0b3c297856304ed0bc62e38a028413185c2e385ea8047008c10442778bfa0ba4297402383c60c1401186170ef60ccc13b86c903b6382c0f4887500620f94251813d0996191c4b1421187ce162c4864137916e15fc2c08ae680470ccc182813705e20b4c10481e3146a07a429791b707ca08441b18cf91f8604f4216802284230c14199820903b6078c0f4813705e246dc51a852f05a617e41f285fd042217f455280cd027a008c2a488ce84230f942c5857319f608341088dd1146e0e4417483a91222105a174c4290b3904de1ee820903c628d409b82e903b6009446b83330f2207ac182852707ca10b442d81f28d8f2acc54d8905152910b6205840904790f7610481e904ee076c330812b00da0f7446b813703d6078c18286c706c610b2363c3e50d8e24f420586bf146e08f249ec85b076d1b1e3638409081e29243d148d784ee082417481db03d21814292485b88521e8a417caaf0b4e2ba2280c1eb0f4510b67928e7c87db10442058458826f09dc10482e903b607ac0f483050446089415d82c3041a0f74067842f025601b430283e50cc20fb42168601076e0ee4303812b027a047430284b7080620bc09b85010b3e387442d857b126e2b6c46b8acc8b3f16042bf8ab71c762b22280c59f1c3a24fc56a88d715c110b6216850090b72b4c49e88d715bd211e60c8d27028633623d1c7a30b4a168c2d089828f4726ac2d385a9130d167e91c885b11510bd671485a50b522ba2104c59f0c0a0c1419982f5108e17e42fe82d104ee1e8c719807f15e22bec11b82750412370257dc4150f452bc618288470bf209dc2cf860506660bd42fe82d10f4638cc03f8ded07ca105411b8dd115e2082c1528598954b095409c47a3860a211c168833305ea167c11f82350b163704105812d054a0b4c4b1459f860a211c2fc82bb066609dc6f682d1057a095443d82c3154a167c3d14aa585760af457d825515492bee161858b07ce2bc63f3890c957f11dc80b4aab8b4a16a449a459f8bfa17e42e390f508f6167a552c5fd0271109e1fe84ca8047008c2fe85f90bfe07cc26590910a1213a42139164946f374451b82a50b3d235e27888d694ab21cc2924a49872205c422c45258a42439c29280349477094c8544a37a0021672216c42d019d28d640e87c294674b9c76380d318e1285e50b854f0aa2367a50bcd610a9a35aa104c7e704123e2c21780ce827304e42cc4a03885e165a4dec2a104a9258e2cc859b012201b21b1c0cd06c5244607b849484071ce4101490f904e2762484c82711ff420408e834e91f3370411a48f5943e16944ae45458b1a15120f7c81d03dd1ee61aa87b8891f039424748ef81a6309210bc461042d06b607181ac800b036c00240c9865e0322474c2991cb116f62de859891c701847ee46c180721b02470c2a71cdd1d4e14387528cc700fc33148dd81c24b4a0e1c18d0385085e0c68216835b06340d648d988f645d232cd14f0cb107860f0887a91a70cbc89348cd8b42288a465c09f2185231e10a927480bb028c02e4633878e0f3c31944ad86b212b2461c58b250a105a283cf4d0a0e18d245fca570afa29421a7c3b9069d22de575857d15e11e960c18d350f4915162fe82d105a60f242a2427184e23f3a458ca7b0afa2a02457d26b126922b61668312878b2b642be8adc8033006438983c49153287c2be8a24907b15f441e48a588ea11dc73148a3859227e244eca150b02284a44dc28323dd224e2be888a912318343058a1c8ebb05643ae488d8ec6160a445c9631405221e1f984ca910318344de487590f607a40ed887490fb128485a913090f70cec7b482f5025a14ba43ac33b004a14bc17847f186561fc2434d08113b1218650f8e2d14a10c2e6e287870e1237242379105232a063418548018c1a0b24400485781860b12429ce6b1e6e171c21a484f80a6015c0c248498af23d52421c5ab13a120f655f91231275043e0878a8a90770304066849486e30dc47954831931e16ac54748298c1213c470348258a6e15d2410c1cf2259206e1a288148d67120c35948159c561e1c3848dcb1027175c1b4480f8b4a26ba405c5a5131d200e56c85a513451fe661d8dd124611fce19791dc8a4b128c29247f18a7a19622e8c5dd0ba23d920f7c2cf03de38940ac836c8407126410147ef867a1fb605384eb03011a7e66d8f3087330d3416686090c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c0f1812b059e04ec71281690abd04ae01390250066078c302820905ce04b4095837f00da0094885824b118e351a104c02700660ce481281e305e617f416982ad045a08bc15b82bf0e9a082413585bd0b3a378446d841684131edc31282090f810ab601381e306720bcc2fe8033204a09f493a809b0142092427e82f1019d0a468408a92804f1f6c01341498c860522108c06d0ac600d20fec483119d07ce2c5856e83d3287c2bf8a1c83b7263c2d28ab8839b07342d085a912e107364b785a514a1068e84d88be804f008c01381a30a9201740e685a514a22b643e58a1e839b25bc4d187cb12b9068e01180270a9201742d081f30b5206944b8910712bd0676305860d143a182c30685a11449009e40e8033004e21d430282cf06fd009e01980270276008c167881d0c0a1e8c275915302b20dfc26d4027859e00cc302837f0066008c1678027023a01740ce816902ba2074096812b00da0bb401a839d10aa094c51d8215043a0cfc0d181db039a183445441db83fa31744d241a3922e22bc0fe419d859e0cb440e8605064e094c1bf8024804f008c01985a100ba0b3c096881d0c0a009c19f8a3b06fe1552013c19d100615242ed8026833b18843c3870906d20ab44d18c5d122901760ce85a500b906764bd85a112f105e6275842b07a21d3209ac4a124dd009e0d2802680671f6c01941318b4a26ca02ec5a914f500ce0bc8033004601740f18131026e1c6450383390c1e095c0ce893f15d2241c4858a8714562b0c52e8515059a23f40d186ef0e061e4c8ef830106d60da44fd8291026a03842da8e4283471bdc3b9921d061e1264120814d0e9e2b520ced0d10f261e5c37b87091a921c9c71685a1144104de91f8aee8263017419c81e302f200cc0119159026204dc30e877f0f0e1bdc384819d14be2a247168a2c833b0674394861d0f0e1c243bf86f71c5a23320cec5a114fd04c6019915900ba0ce40f18179004604c419c81e30046076c0f4819d0afa084430f419d834618743bf87870dee1c240ce41a3868a0d244fc419d8672078c12b86f30b6a16dc1688e2d1d4a46ac4268851124a068c0ce8e4285a31bcc2db878f04ae27e4438886d061508463c387090efe1bdc43041e99162281451c8a7114f6187462a834d059a14543be85ad0f1e199c66284ed09323a2c53b41db94ae289417f8a80826304c42bf85af0de616844b241319116076c8ac861d0efe1e1c37b87090262168450e8e2d149d04c62d08a7880bb0bd40bc8033004604c402e880f15d5076e0ed88a911620bfc45f41db8b02205453c4131826208441ee87a31c6e07a46e54131a2b204c41ee81cd05a2076c2bf8a51115222c462f8e368263456430e877d1b8e1dfc4be878f0de604c42d085a912be26744c8820312e104c68ac81db02621f4c8688a5114f62b2c62f8e3a85a316842d4857d136108463d1897d0f1e1bcc0f4c4ed0b5a3a2a0edc9a90b4a2b8a0bcc179078907362cf87a71c762b442be8aca82f30b3c01181e3049a422c15b88d280bb16a42d089b6806701741ae802303b6259401981cd067621cc0f182f30bfe17e40bc833283b700cc0e6833b10e601740f182f303b616b401185ff0bf205e42c585210c0a0fac2b98655042a3a3c1d892750142164c27e83b70772128c6e588b710b5076e16982d10bf2078c290858b0ade084410a803501420ec20bcc58b03c6148427584f503f2029c3198215260a115a02ec0330c0a01740ed82e510e607a4292405d878a073429087a306760bcc16982d109d6158c8a58179006a01f402e43c58c0a008c3d1865519dd0bae29085991ba215ba0e6c0330c0a0b9c09682ed05d6073452a42eb85d61e8a1cec81d073a0092175c03305d6008c30284eb0caa18ba1cec52107390ec619c827c82f30b4c16885fd0676452c2f5842b02f10736290820703990b1e16389ac873b081c42a435d903a14840f1908b0a023eea194c5a515850b1e2d28ae882f30cec0bc80550f6d09de40181f38b5216844d24033867600ca0f5c1eb069a0d2451841eb93de0d144fe417985a609dc6e6916482e724fc2d2891882d7057427484a708661392019c0331bda07ac40e82cf10ea3efc0b5908f0f4505ae01991b7059e008c30286551dfe05ac1914033804600cc43a914909d61b22019c1f3211e00ca098cab7157a16bc55c403383e600cc25783b10b2d00ce0f985270b2e04c41d486cb03e60f9c01186550866106401986f104ae078c43285450ad604741948dc1082205e4251915902e604dc2cf83c52472241450b8ad082e70d748cc877f0e7e2432098c3a90d9607cc1f380230caa10bc2198419073a0d742bc86f11f7e078c43282c70a8a047419482411b8205cc0bc827d0462405c0988a07105e2a8436384871b5635b46a788bb1b6104c61ae915923321dfc3be86f70dda1cfc1c8830d1636290409883e48e7f1ce44b2877b0b4e209c5328a3f068a2a72378c3a90d961e8a1f3c527221907ce01181f3095e0f9c275914910ea0e9c39f43e787ce21d4364d0250d910f9e0f983b1095e12041f344af81220ebc43a41f38de207cc27580230c0a18bc39f83c7095d1cfe27591cd234e21d429385638ac60ba2378c1f3012210a443a4501857e1f9a257cd1d10e90f2606080c30b9d07ce011835d0a021bc443a8033006207cc7df81e310ca) (q (ReplayFast.packedGroup 6 0x1cc2c083dd0cce160488d90511322049448b42bb884a11dc948429188520f8a052c34707f60baa039c29100e6029416881c589d640b419b865321ca37cc2f981c51baa376c0538f452412042c1bd82bb072d0dee6e690470c8e3ee20e2c653066e0d548a191410d66192a052c337052213ac0e29193035e01cc3298dd521ca0c3c05287b90c950d8e0858a8a838b0a4403981c506aa1f0c3298dd506aa0d8c04e80a50f710d8e27583370a2a421a199ca8b1815071603981c505210aee872864d0c960a6c1c48dcd09ba11520e2c3370ca60e5c275902705860aec87287bd0c9901ce1488073038a0b4619b84eb2326075e0d782bd11420924067842509223a8a0e2c29100e6029c27584ae823311f4727407d8812103c8224073852213ac19b852b038a01cc8c9807d0bde149c2948fc10aaa0f3c0eb407d866e13ac8c981af04ba1f9c03e837911d249c41b1407d866e13ac8c981af04ba0ccc03e838f0d1e046c8628425023101f636581af0fce13ac19b83630852109423f85930fe20c94051816300fa0f3c168840f08b10d8e275859d04a619dc6e09291233a0d8a199c4eb066e0e3431785f3070a231433b8593023305943ef4073838a0a4419b852b00e617f429485210f2213ac2f7811906e637541bd83370bfa46fc2948413046a08dc206807f0666109429e4413a17a47121b1c235046e0cee206833282330cdc2fe91bf0a52149c08c855503ae01648434333882611420ebc5290a4e17f42758e3d0232165422b413b8856467a039c337052213ac8c981c500e6030404e8e0d210e0564545833a80e718843bf87390522071405f85a900e626844a8899522de246a039c337052213ac8c981c504ba1f9c2d680bf03ae1bcc19f80730d9604ec2ce88cf04a611dc5f39291078e046209dc33709d6157c0ac9193085210942c986f11c7a1fc42ff85f9014604ec949425d8b32165c128833283af1424744926c817f13ac2159047216e057405f41c58522071412e852122b2187c3bf81d722b214ac2d481cd0d8e1ce421741d78bf610ac42081651816100c83a41c5852213ac19b81c506c609742fd85ef0bea148476091591e4a18742cd877f0856075a0e2c29100e64a1c12e852122b218743bf829109d60cdc0eb85fb1082056c0e280a300d9075e8ac86c70e861ce42d481d7085f23542d08539085d09762d4825c838b13ac0e28515a412042c5458c0b1b9901ce275833706ca18bc1cb9157072a08bc1168b7717122f2458b818b007a01cc902814516ba2d1c7c2810922fd075e4b5896d12ea075c4b444af866e471486d425d8a5616840e6866704ba26da256c92d024a2a4a148c515095a0af428085a7060a18843bf87390b4239d40e7853905220cdc257859e8a2b151474d877f066e12b415e86f70a560c142808e75039e422c28a82748de32a2c00981c48d973e1409e82d71189157e46282d722fd14d67578f8502fd12b629587a2814b0c3c936409f865e09342af80a5013e0ba404584d90cb212b418784250b35139e126912689b7160430f877f0a6614d439c84e707ce1d0426d46c98b8214848b646c78b420f762d4894c819341241ee88c0817710ac13680c90bf602ea333c5a90b42257a12ece9b0efe1bdc62a921d0b5a097228ac2410a291716126886f0b8a449a332c2cb1145190e2d289468c7b008c307c5010c1d18ce622889c8c1f27842d189ce8a2b14542a242f18a4e0bc2174c52705d117de01192248b9b038c6f240b989fa02e205dc0bb216d16f60668cb881ab061c06a45b598b206122cfc4e918c637cc81685ed0e0d158e2fb91a28a8b169c2d08ab08a4b448c5474515860a168490e8cce88fb03243f9847d057114062d389f689ff44ec63444fd811a024427143dd8b5a2212177c3dd05dd0a461488a9889cf2b5c8408ac489b729348408a46895f092413a442f932242044ce43e790d227521e8c3d1108625321f2c50322cd0f762d285a312ad0f462d185a512850f162d189cc876f243c4ea431786aa0cac329851b228e0c5c1cb428985123b321d8ca990b5626721cec5791f610dfe7358e0904aa0334343435d813643da19dc4ff08b10ce62e08e6a866710940674157a4621efc2e08156865b19948b2430f8b92171c067427180a609c2185c30b152616ac4c8430b8b4a168c4bf42ff8ca60d5c2e642f38b46168453442ef92be16ac50842e58856139c42084e30bf618f482342d38b4e2a4a168cd7d193633646b48c1914e63652013c0271312168c4da42cd8b462602156cc2f2001082630c83eb10f904b62c5813280671284885402588063a8a011c033004a008c09641e398d2115a096c7db05e901ae2ce85970b924002019c06b03c600cc0128fb1094501ae0128dcf00d600ce01284a31d2200ca095c5990b36149c21a4033804a16346e740278b5616945574025804e00cc012892f025a12bc9134027804e00cc01285c11cae148430a90250672078c302812b211e04b461d821504fa029427e91a9006904b62c58025825a009c011c0230672078c4659025014e13d40fc82b7049608240128429078e469a104c4eb0f4a421a09dc3f9099504b601380330672078c09582ef0bfa409443d82f1025a1f0401381e3046e370493a412d804e00cc19c81e302560bbc2fe902510f60bc420a87c1004e078c47c92748257) (ReplayFast.packedGroup 6 0x1cbc3968e7f0d020e146ad80eb01ea03c462d8c0907930f247a7438581e635941c28c5b1e5e357c61983f718110e1607380e91812343c97e8df9070a1f221fac0f31aca0344245843d0872316c6af80eb0e16356a001c0f31aca359c230807f18b6039c07580e91812356c00192c1006635a46b183f509b6357a001cc091a1e03cc6b280d100060f2625e87c8806703cc6b280d1091610dc019400380c21cbc3958e7f0386000c03a40339bc203cc6b28b8f091e4b046b58d690ab6163c01983c880ff03cc6b28d6708c20344041807f1982018c0cb875b0d0901fe0798d651ace118406880c3018202f403f8d0f01de4b946048d5b007201dc69f867d08861cd46af870ba5820fd46b446cf981200e40798d6508c2492203fc08301e635946b384610d9e01fc0e146cf81e6359406886858e56191e24585f188860fcc6af407f80c201fc60444938e16315a0b0c5931ab103ce07680f318b630242498f4f01ee343c2cd83f902c106a633a868120e105866b086790d7619cc34c849302c235ac0798c0900c203dc68780ed18b603e46ad80d10be2119423f8d63097233046138cf72122191c0d48d5c8be319cc38a8e7f0a2a35642ded02b09cf164c6b1449381e603dc26f416181e630240768c5b007203dc06884931ace058403a84dd89721f220b0c3f91ac211b42498d6701f2356c14380f3181201840768c5b010603dc68780d10ce605843ad818719ed124e2738d5f01f2356c0798c0900c203b462d80f71a1e11bc0c68685087f39fc7c7431d98123d3c3e484bd0e3235820b0c6750d0219cc2738d5f01f2356c14380f3181201840768c5b0072020c07b8d0f01a2124c46e875b1aba06246608095087e358c26e816111de0c746ac449388da11a46b08d630926319a273c0f71a1e139c2cdc18d0312359c25c8cc089cf0fc46b0846d01f2356c14380f3181203b462d8039010603dc0688eb709bf343c60487c9028a0e167578c9282db2d1c317407d8856411c1c2807d119e17c4271847702da18ba228c6031ba504de0538c0b02b610ac8238e570b3617ec2fe85ef0bea092442081370d9e09f21d9c18304823eb2065c15d01950d0601189d2862737dc3718e7705960cf40fc84f504820aa41898fcd029a066c3f6415b82b612a4420424b867a09f413a80a104950a9e0e7839c826f13ac75183b309bd04c60988a5915de16944d985a10b0e2b92098c131026e2a0c513834100460a9c4f4435f8c4a0cf404d924d14510d4e1a9811d1bee1b8c3728e770e060d7c798435389d6029c19e8f450306066c41b42a795de0a9c2d085a304822b945568f310df21bdc373870303ce1ec46fb42a782622bbc2d085a315ca44e4556413789ce0a9c577813714b204c448185a115ca146c86a8faf049a0ba426c42a7826e2964098835306aa0a9c572824d08a104de57785bd15e604dc364874c8b7b2b0409b81310e9e2b4c57786310e9a10ac751842f0b7a125a3a7ca27069a04dc56f91d10f261bdc3a1921d1a5243aa3a6c5a3155904c60988aee89cf2ab42d18aee854f168457741ef89ce3ebc15381ee8e7f0a946e081388e5313748c243898712278a0fec52b0afa0b444f388a915020b2430681fd0f1901e61688306802f11b42ab80791a82005c003925307c11c9e84c86cc80e728ac0398a1e8e333d0c1ef8d970aae357a383c1af019d1bc630b90f48b1338246f085888d930cdc30186531ba5195e70b8df68bd3049432b82df8dca1ce416f85e922491ace16c86008ccf1de44b042d983820b62332c0670112119473945cf8506418a2dcc57b078506160c28181021647e20fac1bf004607d22cfc355023115ae71285fd04d914e61e6851b0fee233c15d8e088a53110c6f384c881931dfc3be87431b8e032228ac0d71bbd136e22e84390f1512be0728e431d92095c21b91c8865b0c6c7ef40158d321c54235801520f509ce139832c8893112431744ad832a3b1a24bc4770b9d1226017801f03e911fe6b0846b1acd11f6473808b011e361463d825f1aa511564a785a513d5114628d8138885f146c823442988f21d5a209c12515710fb61dc8c0a87c7411475183b9083238421eec49724dd0f3e15e82f4871327ac2bd89e8870b3ee4215807c86f7015c0fa424b849602e203dcec300f50d8e27580a321ad0bae053833d09d63d141b18180840707d40df8f1a83fb0a4c2dc407d83fa165a012c13b014e0094168802300fa0bac290813b014e0cf42c088e709d6080c0f291c51a6a0dec91491a109b5080e011807d05d604ec2bc81f907d618646b78ea30806469a0cec429006904ee011813a80fb04ec053807d004b10ac0128c0a80fb0b4409d833d19e2029c18384eb040601f40f291c51a6a06741bdc24d1c9e0ba42448658840714842c58bc31bb248a432a419d85a218843bf86e502760c1c295807d039e16840ce837b13aa270c4ec8203137d0dee33282dc80fb029c27581f9049601f41f6856a85cb3aa461940bf85a602fa09dc52b0b4216a436385492246264205fc13b0bf602fa169c4eb06620b4c889813a85a7057417242d1804601ca05cc4e9216a02e2039c07305a216041bd91a10a020b4c2d3861f0efe1ce42c0892d095a20947c442d38b020b4a1bdc5790d920bae4f3858110790b4603988e705a2075e05390db09d60cdc0eb91c485a3))) (q (q (ReplayFast.packedGroup 6 0xcc6b380030186030422380f518b6356c0cb8c9300221abc03f825704b6072c6ac8cf70326072412a81011e2501fe00886830182030c2238c5b01de302401c807f01e635940688f7d1b3a025c6af8d63086e1a1a008c19719260304061844718b603bc60480331ace39c473f8f4f0282330425e8d61002240ac10b41978066359c0b18cf70326000c0cb81c10182030c2238c5b010603bc604803901ea356c0798d650066359c2308c33146619d4142828705021a046ae8d6b1ab20c6412a859304ae36746b141978182030c2238c5b010603bc604803901ea356c0798d650066359c2308d37186628cc1318675050e0a043408d6b1ab23674273407f899a00cc0868c5b065a343c0778c0900fe00446b08197097a33041ec920b070a33da1ecc3f50d5d0e1607a8d5b01de30240e581630eee05046494197806600446b08d67032e02d625e8cc080ff0cb468780ef021a316c0198d67070a02d403f86cf1ac2085e10b8d62870b03cc6b280331ace11840868c5b065a343c0778c0909f20fd43a5432d821a316c0798d650066359c230800301a2142c0c6815319820c746af84f90e961a747c383d8863b110c8c38f2e821b000c0a980f31aca00cc6b380e91a1e142c07380d119821f2436886b91cfe043218dc3ff1ac1074e2058c088397000c2fe85f90bfe03045c7825704b6072a019c1d30066016625a8d60806701646af80e718b601140798d650886314c38b86810065074e02c8d5f01e6359460484b503a6358202cc0f31aca016422f83f31ac1072e0e58d58821b3af46044059800603cc6b2831d096a12e46b08cc100b2102c60482451ae2343c6f78c2719ee0c6c19681af0a06470202cc00300b203bc1fb8d0e80b3000c0608c0909ba0504649810d00b204bc0d782cf06b50c766ae80bd018603041c28d0f0986356c142831d18b603bc60480390106034425c84ad19810e166ae800301a2062c1c28c0901e2356c14284b5097235846608ce707ef04fc1eccc9300460434545438581e609146b2431d81e6359407380e91812343c122c4b5070a35820b0c0f3088a3592019c0e707b2316a001c0f31aca03440198d610006316c0b080f11ab609146af8443008a10546b485e10ed21cb434083d8848b102c0b0c00318b603cc6b280331ac2117c06180c1017a302418e8d0f0986356c1fb824502c203cc6b2845f01a20e7c61980390cea19f438787350786168424643f78006316c0798d650886357c05e80c301820c7468784c308590c7662d8c0900720c7434180f31aca11141ecc0d101290f262d2848c800703cc6b28003006635840738c0901d2343c1c2c4b9000a3302019c4b5000703cc6b280c30182359c23080030a16343c077844701ea302462d8d5b0022358401983fd048b03cc6b280d11ad230cc2f08fe48067000c0088d610182030c0798d651ace142c68784470be2316a008c0c1018603cc6b28d670a16343c2238c5b01de302401c80f51ab600446b18245090e00cc6b5828723de35942218d5f1ab6095c131825b1a6e356402d83c8848b00446b180c1018603cc6b2850b1a1e111c62d808301de302403080f51ab61184122825b1ab2164c6b582870bb21d4c72684f70b761cca122c0c1018603cc6b2850b1a1e111c62d80ef18120b943b6401181e635942858d0f0182030c2238c5b01de302423083a501e6359421e841f07ea1c92001cd67000635840088c5b070a343c07782170d9e358a10bc0ef181200e410b80f31aca118469f803381ea356c0778c090106019c0798d6508c2034422185931abe356414082451cb61b5c3468ca3032600ca122c25b0502019c1228fd9036634dc35f83f50a2a064c0cb8cf7022233021c2c08300ce03cc6b2846101a206341c285cd038639cc395831d0916302422180f11abe356c2f0840d1ad10e1610b80f31aca11841c28c0901e2356c1408d5907b21cbc73885bc87b303cc6b280d1091610f4273438581e6359423080d1063a1cbc222848a863b01c40cd8e7f09be3d3a10bc0f31aca118406882171ac60e9421e930e842f35ac1c28d5b01e203d4687806701e6359418e83f70f121cbc39583d90e9216dc10b43f7870a356c07a8d0f031a03cc6b2846101a2030c2d885b30a52357c1ec872f0e96122c27d8437099a1a1a1ecce7119c10c76687818d1ad6020c0798d6508c203442e681c31ce617543398e711ad2102418e43858106019c0798d6508c20344143848f0e561d6c7228197006733dc7c28cc08023000c6b08d670022358c0738c0901e635946b383850066357a1c2c461007e466a019cd63011203a468780eb1ab6019c0798d650066356414085cd0bc210246b4403380aa358c07580e701e63594019838504de0f2629f81f4870b30249658d3680670e940798d6508c240a2008c0e91a1e06340758d5b00ce03cc6b2846101a20044960848f1ad235ac2c98d591bbe0e147388032870b0e7c0b0c4091abd00ce0798d6508c20f62008c0e91a1e019c0798d6508c21cbc3958e7102c2070c00883d88007359c00183851ac600cc62d816181d60582019cd6700060e146b18033181203c40b0cd5b050e0a040b08d6a80670e146b180f31aca11840198d5b01ea0f22019c0330e5e0fd673f8c32879303cc6b2846101a20f2433e87350c8d0f2603883c8870b03cc6b2846107ea) (ReplayFast.packedGroup 6 0x1546b34019803a316c0198d5f000a324c005804d07fe10546b08d6900ce0e7c629845f01e6059467b80850202058c00c813f198100760028033192601042088c091abe01240058193086e00720bed07b0d461c7c7a140338066316c2018041835a30246b2800519260104005817c835b102c6b28d5f00163d7460480051926010418d8f2f0d061c442218187073e1eca0c3c45f0886025a0bec445032501560028c93001612f49348cc080670fcc6b08055089a000480d83a9000a324c005840b080610246048d651ad20f5401d80df08be147c03a80f502fa19cc39780fd0e2a061c0198cc1097242d20cbcd7506fd061e0058d711bde117c048800519260004613924f20f633dc6ae8d6708461ca41dd8299086e35ac7738d5a803b302400580011abe3d7400e8d6482c3492c76184da821b063c00586990d561d6c7298fe704fe0d2c184835b1ab900160058005021a357c0b08187086e112c62d80450022064e7a780d31eb5061e002802f02c3358c0868d5f000a002c20883f9181235842328ddc821b100c002407f8906033a03dc0e3001601ea027c109009e01fa07acc0900163ae2002cd65001605840028d5f01ea30241ff804f1ac2008c8fc810d021233dc66081639bf6314a07ac00b000a357c92586790d76343c0718f5d18b605a467b81870356142c1228d66800b343c00280f5198100161f98d610816001460441619aca05846af840b07e610246b488e71aca302406f8d61001605c40b18c5b19ee00e47a786730cea1aac34080951fe610dc6b183a918c2078454580d101fa33040c7801502aa481c6b3416182c230241ff84151ac235a41cf845f02e2316c02284431e5e025c079868309921c442dc4161801605c47ae8c5a81e70e7c38b8e710e1e1cbc8498d370446356c07285e10ed102d605a9243126d02d62be852e805f000400ec4710929002e00e8d650016316c0178c090072034c2018d5f081e0fe46198d69047a35843398675073e1c543408fd7012a35ac21b8abe801700746b2800b00231044604400b803a359405a844b1ac610dc0088d0f02ca33dc0b88c93020205dc5c78141198239a409f84b91f820e1c6b38d5d1ab6119c267828501ba002a05ac02f003a359420780b504e208ea05ac01d1aca00446878171192600bc60483f91ac2100c6af839f081e35a40a08cc1097211fc0b28cf7027e00ec04281010116356c06e88e31d8e3e5c13f861b142d00be079801d805e358422f801d0022343c000817102ca05dc6498cf7016a30240a0803b198206c406a813f8326041625c8d6681ab30240428b8f1f820e1c6ae8d5b050a4b9a05ac0010022343c0d8801d0022343c0bb802f171e10541c380839ad2343c1b280231ac2117c0338d5b01ca17840418d6b142e15c497786d90dc21d94390858303fa1612041cd5b02ca33dc042817502ee05c42bc85e101060e046ae8191050a12ba041c2371ab603946498cf702022e3c1c98273213210dc6b3819302c100ce6b0902b07be358c2b28a16805f0ffc00e80111a1e00bc0b88c92805f30240a080b4803b00cc0088d0f1ee200cc0088d0f071e00bc6608b8f003a357c2058c090282324c7bd8fca805f12f462d80111a1e3abc6498041006604f401580d501b23584033802f203a358a017c0111a1e3abc64980411f0a33dc09e80fd005e3dec6ae81911ed6356414a86cb010503d601180d182122a2a04bc0d91d420252019c01d085a357a00ecc5b088601141dc8485012e034401980f50122358c22983a10782008c015801d101204bc0928c9281eb302422180d90022343c06a84730cea19f4340873507921db2019c0971812316c389803281a3025c6048d5b18b60fd422186830e4a1cbc3b68e4d04b635ac6ac85932506358a04bc4151ad2034462d82231a6e110c04b871121260e7c18d40978886011406c868304ce025a06ac46308c235ac2bb8d6681a335a462d8443077203646ad85e101aa33dc07a80d1091903d6242845f08ba11846b08d631ace0ebc949872881ab1784473844301b200040688f0f1c9a12346b18d6b08b6118435e8d671aba108c15082431ab1034639686811e5d00460088c0901a2330409f8c9307fe102c02784111ac2357c6b2839f08be105401180e31ad2043467b8105035a316c221831d1e5e03d406a81970a161a243d08d5b0e6a3c3a0d6c0d1198204fc64980111812013c2058d5f082235941ff8d61073e008c071810d19ee0414042841508be0624031801902c2065e0088c090816357c2088d6507fe35841cf80e3082a35a422f82231a6e424c388872f0bb6123200ccd69000210dc0548257032e088c80480191a6e35641de83bf036e07520cbcd691ab608dc2f084af04de1eea00cc223201234dc6ac804b0a6e06dc00c4161810a35a46ad82370bc212bc246828505021cb46ae8d590d5a06fc1378f131c150436085812e81eb110c3a840f388223592068c0111812102c6af841107fe35946b0845f0972359c28580e318a639c43978dbe8107020c12a859304ae35ac04982930cfd01fe011812e806719f4619401180e2066c26f400380c206342308ddf1cfe3af2000c001021a316a000c0331ace000c68780f31aca142c23080d101060584245872d0e561cc434086bb035a025400080430072070c69b8c090446356c15580988007)) (q (ReplayFast.packedGroup 6 0xf9c1db80d5015a036c02484ef09a21174286404982a2053c0248e730eb61a5c3958129034a1444220848c81b7069c46f8510815b02b404f80cb01061dfc39c83e70772414c424807b1392270c1a190790556079c4a640d58196020c3bf86f700f627244e18c7f137d032e05680cb01aa1b241e840758b820bfc30a807480f701ec2c380ac80f702b419880d500f611441e8407b80f60f4206ac9ed015a146c04f89d913aa27740558e2a8193146c13681df03e2057c2198034813f02b4064809f1df9032e74880ac81931dc42158539015b27842d3802513a102ae24c80c8813f079c1e8407b80f61dfc041cdc5137d01ee03d89d913aa1d0c39c83e7077201644a685a91872278203dc653139226fc6e282d314b61dfc0d089c280eb146419c83472002150a034cfc702b610ac83a8ea302f2028c0368211049e091a02ac5a10b4a013402a80231295015602680550c79016624c890880ab008c02a804d0b42274c4f28e2b0efe1d0c39c860910320cf4053805913ae04dc60585ad077219c41ee84aa80b338ec24c88fe80ab01342d085a50046252c30789d300aa01a405d89bb1102275c6e28e3b09321dfc08e809e80ab1684026802313a6183c2d2894b00aa0474053805913ae38ec30689ba80b3056c19940558b420134011860f103216944a58f45033601540eb89c680ab168401189c1220e26ea026c5a100b201d403d804d0106015203dc0750b420164055805500f60474056893922462af2056c7411c56073c3bf86f700cd02ae03a824d0b4201640558abd0c1207e441085a1116a016403a824d05d20cbc27580a703f21d740c140aba246311449c811d017638ac498877f0932027e39c8743069e12aa041c09f039e3a6449191231425013603d811d009901ee82886330f5d013602c8075014e0cf427582cb0b42060c0a6804d039e0b7474c90dd0dd609043c38621246207a2026cf45033613ac16d833d2326019c27a86f90dee0aa43c0870306de187c02686070f3101d62d085a50a92448c4c7406789d60cf405383b303f101662d185a10a4a0e4202ac92722462912026c9c714de448c494404193be0e22019c0a104f100768f08c1a803313a406540118ca642aa005c5070de10016060829b24c500060028c09000200646b1800b07f20fcc6b280331abd00161ff8001800210446048005192600ec00c8d631ac2002c93040018022343c0208c5b02ee35945c7800101be03946048d5b070e47da000c0191ac63584815871f0cfa0044687804118b605d40bb81651aca0014649800b000246c4604866923ee007421b84390152357c15e840d010500760088d0f003a00646b18d612056010462d87170e46059467b841d0209007600e80191ac635841d2846500aa00646b18d611982007402c83a508ca0f840268005192603fc03380111a1e02240058001171e41ec613924f1ace33dc6ae808d0776285c6b4822b1a6e011c20f87250cbe06cc0db8d591fa63f441be837507023de413e40598032358c1d2846520cd01366608d610032358c0028c930016302401d804d20550156832869a8067492c2498672803b00146498cc101fe00646b18d6108ca002c0008437003a35940198d5f02fa359c23a8494809b1c6c38f8def0cfa02ac6da4033998200742018d64803b00646b180111a1e10f421c8c5b1abe05940bb8cf7003a037c0e9401d831e001464980191ac6358423280670022343c044800b0816302401d807501aa04343394011803a00446b2850b0032358c005804d1ac200cc6af816107fe3022026c04d0066357a026c0191ac60e9400e80111aca142c07184670872122c3978e7103f500ce008801d1aca142c071818d0016102c07a86b90355004600e818d0032358c0028c930016100c6af8049002210441fc8c091ac2036c03a8e7f0cc9004600880ad000a324c2018d5f009200646b1801d08ce002c03a867307f2358464080151982103c0198d691ab6239c08d8a16806700041428281050e35746ac8d6b011e3cfa00ec01d1acd00be3c188dd0db1007600e80191ac600bc6b083a508ca019c0028c9300160004201840b081235946048d6901c600ec03a88e701ea19cc38a83e1142e0eec6ae818b0516006c6ac401d8032358c0178d6108ca019c044800b0002357c00e84750822103c6048d6901b63ad447386730b3601343ad401d9abe00646b1802f1ac20e94232800b1aca10e40198415003900ce6af8d611ad2105c00c8d631aca10e40028c930092119402a80331a6e14dc69c4055887201241d2872f0e2214cc1e140338032358c78782231ab500be00c8d6300160fcc6af83a107f2359422e843907fe0076604924b210a19ca00cc019003a316a00cc02f0896359400c8d0f00aa359c285846100663584071843709160ffc03d8c0880ab00cc02c404d84fe033a019c04d006600bc2258d6508be006468780e30122002c00080cf04fe12e4660818919cd0136017844b1aca006402a8d0e806700bc2258d650032343c071800b08f60132017c02f1aca006468780331abe001464980f3096a12e46b08cc108be3d0c6f88f8681e70064687802f1aca0156071800b009b359c0c6850b0356013435b40198002007462d801908e2112c24a40199aca00cc6af800b009a19cc9258019181101360198d5f0e2a1a646298d61096a) (ReplayFast.packedGroup 6 0x21c00881030c120c4400c87031d4a175c428400f810a021c00881030c120c4400c877f0dde003c05980b123be1c040db8e9a819300643bf8103002220b474d879321f21c0c8ca85d710e1022621282bb0b2d02060818025108900660648081003222540448c151165022600c80c9028e225200cc0c9010203cc04480850e863ea437b801106ca04ec44c801910be42cc01188068277022404287431f5204ec4648147804a040a09dc6f7020602ec011802503d103ce04086f7182a008c295880721660722040c0f31dfa04ec0a385a5114e07740f68089010a1d0c7d4851b01022344215879f233e17aa09dc7dd0b4a22f2079c13b01e604ec2d481478fae075404480850e863ea43f186f7216602fc3e840c98b4e03240a38efd0b561fa20a3c6e5039e16ac01187c7222a1f32064c089010a1d0c0a38fa90dee05840e780c882c300441b28efd1192006401181e8819310dc37b86e50046032488a90b3108a161c41640c98e861bdc0088081010e205c3fd81d31b8603243ff41478dee22cc2d587dd00462034859858710c503ce2d487dc8023040c079861f0206183400880230ff50046081860b0c76182430681470022216441683550b823d32008d0b30df61d1c081860d0bc60044042808909aa20fa008c1030022214430680f30c3d004608180f302de040c008814705a203cc04084a10c32058486c851903da05ac3ce416182c2040a0b7d0f10c750046081814705a2008c008881702923a442d287c68023040c0a382d101e600440b0cdc510890046081814705a203cc0b78e910382183400888712166058437c401181e6051c081861d0afe004431d41c38b4a1f320b7c103010a021c0b7863b22b218742bf88eb03be21c20b7c1031c56021404388f710f2070c86c40f3828e05bc07981e083d342ec40b41e182060b4447540f380461dfc372882301e621420e9c0850112074a0b7c77f0dee051c08182d103c207ac011816f0b0e1bdc042808703d21fec45687fe82df194c01183350102205c859886706aa167c1268ee102de01ea0f5c77f03c2040c168877d1b8e1bdc04081eb108a23dc30681f110ce09340f7833f0232029c2d1889e83df18dc86881ee83e30214043831483df16b491a863a83d7078401181eb182a168c40341eb83c21dfc2c381e98dee42cc37280f31059078608182d10b4a1fa477e877f0e86021404481e10fc63ea43ee41e183c2168c3eb41e18a3610bc12382a1017e40020e9c80d1f5220420a3c147111e074c2d287d483a70b6c0e98889010a021c2c3885d03bf070c77e41d3820620cc306888f010a02242c0861d0efe1bdc3a181d30032220c7d4887e83ab008c3e341d3900a42cc42e41cb804620aa0e4c85f0b0e227a0e1c1cf21b907063e685a510a106ee22588b8836f3ce42a78f4081b7036c71241478046201209dc7e90b4a23aa081c10311e2168448541039216040c60a85a31155040e3fa85a51215036e16b80d48157169c168813b004a16a406d8a6d14ce25dc4fe8a631c561df46e380ab146207ac63591d109ee040c01189c4820738ac3be86ed0efe1bdc0a38f310e821ebc379915d03760a34298852d02060b02055c33d0032299427880ab0bfa239206dc1b7027600942d481c10a8a0b4401281c301b62a44504857d188e0d243bf878f0dee13b42788a8d09d200647da87fd1479036e01282d11c561dfc3be87850e86371c3ac80db141e20d441c857d0392282c2789049203e20a4425863921a616dc0c88736839338ac3c38709003207ac4f786f31c6e46ac75285ad09da066c1548e570171036e6e485ad1cae38ac3be8dc7217e13dc27687850eb247c41a491d10f0e1c2401285a11ff2036c8ca819b05520a1c05c8899112e390a05cc33d09d2092c42780b88387262c29189571d360d243bf8e370dee13b4278898109d212847db8fb50ffa259a0e0c521036e04ec01285a10a8a0c1454983491c5602ac71b8a9909da08220dfc2cf03dd06de0128a9e8277169c012813b0a5648b455182d1004a008c2d08a9314d60c1428082c90c1a1684012833d1cea18740e785310efe1e1c37b87750e1238b4521849922c22a620d9c4eb252211640518176835b2d0c59c85d916910676758827c82ef02440ce400b82ee185c345800b0b921ef20d5cb3b0c5d069e29e8322834b168c2d38a1e805b453c01641a1878e0a420c9c0b5004601040928186831f22a42c081e8830f1e9c91e9240816b02d449d89330b0204c20bec95d05a225820bdc5a114e905e6011818482ef030c06385c7001505d60ac82e919de01b432c8ecf0b31058e011830682c31b9c3c09115054e18720afcd431c29054601c819280670cf401940d981b23fca0a7c33d06b9052602489ea816f170c05b41478afa0e6209fc5f5029104de19b817a82530334452410d808a061a082c03d028e173a07ac6f70d3d016639c874300b101d64ee80f5078a305403a40f58b42276a03ac0f5129100462e08615002201d207ac5a513b903ce8878efc81c72bd41a28a8681ab0c3c1b640cb820e2352056c0ad01962472056d25d123e10dc05640cb8b462482056c4f31239027e04f846708de36e204fcdb708d236f2041ca171b4901ee31785f30641012640f882313aa027c4ec849900f6270c06589c913ba020c3bf87850f0e1ce43a187590e12)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c1aa81290bda17d43228dd90b2e1a4437f8031035e026c8818136825300b41aa80fb025204b419b84eb038a06bc0ce412d804603ec016835502520d5c1688029205a033c631812d039e224430f82370efe1b9474b860e81f703ec016413f8c9a120c325402d8052194c016822303fe071415c85c705e2192c09f864e805b0cdc0d7823b005a0c3c7a6423b8ca63eaa07dc35501f606bc7ff9033001508de4fa89c114962914493860d21f503ee11180fb0186088c005422b866e16d49044223866e0234045862d030103ee19b8653057218d41cd809b01f6089c631421f8b1645a20f1c3ab03c5078674b8e9913e90676329902d21ca0c3c31a864a81730cdc0ff839524f21a3a014c5030ca600a40f0821f04461e8c0d787e5066e0ae404d819d0171088e10f87e50ca618d4187864e843f10c42b18504842f183c74c81a51419078677e83e50a06128428d81e10c2e180c01185410c020b6444341e18c2e180c011853b0d66109a0c6d0f9217e11bc1a482c90e121bac337836906d6445470180e1031a07820e1c0e508c2070a108cc9f0a3616347488901061500be363894b0b4a0122007c00f005d0826007870c840b003c25741fd801e15820fdc00f040907c60078eb683df003c98e41ed801e17320f5c00f11c507a60078ec683cf003c79641e1801e40fa0efc00f20290776007900c83ab003c76441d3801e196a0e5c00f0d290726007868c838f003c73941c3801e1a4a0e0c00f1c8506de1058dc1038e4252058c0b101962b520d4c0391135041e0838e748197032c54c84070b563bf40f3899c8197032c0db416f958e16a44cb40cb82de008c4ec8a4d0fee0f3456888490c16032a0b7c1a902de30540b781b7804a2b2a0d4c17309e605be0b783b082e726742d48aca82df161c20340b182e63a440b9816f0162044c2d08a7503522ad4622811d1e8a066c3d58a188353168c54b40b182263a441688a1912622004058416f82e63a440b7419780ce1bd43d6417382c2169405781130b4226640b9857f1092266c1e686150b8216220b9cefd039e05cc30e877f0dca0b8c4898125131905ce306895a82df168456641618b4a267a0a9c1dd0b1a146c61c806b1202065a0a3ce971cea27ca09dc5a1022b16944cc4113804616842d189d718720f344e540af815e131c7488ace819313fc21a40af95ae16944d0409f824a0b7a029c05304be098c5cf405396fa096c5bf402b88ce11ac22d84ed015e014c04f802b019205bc07c829b0dfd032612b8c4906ee49e4117821501f20a6c1fc84bf0d163cd2015c46b08ce00ac1fc85930b1e12fc064813c82230e5c0b140f38c4618ac1cb8f108193095c00f8113022a06ec3008b2b1746096c5d6402b87f2362409e802b01fa044c08a811119fa12fc5e882570c0216446c0825b18ee03b476e8f3f1b6636a47a5843f0d5d027e02980af01e611ac23784ed013e051c09d846b08de0fe46cf8d8b02c611bc23583f91b3e116c0a9846f07f211ac6cf8d311f0a33fc12b80c91dbe328490d8c7d04c61b146aa415381ee3e841c68449092904ee029846f08d604ec6cf80af09da027c0a3845b04ae054c1c583830892405a0a9c46f08d639a469880c90279027e1fc809e828f0fe45eb405388d611bc029813b19c5014e05784ed035202bc23580910276014c08d8ccc82770fe405741038d8a0bb479140af88ce11ac230846f028e33546728ceb19be02bc64183af01222d6c25d84b10b1e46a44aa879b05ce32fc8be8c4304be040a057c46108de33ac2358cdf08ce33945ad80af0b1e2552057c46108de33ac2358cdf08ce3394057803b02a6152c2b4813b1985054e2fe83fd19d20fcc2a08192828f051c25e8a6108c211ac0a9414788d61184237816081e711ac230846f01e6051c6758161897a36ea0a3c0f306ca11ac23783f902c6367a064c46b09da027c237801f021206ec65080c918f903ce23584ed01e6051c0b0817307f233320b9c17303530fe466e417387f2014e02985931991014e12b825b04b231040298cbc82c3051c079846708d605ac0b7816107f2361a0b0c59302c105be1fc8d9882c305841fc8c6e82c302441b28e6901da3cfc1fc81611a41014e02981ba82d70d940b1416186ce36a41b3825702c231cc0dd80530b26353412c8d7e82c3096c2c98d7e828f11ac2308147097a29840a9cbd3096612fc2c781530c01051e1b2814681e70d942308257189203cc0a3c16319a904ee03b86731ca21b0c081c593199503ce12b8c4908d6118407984bd1b3503ce1178221097a0a6c12b8c4908d6118422d8a6108fa354406780eb18f2097c2c98d82819306a46fc40b39d320bba058c5a11569021e14b8dc1224d021623a80ce8103497c49b83d7182a05ca00cc05907c61d547e340118b4a0522007c0190efe040c6e28011001e020442285870385020605581028023214400c877f1b8a040a007c00f002221c4081800f002220b400c877f0c1a18742bc88790b0215fc433863b043e1fe2008c0190efe1bbc0818011010218348ef861d03ee15e404281cb004630ec411857f0c75021604381030022020404290dd039e00643bf860d0c3a15e438082a90dde477c0fb83650bed020600c877f0206188401187fb010e021486e81cf073a020442285a71071003e00c877f0206032474d800f010a) (ReplayFast.packedGroup 6 0x87a021c6290c56188c0a2814303563abc5a84005803e162c0358d7b003e152c2f7807d000a0b1407880eb07d645a410a820d17822c245938b81177a010c7fa40058bde17b4066800480fb35ec2f785ed01f2046c8da82c480d7007c311806b248e0adc3e085cb06c101ae78882b7057e007c311807d0d6a1ef4473806b044a2f0a03ec01f177217cc315807d1772180c2f98faf0156259203ec5c5140d007e00f8231045e08945c08b09007a103c20483fd177a2f046958bba803f180c03e83cf0192007c03e8f11026217cc31591971772281c04380010a9e15445e28bbd0902378a00fc07d0c0617b431186050142007c4f18adb011a29f2050c07d0bda188c30285a1158605245708a87011b17a4040407d815601f4301805515c501f603e857f0c0a180c0c7923913be200405a407d80fa17bc00891b9027202842c98be301462e6c2ab8bd507f22f74008859317c6180c3058bc30c3a1df4052808d0aa6180c30281b5016616bc4f08ab9223a08b424d849d162e037c0f340b38c0618144f28abd045a447458b849b093a037c01e81ea814b288c2d78a1e814708545e140a1802217bc8dc88cf17b6165c22d849709022f745ea83a501421c5c391843b083d02868158bd480fb17bc00891b9027201f42d385a10afa2f0c2d480a1132101f62d3857d178617bc00891b9027201f4050c26b04d22cbc0508b8880fb17bc30580110c52188c30285a1029216a44c3807d133a43ec48b40a1808615f41168b1701a63d6c03b408d971208845e1406b8c5640bc6bd401989e2006202fc11d032d016624c84f106a100be06b8263055d007e55d8011a45a008c008801f086e0b4c31880b109e600bc0558891031e061c4ef805902be3a6416484990efe1df409381210eea1bb40dc866d06060e8c104402f8156007c27988910046004401482d30c6202c430e802f0efe1ce4094916f0a910176275809d1c6a0602018c2d51d09007e00f803080b302ac448861e8067028c275815902ba0234198805b06c6213c22b8e350bca0c3c128835904ba17f42604031802200a43d1402d89d60564046833102ea094c18f81e3006900a61268331005a09ec72782bf03ca00a42b5809101b500a61268331005a09ec0f28e4f057e0234014402d8116026c05080db0053056406a401180620cf4055801109d200a402e802d1122055c84f402d8022017427484fd005a02ac00580230052185c30f877f0dca016402f803300d6073c13d809b061d01ae0558216806742d432889631ec200ca02fc59304920d6c328405989d213f40058023234617ec35085970b3a0c3c120806b03c20164884405d8a06004202cc1cf023a0d7a018c0290f4600b63b88010805300443e7801f02b6147200fce911dfa073c01180b307a100460088e91002202ac005801f0422280401687d8803f02ac00f877f1b8a017a00fc0310af20044055800b0046007c38287811b8a063c44e8a1900b204ca00fc0ab0052007a018c0110156002c01186210efe1e1c384801f005a00a60148a19034a0164506402d94f603ec02c82f280531bdc372833d00521ed402c89d68053085c0e78e2d1a79007e37280ab0422284c4e9811f0f6a2a3a008c00b0156008c3188011003e15e43fc8891031e061c4ef81a30162187c0af8e990efe1df43c3805d024e02e200fc023001602ac01781cd00ba1ebc31082cb0efe1df43c390ef0dee1bb43848047003e183447a401f805223d2008c51b0c06008c00f8617002215e41ce88492002480448088528023008c310877f0dca1ce42c68f551f620ee40e7802d21020042016c023039e051c3218148803f185c01180c1019a172401880a5003e180c28d8e6b1c120a7c127802d0c9613ac867862702ee46a42528601022e060c0098c38803f008c2e48031014a1e8c2e481372456008c2e48031014a04b412781370bd6106430b829f0ca213b432586270c4613ac00580ab1122007c0bb84a50c0235140cd813f025609dc2f385be827f3a740b741378b92008c01880a50c62144c290812b016104b605580230b9200c405292310b32144c03f812b8256063c0c389df093238ba095c0ab1122187401781cd0efa478c24c8128803f007c6e681b31fd6473a052c0cd1cae0924602812b114241140fc805b213900c62e4883b0062092460e4031890a185c052803104ee02ac44880230016185c30f8e070efe13b401781cd00ba04a437286f70ca2311462f8e9705960cfc4ae8261061904a609489910b522ae2094c5a11015047e2d385a3157103ee0bd8a768193058c5e140b98dee1bb43848028804b0094011802f22461522012c1db004a20c203fc11502e501ae4e389bb1c1e270202fc055143d00a670787c50512477a008c02900222512014ce75142a16944ac400da17a0dec006400b80163a44014402d80460322014c00b0a36457c016800b0c0600a432980231dfa017c28d806b023e13fc6f08601230a0b6482e405f801600b4329835524f64504325805f062e06bc03f403182a63bf2016c02d00161b2477e83370bea00a4329806b055a214c73583b50c8a0894871402d8016194c30183370c5e17e47008167062d002e01884eb0ca60cdc31785ed005a0d5493d813f017206bc005402d806213ac01680290f86002c0d7809d045500c63d1802d8052194c01180fb005a)) (q (ReplayFast.packedGroup 6 0x47b42cc407b80f6083c584407b8012021458b80210c06001458380151626178457486050c562c0406691908013002405c858b000a0054046807b0012152c3158bdd01662f8c2b48bd5082e2f0c107807c811b01ec0048015011a028c2ae856917ba2f8c059c0b31712083c5e140b3807a1764143826523dd028e00a808d040e01ec004854b0c0618142c58bd52242105c8ce8b89007a3e34339871517de2f6c2c986d31749023600480b880fb09f45c49251007a3e345ed8ee31d9501ee00480050b162ed2006c195038d002600680050012083c5d3400d801a00140048b07002a2ec42bc854b16fe4b2c33d823f0ec602ca006c005001200542ed8bb08013152c00a807b0012175c2f08bdf0ad200542bc8bd3082e0014932808d007a3dd47cc867517b21a049288ef91659002603d854b002a0034143807d041e02cc00292650a961d7c3b287150cfa01dc7ba8009011a2e2c1ed8569170901f600682870a9601ec00a8bc101922f143af87650ad21c5433e8bbd258e00241ed400d8a9601ec00a82070c0a052400292650af2180c03e808d014608fc06487610eca1b7433e82b1258e30cc12b803b001903262a5858301561612051c00524ca028c059c5850b06181403c40a38ec21b740b582b2811b2e1c1078bc080fb00f47c691ef0cf60744446407b8c0a005458985e1029203942a581f70c0601ec00891a100fa160c50f8aeb0ec2187c36e877d0f0e371c376818d22ba0a14159407d85a23c44584407b802a2c4c2f080050c0618ac302858515d21d7c38a8b09041e2c0403d919107e609f4587925117de2c42010c5ef00221cfc72a401580fa239c00a80050c5602340648477054a0084051827c811714dc5b3407b960214dc586402187f2023404580c900420a9423b840300fa15e431485ed0c5601ec6b780b308ae2444060c535210502ce47380a280f7023406482a508ee16b403e88e7002a030403d80a3016501ee03e86290c0618ac31180d101aa372c069833f00f503564d78581136d034e3018dcb12a60b440be834d12dd03460fb85f30c5618144dc894f12c20b24308833f0642199a059c00500a62c9458f825916450086152807d002a001430185ef0c56125c0088dc1041609d42ce80211c3206ec0298b2501662c7a066cdc104e9032603e83f901920232045c3f9011a01f404580c98af217b42f7856d1ca9022e04682a501150306301801105e9023603e8579002a0232045c07d0116239c21080050c56188c03e8579002a044411f408b91ce0eec38e80ed0d9901f600a800500fa0fe4201840f01162f3c58b8bb517aa3e34339871521463d0c2a5846b08da2f847998be280fb01f42078b1681732c5c042c21d161101f603e854b000a17bc2f680b907f2100c207857317aa44845e78bb5054a0e7c06e8f750ce619ec38a86df07c22fbc2358bdb17c20244210808516ed02e600a840f171101f631185ed00fa193400a80b91076125c2078005162e2ed45c48bc917c22f8c06e803d050a066423781e8817317bc31185ed00fa193424888cf11b610dc00a8005081e2c5c5da8b89165e0b9483440b395ee1b4c59140a5961a2c3c58082011605024e0028bab175a2dfc1008b8c811b001411c407d8bde49f423a8015000a01f4045840f179e2c5c5da8b8901ba023407b8495086e01dc33a868120d22cbc46d8bdb07f2198c5ea408d800a103c5da8b17002a2e2406e807d01162ddc03b867b0dbe08e4042c005176a2f241b382850daa00bc5d28b2f053a03b4042408b811a2c340258b0080fb0fc42028015000a2c5c5da8b8917922f5406e803d00fa108441d8077086e113c33a8b2f0d0241a203ecb17007a00145da828516ee062c03e846517b649447328b2e80fb2c5c0028bb501ba01f40f840158806005200bcb9525190056045801507f215e40e785ef0bda005c587820f0ae6024c5814017802e2f2c2bc81cf0bde17b410785731726024e04985510261005e2bc81cf0c52180c3028f110166083c0c98041012604c405086c50206042c12b814f002d02865a08551166d024e30286030082064c00891590ae9005e1b288e7000a17cc3158131172a11dc0d38017175a15445c640178c0603747c7867b0dbe0ad4157857b050a0a0432b8a52802b0fe404580050c5218ac31180a1014a2ed45e78bd5007e0e7c00b816d002a2d7410780930cea3e32049c005176a03745ea85ef0bda15cc5cd92b717c6024c5d286fd20e5024e23b886b0cee00445bb81450101005e0028bb501ba180c107810317361b1412b8f8d01fa19d48398681174a024c1378b2e802b2f540598015041e2e6a00ac141000a2ed406e91b10ce600545f0869901fe005c7bf8be31e662f22059c5ef0bda45c2052c229011502860458229162d022e04584031775022e0458005174e2c245e280a117863e3c3398715251e0fe45de40a19612022c109800107f600145d380dd178a4adc5de408b800a022c207823c811711dc15280a10116028e07680ce81430a940de821307f200140508593174e2c245e18b271742096c14085dd17e10286105854b000a2e9c5848bbd177e00fc616408d807e00f45c1408780aa020203ec6290c56188c3028b1716ee05140a1816d01a22d7200fc71f0395001603e80050586085410c8bc311ce007c76b85ed0fc101f600f806b8bde) (ReplayFast.packedGroup 6 0x19c46e5802b0332000c11380050466086c5da8b891736102c20883ff050a01940da8bcf17ba2f5402580e508c2070c1cf81c91c92074c84b80fd027a2d72015c00f1c561e1435380150043000c2058003033601c430185ef0bda10441ff88c30326052c05a4015802a006e0078003000a1c9c07940158c5218ac00183ff0181003e0018005174e00245e1841107fe102c5e08bbd177603942f08c531ce21cbc22087688013105400140078bbe2f72001c007002a003c00d86030042000c2ef8b75028a021a001c021006e001c0028015001e499400d80090c0a00ac1148003172e2dd45a18ff102122d6c3b782f905fa050c04087eb0159000e31486030c56188c30285e10bb22ddc0b68b9b17c63fc40819193238a0424137809b16ba2e94835814300062f241dd8be08057008401b8007002a003c00d85df0c5218ac5ba8b87007a058c1b28535240a2d6a010c037001e006c004801500722e5c0108b43007e05c45c386c116590086021801b002a002401c8b97050600dc002800f24ca180c01d819300ee2f74339867b04521aac72886df170e0084082861302c60d941bc82af005e2f1c596909705ee05945b181010322079c0f481550a2e106c015849f0ecd010e004806a807f00149328603020605c412b83ad165900e600d85df000d00de00a801b000e177c5e04007800a003c0048045000e08d411e81cf0af218145b681490086020473a8924800f01143028149000a0054007926500360024301862b0c4600dc1418f1106ca0e5c1598073067e1b741648e7f1d063dd403b8007007600fc92c82e10c261b8c37683011d7e2d9c5998b712206040c175928a806f00149328b971e222da400285ef0c56188c1b28397006e01dc33d867d0dbe1cd47ea8789173a2e6410f8f32806f180c3028037007600fc01c803d166e2e4c5908b7b025e05a408187ef10ed01160028015001e499400d80090c061814022805306ca0de4039806104ae016c5c8828505661b7473f8c3300ee00ec02b405b8c06181414182b30dba39fc7418f75186601dc003803b00b62cd459e848905f604f45984061800a499403086290c56188c15a86dd0db239fc7418f75186601dc003803b00ae0a0c6fe805b166a2d0c59e822905f607ec0b68b31168a1314050405b9d5e05c458e84011651015e5908171166d014e7888045800a003c00d8009046a000430281490c52180c3158623008a06ac01d889b0b52104c49a40458c06181402b812f091205c412b81a9164d003e03d8af900b6014c586801b00122c0c1418065002a2c4c07286052206011458a800f1632118c03e84370872110c5888af7230a1ca48be8171099a2bf407e8109243e3902007c085002a2c4c0048b0300ca006c1418053161a016c03d8af9008a2c5458485ef0bda2c3c461845f021a3ccc57b8b0b02e2003c57f4085802a2c4c0048b0300ca006c1418053161a016c03d8af9008a12d458a407d9612016c00d800916060a0c00a8b1301ca123439986df05660d94788404588c207b457f817115ee110c022809680f7181402d814900360024581828300ca005458980e5246e004403e807b08c202146e5819903aa16ac0e040859612014c00486030bde17b42d681f3010901ee02d8605029248dc008807d1612014c004860300f619c4042c193162e0ff411480a480fb25040928ac480f7016c91b80110012001430185ef0bda18142c5856f047a16b4338807915d5016e00d80150bbe2c4a029c0151626006c02985e100fa2c5a029c01b00a6016c03d8af7010a00245818283002a2c4c072860305621b6c340808d03b2025421b843d10ee1afc58840958c56001403d80151626006c072805315ee016c042800916060a0c15886db0d021b8439a808d04f241fc726845d1632164c588408d8c0a180c4c2843701310216301825704b607d4582407b80a6495c03d801516264944588845d00a6006c0048b030506039430185e120fe0ac421b86dd251639c41d38b0f0aa22fba03ed25500a501ee928805300b6180c30282570405014e0048005231d006e00a800517622c1c932807b0cea1a043398009171a01f400d805316fe08e401e80050c0a10241fe8bab175a3cbc1cf8b2503be03f48be4053800a2e9c30185ef04522ed410f80b4803700540028bb1160e00245c6926500fa006c0028b2500f619d43408e7f0c52180c31581830eee3d740a880d904ae2eac21b8baf07523a1c46c928b1766014c23081dd1fa22ea200dc005002a2ec45838009171a499403e8005167201ec33986991cfe018400d8b4f184e3e1c5b0816516d5006e7c28005174e2ce43558b61242e0404074904117520a3c0c881fb1e9607bc5d98b9f00362eda03ec07b0cea1a043398061000a2e9c03e8b39028a05045b58b4f1f0a0214074904117520a3c0fd84b917650216314862b030501f600286030c0a440c03e8b2500723cbc04a8bab086e318203ec605000a45f40b8810916d6050c5a7407b800a180c302847317563dd4619807716fe2c9401d8b39174e040c88180a718c100860048015000a2c4c5cb8bb1170e499426b925a8013002403d82570c06008417a407b80123704042821d000a0024315807d04ea02345da8ba500f61b4c5c4408d8c06008470c408580fa001403d80091b822e9c5c086d3174101f600485ef1b82))) (q (q (ReplayFast.packedGroup 6 0x14c03b84831c2500361988251064e0c942fe9272800b01a40158331006200140bf805109b200d4193800d00d601dc2ca84b70029001638386548007000c0388069000900ae037807300ed000e30b8029009a011c013800f000618fc3208e6b1c12094c7e8802a80071b24198851b005a0c8c190825104a601740448547019e00cc04e8002805b0b54016805d87960f4c2aa402d85ae1b24198851b0a8e017418f802c80bb0cc4192808f0a3900ae30b914100520cc41298251011e008c2c985950ca2192418c8625001200ac02f8425019e017404e810f0305017e091805f1a6a014202fcdeb002a4592014c0290b0e012412680a709d6003c4508655002e017a029c07100d201e2022c631004a014c011804506a6052203ec0c3018e10a201fc03f0b4a00ea01bc0370b4a0092033c023009500160338019000901ee2668508800b1384002407989c6001203bc4e5000901d6218800480e710cc002407182ba0012037c4a7000901ae254800480d313a4002406789420012032c2a3036d018e19581a680c3149c0d0405fa4f6046202dcc15000d012e025814900b3168474880068033140c0024007800e006202bc00706510156003808080a7001c071404f800e04c2026c00711e5012e0038454804f001c0134049800e128a023c00705e901160038a868087001c4c94041800e269a01fc007137100f60038ae08077001c57a4037800e25ca012c00714b9006e0038a2a8023001c561400da16a0012003c00d1d2202ac00380551269001e0039123000e02ac0268ab8801b0094008800d0049004677e81cf1d32001a006c4f305dd001e0038e9100460f4427980078022008c02480ab0682003440c807500360cdc01b860f09d6001c00281351c561e143ac8068800f38ac3c287590efe1d0c39c8006806f02ac01180751c561e143ac877f0e861ce401b89cf017e00ea01bce2b0f0a1d6424390ad105213b401b401b8156003401180490caa006c007860e803702ac01189c70036270201dc0590009001e41384f10932047400340398ed6001201bc8fb0009006601c803b007a0bd401b8adb000a2bb400c8892806f00fc01b8a52807f008c4f18309007500f617a80bb094500ee25182f514a60b2c49b80a700762aec81e903907da001201dc937024a2aea00cc019157500e601189e2806f00a4163402d806600da001c003005900de0018174805f000c037402b800631a2010c00314a9007e0018370802f000c1b94015800646a2007c00319dd002e001862e8013000c300400789a644cc2874005803e032c2d08009002a008c0028a7513ae001c0058a4b027600bc1f7400b815e00a408a4007802a008c4eb800514ea003c00f8e9b0efa1e1c6e3813b000e002c5254007868a001c879400f803e00542c08a19000a29d42e880b0801300540118005003e073c007858114ea0024058400f839e044c00f80151cea003a004c01f0c12160450c89d70692002488a400b867a28640028a75005202bc0df905f031a275a002c01f001602bc00a80210056292c00b8acb0046275c165801f006e15fc50c8ac9069a148400281f7043d00de00f8e9b1c6243343bf811d039e1bdc03383ee80570b4400f4021802e0af400a801f05a209344508020802f005400f82d100fd005601580151d2213cc00b4015803e286c00a801f020e286a015c023005500be02f8312805727642d285a3128e30544e54021952e168c203401f9aae2b540b08c151536168c56a401b868a372c40d85d320f1005e2d282cc802b47ac1ce400f8b422862006c02313c9002637186e51b8e1c0c4098636800f18243798e31219a19ac2d9804704b23b32002d15d0c221bbc2d680f4800700240068003000e089c0024007800e000c1ff91210c52180c31586231786064c02781aa800b000c1ff840b000e00140078be2800b001c00183ff2242102c20880050c06064c10d804f002e06b459a8ef3167d003e0018bd5179e2e2410d820117350036004800f000e448400180050822102c00a819b01de06c400d8be316ba2ed45ee8bd5179e2f0c031828701ca117c62983791ce200345e4401b800601c43018605032630dc02080b5005e052a00ac0072242001400186290c56181400a801f00362f345d58b5516e22f2c2ec845f050e018c0c482050309007e0038003000a2edc5ef8b5f178a2de45eb80e508be062410d8e811739006e001800500362e9c10d82270125006e30180b5050e175c00f80e100362d5c2a681fd033e2b7200fc00316ea2dcc5b6845f073e1534113808b223d006e03185d7050e000c314862b01c206240fe8bd308c608140bc4015800e00145f18b5d176a2f745ea8bcf16ee0a1c231806301ca314c0c4801e801f0ffc00140078006003c1138003082a0014208801b0c06003c2f7840b0bda0ffc4618193176a0054003923680370024007802b0c0a000c8fc810b009e086c002841107fe102c00d8bcf176a2e245ee8b9b16ba2d945ea804b01ca0a0c0da839f08be197200dc5ef002a003c2f680030822102c1ff88c3001200ac302804f0102180c61b80412106006c010802f813e1a92015c003001e086c00a86290bde17b4315862302da10441ff840b118602840984015801e00540cd802b0022000c03886030c0a01e455e893913ca288c092814b0d523a4a015c00f0b5a) (ReplayFast.packedGroup 4 0x360008125000600dc6fb86e90e7a45bc004400b8006004402b80430b42016a004c019007100162d08024800701247488026800300a401384eb000a000400780030ca900160148005007a169402040058052000c01f8067000a0024008801b22f60152004c02900ce00242d28042801300140a6901f0e8a1cec8b78054800b01c40024001800600a4006833100624a0400580130186005400e817f00a230f405b820b00420c8c00b801f000217d42168088800301547578661016e013c00488e107d2000419d8082804300a400192810bfa136404483cb008d0076198800b002a0e0419186cb0bfe17e42fe807d0b2e120c2654015818600a4198842508f211ec61e838106461b2c82e4013800600a4006833125021c1c0c08051002a236c009809d004d00065428001003a155c7338cd280270cc401880130152018c16b81b2802b000c002807b0006003419892810e0e05fc02881810062005407580e70056007c3308003001a49dc18c833100a205fc0189281005a042402a8021009e3c944678065150a17d400084270a9e211a016c02f00da233c2cb85590ace08f2015c33100064a040068707214a157a00ac02900064a0405480630bfe018426c4005800601a40028091017a031406386b100a5001619880690016000c006800500ea)) (q (ReplayFast.packedGroup 1 0x13cc023804d03ad0006011804b09e6011c0038001008a001401d400780b2009c2d084f3000d001602a800b0002000c0068c15000e0014165903d0011) (ReplayFast.packedGroup 0 0x180010046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27711 : (runProg 6 (evenMask 217) (s27711,get4 s27711 0) p27711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h78 h79 h84 h91 h100 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4260,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z941 u20 20),(R Z5437 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1854 100),Z6788,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z194,Z4438,Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z5644 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z7043 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R Z4703 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z5974,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2438 107),Z7398,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3614⟩,⟨⟨(R u78 Z702 78),Z5260,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1642,(R Z6362 u28 28),Z1642,Z1642⟩,⟨Z2677,Z7667,Z2677,Z2677⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4302 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R (R Z5497 u91 91) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1895 u53 53),Z6886,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z290 78),Z4532,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1171 71),(R (R Z5736 u112 112) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7157,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3428⟩,⟨⟨Z450,(R (R Z4796 u76 76) u120 120),Z450,Z450⟩,⟨(R Z1495 u125 125),Z6050,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7446 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3661⟩,⟨⟨Z768,Z5291,Z768,Z768⟩,⟨(R u1 Z1666 1),(R Z6454 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7761 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4342 u91 91) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5536,Z1023,Z1023⟩,⟨(R u54 Z1936 54),Z6910,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3247⟩,⟨⟨(R u71 Z321 71),(R (R Z4584 u106 106) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R Z5781 u106 106) u124 124),Z1222,Z1222⟩,⟨(R u107 Z2226 107),(R Z7217 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3491⟩,⟨⟨Z548,(R (R Z4902 u76 76) u120 120),Z548,Z548⟩,⟨Z1554,Z6142,Z1554,Z1554⟩,⟨(R Z2607 u118 118),Z7506,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3733⟩,⟨⟨(R u65 Z845 65),Z5334,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u36 36),(R Z6550 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u117 Z2862 117),(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4382 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1083 54),(R Z5586 u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1986 7),Z6975,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3322⟩,⟨⟨(R u7 Z342 7),(R Z4670 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5850 u112 112) u120 120) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),Z7275,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3551⟩,⟨⟨(R Z651 u79 79),(R (R Z5220 u91 91) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1604 u79 79) u91 91),Z6250,(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2652,(R Z7590 u28 28),Z2652,Z2652⟩,Z3795⟩,⟨⟨Z899,(R Z5405 u120 120),Z899,Z899⟩,⟨(R Z1791 u43 43),Z6702,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2897,Z4222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4272,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),(R (R Z5454 u91 91) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6808 u28 28),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4447,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5651 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,(R Z7072 u28 28),Z2050,Z2050⟩,Z3380⟩,⟨⟨(R u65 Z415 65),(R (R Z4722 u120 120) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5990 u28 28),Z1447,Z1447⟩,⟨(R (R Z2451 u79 79) u112 112),Z7406,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3619⟩,⟨⟨(R u7 Z710 7),(R Z5266 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z6394,Z1649,Z1649⟩,⟨(R u84 Z2696 84),Z7712,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4310,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1011 84),(R Z5502 u91 91),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u117 Z1903 117),Z6890,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z3205 126)⟩,⟨⟨Z296,(R Z4546 u124 124),Z296,Z296⟩,⟨Z1182,Z5742,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7191,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3439⟩,⟨⟨(R Z461 u14 14),(R Z4832 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1499 u125 125),Z6066,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7452 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3670⟩,⟨⟨(R Z779 u14 14),Z5298,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1692 65),Z6498,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7776,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4350 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1053 117),(R Z5550 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,Z6921,Z1952,Z1952⟩,(R Z3258 u125 125)⟩,⟨⟨(R u71 Z328 71),Z4627,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z5823,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2235 107),Z7231,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3503⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5201 u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1560,Z6166,Z1560,Z1560⟩,⟨(R Z2612 u118 118),Z7520,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3750⟩,⟨⟨(R u65 Z854 65),(R Z5349 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1741 100),Z6594,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u117 Z2866 117),Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4402,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5602,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6983,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3328⟩,⟨⟨(R u71 Z362 71),(R Z4682 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1322,(R (R Z5860 u120 120) u124 124),Z1322,Z1322⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7285,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3569⟩,⟨⟨(R u78 Z683 78),(R Z5225 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6298,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z7595 u28 28),Z2658,Z2658⟩,Z3821⟩,⟨⟨(R u84 Z904 84),(R Z5410 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6737,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R u57 Z2947 57),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4283,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R (R Z5461 u91 91) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6840 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4462 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5712 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2057 100),Z7080,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3386⟩,⟨⟨(R u65 Z424 65),(R Z4730 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6006,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7415,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3635⟩,⟨⟨(R u7 Z719 7),(R (R Z5274 u106 106) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1653,Z6414,Z1653,Z1653⟩,⟨(R u117 Z2758 117),(R Z7735 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4318 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1015 84),Z5510,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u117 Z1911 117),Z6894,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3211⟩,⟨⟨(R u7 Z309 7),(R Z4566 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),(R Z5751 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7195,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3446⟩,⟨⟨Z493,(R Z4877 u76 76),Z493,Z493⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6102,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u54 Z2567 54),Z7473,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3692⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R Z5304 u120 120),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨(R u65 Z1701 65),Z6514,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2832,Z7790,Z2832,Z2832⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4359 u91 91) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1064 117),(R Z5574 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u118 118),Z6941,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3263 u125 125)⟩,⟨⟨Z334,(R Z4639 u120 120),Z334,Z334⟩,⟨(R u121 Z1270 121),(R Z5829 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7249 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3519⟩,⟨⟨Z618,Z5207,Z618,Z618⟩,⟨Z1574,(R Z6194 u28 28),Z1574,Z1574⟩,⟨Z2623,Z7547,Z2623,Z2623⟩,Z3757⟩,⟨⟨Z882,(R Z5370 u120 120),Z882,Z882⟩,⟨(R u100 Z1754 100),Z6630,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u54 Z2879 54),Z4199⟩⟩,⟨⟨⟨Z141,(R Z4411 u120 120),Z141,Z141⟩,⟨Z1114,(R (R Z5614 u106 106) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R Z6996 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3341⟩,⟨⟨(R u71 Z366 71),(R Z4687 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1337,(R Z5867 u120 120),Z1337,Z1337⟩,⟨Z2404,Z7309,Z2404,Z2404⟩,Z3575⟩,⟨⟨(R u78 Z689 78),(R Z5232 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1633,Z6318,Z1633,Z1633⟩,⟨Z2662,Z7636,Z2662,Z2662⟩,Z3825⟩,⟨⟨Z909,(R (R Z5421 u91 91) u106 106),Z909,Z909⟩,⟨(R u100 Z1845 100),(R Z6754 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2952 121),(R Z4242 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4292,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1003 84),(R Z5482 u91 91),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1871,(R Z6846 u28 28),Z1871,Z1871⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z271 u14 14),Z4523,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1163 71),(R Z5729 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z7132 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R u65 Z431 65),(R (R Z4782 u76 76) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1484,Z6026,Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z7424 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨(R u7 Z725 7),Z5286,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1657,Z6438,Z1657,Z1657⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7748 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4327 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1019 84),(R Z5518 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1925,Z6899,Z1925,Z1925⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4571 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R (R Z5776 u106 106) u120 120),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7203,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3471⟩,⟨⟨(R Z515 u43 43),(R Z4893 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1544 126),Z6126,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2579 54),Z7501,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3708⟩,⟨⟨(R u1 Z821 1),(R Z5312 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1712,(R Z6534 u28 28),Z1712,Z1712⟩,⟨(R Z2848 u53 53),Z7822,(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4367 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5579 u124 124),Z1077,Z1077⟩,⟨(R Z1976 u118 118),Z6959,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3318⟩,⟨⟨(R u7 Z338 7),(R Z4654 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u91 91),(R (R Z5840 u112 112) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2330,(R Z7255 u28 28),Z2330,Z2330⟩,Z3545⟩,⟨⟨(R u78 Z631 78),(R (R Z5212 u91 91) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1594,Z6210,Z1594,Z1594⟩,⟨Z2644,(R Z7568 u28 28),Z2644,Z2644⟩,Z3762⟩,⟨⟨(R u84 Z891 84),(R Z5394 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6654,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,Z2888,Z4212⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4419,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1126 u118 118),Z5638,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),Z7017,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3355⟩,⟨⟨(R u71 Z370 71),(R Z4698 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨(R Z2423 u43 43),Z7332,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3593⟩,⟨⟨(R u78 Z696 78),Z5241,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1638,Z6346,Z1638,Z1638⟩,⟨Z2666,(R Z7643 u28 28),Z2666,Z2666⟩,Z3840⟩,⟨⟨Z932,(R (R Z5428 u91 91) u120 120),Z932,Z932⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6783 u28 28),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u121 Z2957 121),(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4262,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),(R Z5438 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6791,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4439,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5645 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z7048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3375⟩,⟨⟨(R u1 Z396 1),(R Z4704 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),Z5978,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2439 107),(R Z7401 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3615⟩,⟨⟨(R u78 Z703 78),Z5262,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1643,Z6370,Z1643,Z1643⟩,⟨(R (R Z2689 u20 20) u36 36),Z7668,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4303 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R Z5498 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1897 u53 53),Z6887,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u78 Z291 78),Z4535,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1172 71),Z5738,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7176,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3430⟩,⟨⟨Z455,(R (R Z4807 u76 76) u91 91),Z455,Z455⟩,⟨(R Z1496 u125 125),Z6054,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2547 121),(R Z7448 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨Z775,(R Z5292 u112 112),Z775,Z775⟩,⟨(R u1 Z1669 1),Z6466,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7766 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z3967 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4346 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5539 u120 120),Z1044,Z1044⟩,⟨Z1937,Z6912,Z1937,Z1937⟩,Z3254⟩,⟨⟨(R u71 Z322 71),(R Z4586 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2232 107),Z7222,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3498⟩,⟨⟨Z551,Z5197,Z551,Z551⟩,⟨Z1555,Z6150,Z1555,Z1555⟩,⟨(R Z2608 u118 118),Z7510,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3735⟩,⟨⟨(R u65 Z847 65),(R Z5337 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1735 u36 36),(R Z6562 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u117 Z2863 117),(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4383 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5598 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6976,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3324⟩,⟨⟨(R u7 Z343 7),Z4674,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5854 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z7277,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3563⟩,⟨⟨(R u78 Z679 78),(R Z5221 u91 91),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6274,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2655,(R Z7591 u28 28),Z2655,Z2655⟩,Z3799⟩,⟨⟨(R u84 Z901 84),(R Z5406 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1792 100),Z6710,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u57 Z2940 57),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4274 u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R Z5456 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6818,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4450,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5652 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),Z7074,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3382⟩,⟨⟨(R u65 Z418 65),(R (R Z4723 u120 120) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5994,Z1461,Z1461⟩,⟨Z2463,Z7409,Z2463,Z2463⟩,Z3620⟩,⟨⟨(R u7 Z713 7),Z5267,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1650,Z6398,Z1650,Z1650⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7717,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4311,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1012 84),(R (R (R Z5506 u91 91) u120 120) u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u117 Z1905 117),(R Z6891 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z304 7),(R Z4547 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,(R Z5744 u120 120),Z1184,Z1184⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7192 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R u78 Z472 78),(R Z4853 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u126 Z1530 126),Z6074,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z7459,Z2560,Z2560⟩,Z3689⟩,⟨⟨(R Z780 u14 14),(R Z5300 u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1694 65),Z6502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7777,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4351 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1056 117),Z5560,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z6926,Z1954,Z1954⟩,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z329 71),Z4630,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5825 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2241 107),Z7233,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3505⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5202,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1564,Z6174,Z1564,Z1564⟩,⟨Z2613,(R Z7522 u28 28),Z2613,Z2613⟩,Z3753⟩,⟨⟨(R u65 Z856 65),Z5365,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z6602,Z1744,Z1744⟩,Z2868,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4403,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5605 u120 120),Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6990,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333⟩,⟨⟨(R u71 Z363 71),(R Z4683 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1326,(R Z5861 u120 120),Z1326,Z1326⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7286,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3570⟩,⟨⟨(R u78 Z685 78),Z5227,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6306,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7596 u28 28),Z2659,Z2659⟩,Z3822⟩,⟨⟨(R u84 Z905 84),(R (R Z5415 u120 120) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z6738 u28 28),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4286 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1000 84),(R (R Z5467 u91 91) u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1863 100),(R Z6841 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z268 u14 14),Z4466,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1149 7),(R (R Z5714 u106 106) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2069 100),(R Z7097 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3388⟩,⟨⟨(R u65 Z427 65),(R Z4776 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6010,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z7416,Z2507,Z2507⟩,Z3641⟩,⟨⟨(R u7 Z720 7),(R (R Z5275 u106 106) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,Z6418,Z1654,Z1654⟩,⟨(R u117 Z2761 117),(R Z7736 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4319 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1016 84),(R Z5511 u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u117 Z1914 117),Z6895,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3231⟩,⟨⟨(R u7 Z310 7),(R Z4567 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1207 u20 20),(R Z5752 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7197,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3447⟩,⟨⟨Z496,(R Z4889 u76 76),Z496,Z496⟩,⟨(R u126 Z1539 126),Z6110,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2572 54),Z7474,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3694⟩,⟨⟨Z811,(R Z5305 u124 124),Z811,Z811⟩,⟨(R u65 Z1703 65),Z6522,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2834,Z7797,Z2834,Z2834⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4362 u91 91) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),(R Z5575 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1973 u118 118),Z6947,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z335 7),(R Z4642 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R Z5830 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7250 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R Z620 u14 14),(R Z5208 u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1581,Z6198,Z1581,Z1581⟩,⟨Z2626,Z7550,Z2626,Z2626⟩,Z3758⟩,⟨⟨(R Z885 u20 20),(R Z5376 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,Z6634,Z1757,Z1757⟩,(R u54 Z2882 54),Z4200⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4412 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1119,(R Z5616 u106 106),Z1119,Z1119⟩,⟨(R u71 Z2010 71),Z7002,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3351⟩,⟨⟨(R u71 Z367 71),(R Z4688 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1339,(R Z5868 u124 124),Z1339,Z1339⟩,⟨Z2405,(R Z7310 u28 28),Z2405,Z2405⟩,Z3579⟩,⟨⟨(R u78 Z691 78),(R Z5233 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1634,Z6322,Z1634,Z1634⟩,⟨Z2663,Z7637,Z2663,Z2663⟩,Z3833⟩,⟨⟨Z910,(R Z5423 u91 91),Z910,Z910⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6769 u28 28),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u121 Z2953 121),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4294,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),(R (R Z5485 u91 91) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1882,(R Z6847 u28 28),Z1882,Z1882⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z287 78),(R Z4526 u112 112),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1165 71),(R Z5730 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z7135 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3424⟩,⟨⟨Z436,(R Z4783 u76 76),Z436,Z436⟩,⟨Z1485,Z6030,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7439,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩,⟨⟨Z758,Z5287,Z758,Z758⟩,⟨Z1658,Z6442,Z1658,Z1658⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7749 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3911⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4330 u91 91) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1020 84),(R Z5519 u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u54 Z1927 54),Z6900,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3243⟩,⟨⟨(R u7 Z317 7),(R (R Z4578 u106 106) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R (R Z5777 u106 106) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7205 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3472⟩,⟨⟨(R Z519 u43 43),(R (R Z4895 u76 76) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z6130 u28 28),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2590,(R Z7502 u28 28),Z2590,Z2590⟩,Z3710⟩,⟨⟨(R u1 Z823 1),(R Z5321 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R Z6538 u28 28),Z1720,Z1720⟩,⟨(R Z2849 u53 53),Z7826,(R Z2849 u53 53),(R Z2849 u53 53)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4370,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5580,Z1079,Z1079⟩,⟨Z1977,(R Z6961 u28 28),Z1977,Z1977⟩,Z3319⟩,⟨⟨(R u7 Z339 7),(R Z4655 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R (R Z5841 u112 112) u124 124),Z1288,Z1288⟩,⟨Z2332,(R Z7256 u28 28),Z2332,Z2332⟩,Z3546⟩,⟨⟨(R u78 Z632 78),(R Z5214 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1600 u79 79) u91 91),Z6214,(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2645,(R Z7578 u28 28),Z2645,Z2645⟩,Z3763⟩,⟨⟨(R u84 Z892 84),(R Z5397 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1788 u36 36),Z6666,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u54 Z2890 54),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4426,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1127 u118 118),(R Z5640 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),Z7020,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3357⟩,⟨⟨Z386,(R Z4699 u120 120),Z386,Z386⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨Z2425,Z7334,Z2425,Z2425⟩,Z3595⟩,⟨⟨(R u78 Z699 78),(R Z5244 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1639,Z6350,Z1639,Z1639⟩,⟨Z2667,(R Z7645 u28 28),Z2667,Z2667⟩,Z3854⟩,⟨⟨Z935,(R (R Z5429 u91 91) u124 124),Z935,Z935⟩,⟨(R u100 Z1850 100),Z6784,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u121 Z2961 121),(R Z4255 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4263,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5440 u91 91) u120 120),Z943,Z943⟩,⟨(R u100 Z1856 100),Z6794,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4442 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5646,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z7069,Z2030,Z2030⟩,Z3376⟩,⟨⟨(R u1 Z398 1),Z4707,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1431 84),Z5982,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2441,Z7403,Z2441,Z2441⟩,Z3616⟩,⟨⟨(R u78 Z704 78),Z5263,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1644,Z6374,Z1644,Z1644⟩,⟨(R (R Z2691 u20 20) u36 36),Z7671,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4306 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1009 84),(R (R Z5500 u91 91) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u117 Z1900 117),Z6888,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z3202 126)⟩,⟨⟨Z292,(R Z4542 u120 120),Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5740 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7188,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3433⟩,⟨⟨Z456,(R (R (R Z4810 u76 76) u91 91) u120 120),Z456,Z456⟩,⟨(R Z1497 u125 125),Z6058,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2548 121),(R Z7450 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨Z777,(R (R Z5295 u112 112) u120 120),Z777,Z777⟩,⟨(R u1 Z1672 1),Z6486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7768 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4347 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z5545 u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u54 Z1940 54),Z6918,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3255⟩,⟨⟨(R u71 Z325 71),(R Z4622 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u120 120),(R (R Z5787 u106 106) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2233 107),Z7227,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3500⟩,⟨⟨Z557,(R Z5198 u106 106),Z557,Z557⟩,⟨Z1557,Z6158,Z1557,Z1557⟩,⟨Z2610,Z7511,Z2610,Z2610⟩,Z3737⟩,⟨⟨(R u65 Z849 65),Z5341,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1736 u36 36),(R Z6566 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u117 Z2864 117),(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4384 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u54 Z1089 54),Z5600,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1990 7),Z6980,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326⟩,⟨⟨(R u7 Z344 7),Z4675,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1316,(R Z5855 u124 124),Z1316,Z1316⟩,⟨(R Z2346 u125 125),Z7278,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3564⟩,⟨⟨(R u78 Z680 78),Z5222,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1606,Z6286,Z1606,Z1606⟩,⟨Z2656,(R Z7592 u28 28),Z2656,Z2656⟩,Z3800⟩,⟨⟨(R u84 Z902 84),Z5407,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6713,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R u57 Z2941 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4275 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z997 84),(R Z5458 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1860 100),(R Z6819 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4458 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5709 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),Z7075,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R (R Z4724 u120 120) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5998,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7412,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3632⟩,⟨⟨(R u7 Z714 7),(R Z5269 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1651,Z6406,Z1651,Z1651⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7733 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4315 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1013 84),(R (R Z5507 u91 91) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1908,Z6892,Z1908,Z1908⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z305 7),(R Z4558 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R Z5745 u124 124),Z1197,Z1197⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7193,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R u78 Z483 78),(R (R Z4856 u76 76) u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 Z1533 126),Z6082,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2563,Z7463,Z2563,Z2563⟩,Z3690⟩,⟨⟨(R Z782 u14 14),(R Z5301 u124 124),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1695 65),Z6506,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z7780,Z2825,Z2825⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4357 u91 91) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1058 117),(R Z5563 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6933,Z1957,Z1957⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z332 71),Z4631,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5826 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z7241,Z2295,Z2295⟩,Z3506⟩,⟨⟨Z599,(R Z5205 u120 120),Z599,Z599⟩,⟨Z1566,Z6182,Z1566,Z1566⟩,⟨Z2619,Z7532,Z2619,Z2619⟩,Z3754⟩,⟨⟨Z859,(R Z5366 u112 112),Z859,Z859⟩,⟨(R u100 Z1750 100),Z6610,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2869,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4409 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,Z5607,Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R Z6992 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3337⟩,⟨⟨(R u71 Z364 71),(R Z4684 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1328,(R Z5862 u124 124),Z1328,Z1328⟩,⟨Z2401,Z7302,Z2401,Z2401⟩,Z3572⟩,⟨⟨(R u78 Z686 78),(R Z5228 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6310 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2660,Z7600,Z2660,Z2660⟩,Z3823⟩,⟨⟨(R u84 Z906 84),(R Z5416 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u107 Z1805 107),Z6749,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2949 121),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4290,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R (R (R Z5470 u91 91) u106 106) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6843 u28 28),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z269 u14 14),(R Z4515 u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R (R Z5715 u106 106) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7098,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R Z4778 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u61 61),Z6018,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2509 57),Z7418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R u7 Z722 7),(R Z5276 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1655,Z6422,Z1655,Z1655⟩,⟨(R u117 Z2764 117),(R Z7739 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4325 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),Z5515,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,Z6896,Z1919,Z1919⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z314 7),(R Z4568 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1208 u20 20),(R Z5762 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7200,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3449⟩,⟨⟨Z499,(R (R Z4891 u76 76) u120 120),Z499,Z499⟩,⟨(R u126 Z1541 126),Z6114,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2573 54),Z7489,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3696⟩,⟨⟨(R u1 Z814 1),(R (R Z5310 u120 120) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6526,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z7818,Z2842,Z2842⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4364 u91 91) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5576,Z1070,Z1070⟩,⟨(R Z1974 u118 118),Z6950,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u7 Z336 7),(R Z4644 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R Z5835 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7252 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R Z621 u14 14),(R Z5209 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1583,Z6202,Z1583,Z1583⟩,⟨Z2629,Z7551,Z2629,Z2629⟩,Z3759⟩,⟨⟨(R Z887 u20 20),(R (R Z5379 u106 106) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1763 u106 106),Z6646,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2884,Z4203⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4414 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1124 u118 118),Z5626,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),Z7007,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3352⟩,⟨⟨(R u71 Z368 71),Z4690,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1340,(R (R Z5872 u120 120) u124 124),Z1340,Z1340⟩,⟨Z2409,Z7320,Z2409,Z2409⟩,Z3589⟩,⟨⟨(R u78 Z692 78),Z5234,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1635,Z6330,Z1635,Z1635⟩,⟨Z2664,Z7641,Z2664,Z2664⟩,Z3835⟩,⟨⟨Z915,(R Z5425 u91 91),Z915,Z915⟩,⟨(R u100 Z1847 100),Z6780,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u121 Z2955 121),(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4295,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1005 84),(R Z5494 u91 91),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1893,Z6884,Z1893,Z1893⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z288 78),Z4530,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1167 71),Z5731,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),Z7138,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3425⟩,⟨⟨Z440,(R Z4788 u76 76),Z440,Z440⟩,⟨Z1487,Z6034,Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z7444 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨Z764,(R Z5289 u120 120),Z764,Z764⟩,⟨Z1659,Z6446,Z1659,Z1659⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7752 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4338 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1021 84),(R Z5532 u106 106),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1928,Z6905,Z1928,Z1928⟩,Z3245⟩,⟨⟨(R u71 Z318 71),(R (R Z4579 u106 106) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R Z5778 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7208,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3488⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z4896 u76 76) u124 124),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6134,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2596,Z7503,Z2596,Z2596⟩,Z3713⟩,⟨⟨(R u65 Z840 65),(R Z5322 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z6542 u28 28),Z1729,Z1729⟩,⟨Z2850,Z7831,Z2850,Z2850⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z87,Z4371,Z87,Z87⟩,⟨(R u54 Z1080 54),(R (R Z5584 u120 120) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1981 7),Z6971,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3320⟩,⟨⟨(R u7 Z340 7),(R (R Z4662 u112 112) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5844 u112 112) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z7272,Z2336,Z2336⟩,Z3547⟩,⟨⟨(R u78 Z635 78),(R Z5216 u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1602 u79 79) u91 91),Z6226,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2649,(R Z7588 u28 28),Z2649,Z2649⟩,Z3764⟩,⟨⟨(R u84 Z894 84),(R (R Z5400 u112 112) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6682,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u54 Z2891 54),(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4430 u106 106),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1128 u118 118),(R Z5641 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),Z7021,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨Z387,(R Z4700 u120 120),Z387,Z387⟩,⟨Z1361,Z5966,Z1361,Z1361⟩,⟨(R Z2426 u43 43),Z7377,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3609⟩,⟨⟨(R u78 Z700 78),Z5246,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1640,Z6354,Z1640,Z1640⟩,⟨Z2668,(R Z7650 u28 28),Z2668,Z2668⟩,Z3858⟩,⟨⟨(R Z938 u20 20),(R Z5432 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6785,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u121 Z2962 121),Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4271,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R (R Z5441 u91 91) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1857 100),(R Z6796 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3018⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4446,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5650 u120 120) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z7071,Z2044,Z2044⟩,Z3378⟩,⟨⟨(R u1 Z402 1),(R (R Z4721 u120 120) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z5986,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨(R u107 Z2444 107),Z7404,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3618⟩,⟨⟨(R u7 Z707 7),(R Z5265 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,Z6382,Z1646,Z1646⟩,⟨(R u100 Z2695 100),(R Z7690 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4308 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R (R Z5501 u91 91) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,Z6889,Z1902,Z1902⟩,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z293 78),(R Z4543 u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1175 71),(R Z5741 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z7189,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3437⟩,⟨⟨Z460,(R Z4820 u76 76),Z460,Z460⟩,⟨(R Z1498 u125 125),(R Z6062 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7451 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3666⟩,⟨⟨Z778,(R (R Z5296 u112 112) u124 124),Z778,Z778⟩,⟨(R u65 Z1689 65),(R Z6494 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7774,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4348 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),(R (R Z5548 u106 106) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1951,Z6920,Z1951,Z1951⟩,Z3257⟩,⟨⟨(R u71 Z326 71),Z4626,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5817 u112 112),Z1235,Z1235⟩,⟨(R u107 Z2234 107),(R Z7228 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3501⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5200,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1559,Z6162,Z1559,Z1559⟩,⟨(R Z2611 u118 118),Z7513,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3739⟩,⟨⟨(R u65 Z851 65),Z5346,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1739 100),Z6582,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u117 Z2865 117),Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4399,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5601 u112 112),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1992 7),Z6981,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3327⟩,⟨⟨(R u71 Z361 71),Z4676,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1317,Z5856,Z1317,Z1317⟩,⟨(R u126 Z2382 126),Z7280,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3566⟩,⟨⟨(R u78 Z682 78),Z5224,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1614,Z6294,Z1614,Z1614⟩,⟨Z2657,(R Z7594 u28 28),Z2657,Z2657⟩,Z3818⟩,⟨⟨(R u84 Z903 84),(R Z5409 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1794 100),Z6719,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2945 57),(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4282,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z5459 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z6839 u28 28),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4459 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5711 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),Z7077,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3385⟩,⟨⟨(R u65 Z422 65),(R Z4726 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6002,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7413 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u7 Z716 7),(R Z5271 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,(R Z6410 u28 28),Z1652,Z1652⟩,⟨(R u117 Z2757 117),(R Z7734 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4316 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1014 84),(R (R Z5508 u91 91) u124 124),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u117 Z1909 117),Z6893,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z4562 u106 106) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R (R Z5750 u120 120) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7194,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3445⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4857 u76 76) u124 124),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u126 Z1535 126),Z6094,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u54 Z2566 54),Z7469,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3691⟩,⟨⟨(R u78 Z798 78),Z5302,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1698 65),Z6510,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2830,Z7789,Z2830,Z2830⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4358 u91 91) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1062 117),Z5572,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z6936 u28 28),Z1963,Z1963⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4638 u120 120),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1268 121),Z5827,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,(R Z7248 u28 28),Z2310,Z2310⟩,Z3517⟩,⟨⟨Z615,(R Z5206 u124 124),Z615,Z615⟩,⟨Z1572,Z6190,Z1572,Z1572⟩,⟨Z2620,Z7534,Z2620,Z2620⟩,Z3756⟩,⟨⟨Z864,Z5367,Z864,Z864⟩,⟨(R u100 Z1751 100),Z6622,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R Z2876 u120 120),(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4410 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5611 u106 106),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z6994 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3339⟩,⟨⟨(R u71 Z365 71),(R Z4686 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1336,(R (R Z5866 u120 120) u124 124),Z1336,Z1336⟩,⟨Z2403,Z7308,Z2403,Z2403⟩,Z3574⟩,⟨⟨(R u78 Z687 78),Z5229,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6314,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2661,Z7634,Z2661,Z2661⟩,Z3824⟩,⟨⟨Z907,(R Z5420 u91 91),Z907,Z907⟩,⟨(R u107 Z1808 107),Z6753,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2951 121),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4291,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R (R Z5472 u91 91) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1867 100),(R Z6845 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z270,Z4521,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5726,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z7104,Z2083,Z2083⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R (R Z4781 u76 76) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1475,Z6022,Z1475,Z1475⟩,⟨(R u57 Z2521 57),Z7421,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩,⟨⟨(R u7 Z723 7),(R Z5285 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1656,Z6430,Z1656,Z1656⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7747 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨Z35,(R Z4326 u91 91),Z35,Z35⟩,⟨(R u84 Z1018 84),Z5516,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z4570 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),(R Z5774 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7201,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3469⟩,⟨⟨Z514,(R (R Z4892 u76 76) u124 124),Z514,Z514⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6118,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2576,(R Z7491 u28 28),Z2576,Z2576⟩,Z3707⟩,⟨⟨(R u1 Z817 1),(R Z5311 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z6530,Z1706,Z1706⟩,⟨Z2843,Z7820,Z2843,Z2843⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4366 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5578 u120 120),Z1076,Z1076⟩,⟨(R Z1975 u118 118),Z6957,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3317⟩,⟨⟨(R u7 Z337 7),(R Z4650 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5836 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,(R Z7254 u28 28),Z2325,Z2325⟩,Z3524⟩,⟨⟨Z625,(R Z5211 u91 91),Z625,Z625⟩,⟨Z1588,Z6206,Z1588,Z1588⟩,⟨Z2632,Z7567,Z2632,Z2632⟩,Z3760⟩,⟨⟨(R Z888 u20 20),Z5391,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1765,Z6650,Z1765,Z1765⟩,Z2885,Z4211⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4416 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1125 u118 118),(R Z5629 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),Z7016,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3353⟩,⟨⟨(R u71 Z369 71),Z4691,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1352,Z5954,Z1352,Z1352⟩,⟨Z2411,(R Z7322 u28 28),Z2411,Z2411⟩,Z3591⟩,⟨⟨(R u78 Z693 78),Z5236,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1637,Z6342,Z1637,Z1637⟩,⟨Z2665,Z7642,Z2665,Z2665⟩,Z3837⟩,⟨⟨Z917,(R Z5426 u91 91),Z917,Z917⟩,⟨(R u100 Z1848 100),Z6782,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u121 Z2956 121),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4301 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),(R (R Z5496 u91 91) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1894 u53 53),Z6885,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z289,Z4531,Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5735 u112 112) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z7155,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427⟩,⟨⟨Z444,(R Z4793 u76 76),Z444,Z444⟩,⟨Z1490,Z6046,Z1490,Z1490⟩,⟨(R u121 Z2542 121),(R Z7445 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨Z765,(R Z5290 u124 124),Z765,Z765⟩,⟨(R u1 Z1663 1),Z6450,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7753 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4339 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1022 84),Z5534,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1931,(R Z6907 u28 28),Z1931,Z1931⟩,Z3246⟩,⟨⟨(R u71 Z319 71),(R (R Z4582 u106 106) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),(R (R Z5780 u106 106) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7210,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3489⟩,⟨⟨Z547,(R (R (R Z4901 u76 76) u120 120) u124 124),Z547,Z547⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨Z2602,Z7505,Z2602,Z2602⟩,Z3715⟩,⟨⟨(R u65 Z843 65),(R (R Z5324 u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1730,(R Z6546 u28 28),Z1730,Z1730⟩,⟨(R Z2851 u53 53),Z7834,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R Z4038 u76 76) u120 120)⟩⟩,⟨⟨⟨Z88,Z4379,Z88,Z88⟩,⟨Z1082,(R Z5585 u120 120),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6973,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3321⟩,⟨⟨(R u7 Z341 7),(R (R Z4666 u112 112) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5845 u112 112) u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u125 125),Z7273,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3550⟩,⟨⟨Z644,(R (R Z5219 u91 91) u120 120),Z644,Z644⟩,⟨(R Z1603 u79 79),Z6230,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2651,(R Z7589 u28 28),Z2651,Z2651⟩,Z3793⟩,⟨⟨Z897,Z5403,Z897,Z897⟩,⟨(R (R Z1790 u36 36) u43 43),Z6686,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u54 Z2894 54),(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4431 u106 106),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1129,Z5642,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z7042,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R Z4702 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z5970,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2427 u43 43),Z7382,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3613⟩,⟨⟨(R u78 Z701 78),(R Z5258 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1641,Z6358,Z1641,Z1641⟩,⟨Z2671,Z7653,Z2671,Z2671⟩,Z3859⟩,⟨⟨(R Z940 u20 20),(R (R Z5433 u91 91) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6786,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u121 Z2963 121),Z4259⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27711 ok27711)
