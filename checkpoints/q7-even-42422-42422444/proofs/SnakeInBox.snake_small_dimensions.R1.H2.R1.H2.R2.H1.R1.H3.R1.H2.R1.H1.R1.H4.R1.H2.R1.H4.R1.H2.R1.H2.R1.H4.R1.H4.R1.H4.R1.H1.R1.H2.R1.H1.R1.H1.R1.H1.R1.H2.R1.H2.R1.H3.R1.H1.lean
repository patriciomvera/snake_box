import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s41649 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 7453250300183650320406) (lf 155653)) (node (lf 106113677910173) (lf 136348502523994) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575599) (lf 7822338320538517733428) (lf 12953575599) (lf 12953575599)) (node (lf 12765696389844703002650) (lf 666609718919331852) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 1155211) (lf 3309887) (lf 7453232293481722200100) (lf 1155211)) (node (lf 22542605918217) (lf 7896071240443822080028) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352519) (lf 126458065109076) (lf 5973352519) (lf 5973352519)) (node (lf 13134604255219358924836) (lf 5903651732698609958920) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 11879456905) (lf 3506539) (lf 7674728336952530599984) (lf 11879456905)) (node (lf 11068316686594672459788) (lf 8633995053186144632872) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707854107422429315212) (lf 9150639005135377612858) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411962027) (lf 8191237149027105013768) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 32437673631771) (lf 864785690750451719) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320592) (lf 8855301941074556616748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307530389) (lf 116554944168020) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085497268139327664) (lf 7969786150348663422988) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1335435) (lf 3195163) (lf 7674755344256643710998) (lf 1335435)) (node (lf 11208532131) (lf 1117024658043895920) (lf 11208532131) (lf 11208532131)) (node (lf 12953452704) (lf 1008905279020679220) (lf 12953452704) (lf 12953452704)) (node (lf 12913153249393488019486) (lf 1103492970520854566) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112710479093893) (lf 3342667) (lf 8560172045895129923620) (lf 112710479093893)) (node (lf 57727649128457) (lf 1053928081825939484) (lf 57727649128457) (lf 57727649128457)) (node (lf 12101532535098593296452) (lf 16643981402) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 127008828350631) (lf 8191075019440519381000) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013756563) (lf 3473779) (lf 7674755366246876266558) (lf 12013756563)) (node (lf 3288719399) (lf 1080956277062664232) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 9150539929242110165056) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 8560226073697495678984) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 15944730714125) (lf 13691314252) (lf 15944730714125) (lf 15944730714125)) (node (lf 93091568025196665124454420) (lf 8855392013067104190508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 9150639019429028773972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007251) (lf 7453178241490100633620) (lf 2007251) (lf 2007251)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 8191210137324945391642) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 8486276978811053899804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6778560579) (lf 112162668904506) (lf 6778560579) (lf 6778560579)) (node (lf 1585320401457315872) (lf 7453115184498247565320) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81605370723245044590002182) (lf 3408215) (lf 7674737338654227218470) (lf 81605370723245044590002182)) (node (lf 1044931881915957384) (lf 774711500924616744) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129206375243971) (lf 7527136375461634375738) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584161893) (lf 7305658325498614562824) (lf 7584161893) (lf 7584161893))) (node (node (lf 810733704834072708) (lf 3506557) (lf 8560199086184591867974) (lf 810733704834072708)) (node (lf 12819226791) (lf 8855247897879028072492) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 1053947873035321408) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 7674512144379207122956) (lf 16175194287) (lf 16175194287))) (node (node (lf 990879889489084556) (lf 15704612970) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576050203) (lf 1080958476085919788) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1117015860944044122) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 7674737328758622568468) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1368199) (lf 3309873) (lf 7453340377673756033056) (lf 1368199)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 6912925767) (lf 126456722931776) (lf 6912925767) (lf 6912925767)) (node (lf 1013431976446263456) (lf 8559955857719852957704) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187857) (lf 3473761) (lf 7674728333653995716650) (lf 1187857)) (node (lf 8633859947400709554314) (lf 131952670539816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 8634031091878768312378) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093864) (lf 7453277314084833198088) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 270359) (lf 11275395112) (lf 270359) (lf 270359)) (node (lf 106114751783081) (lf 7822257251347178405932) (lf 106114751783081) (lf 106114751783081)) (node (lf 6107603027) (lf 112156897656908) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792661942320) (lf 6272613637970259607564) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12819112095) (lf 1080969473014235200) (lf 12819112095) (lf 12819112095)) (node (lf 4094124077) (lf 131953475846196) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 9150639026026098540640) (lf 8120967257) (lf 8120967257)) (node (lf 16040845503) (lf 6051252714582900473878) (lf 16040845503) (lf 16040845503))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7674638250666331865110) (lf 286739)) (node (lf 123705863938193) (lf 126452897726564) (lf 123705863938193) (lf 123705863938193)) (node (lf 864796144299262110) (lf 8633995059783214399540) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305037) (lf 1103492969312894996) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3522881) (lf 7453250307880231714852) (lf 1155085)) (node (lf 57727649128487) (lf 8486367050803601473564) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973270537) (lf 14362034262) (lf 5973270537) (lf 5973270537)) (node (lf 57731273252903) (lf 6493947543058389352456) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14027202705) (lf 3260783) (lf 7674737344151785357360) (lf 14027202705)) (node (lf 130303739125925) (lf 954855486690852904) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 8265060184905422045248) (lf 5436465223) (lf 5436465223)) (node (lf 1071986469458690218) (lf 7674737322161552801800) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 85232590957989897410068490) (lf 12080734260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 121510599237829) (lf 1117009263874228308) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007735) (lf 8560226075896518934540) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597603) (lf 3326235) (lf 8781587010278994346006) (lf 1597603)) (node (lf 11476983971) (lf 7084306414808068325404) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1116991671688183860) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 1044953869060997208) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 7526974222789667537028) (lf 3457357) (lf 8560262117887677497380) (lf 7526974222789667537028)) (node (lf 128104447402149) (lf 8634085118581622439964) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 131956428636256) (lf 1663051) (lf 1663051)) (node (lf 1044962122311188646) (lf 6493992579054663139336) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 3557007381) (lf 3408249) (lf 8560262132181328658494) (lf 3557007381)) (node (lf 4228243499) (lf 9150638995239772962856) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 8634040102376557953088) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 8781695088973470040072) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10478020865789331144716) (lf 14362402902) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1098977826827436180) (lf 963864884968865836) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1117010363385856086) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 8560181047596826542106) (lf 11074117765)) (node (lf 99517145063587) (lf 98966515908636) (lf 99517145063587) (lf 99517145063587)) (node (lf 6778691653) (lf 123157785346106) (lf 6778691653) (lf 6778691653)) (node (lf 123710025212113) (lf 5682263782215928414216) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433745) (lf 3391835) (lf 8560199068592405823526) (lf 1433745)) (node (lf 58827831877675) (lf 8633850937998068514856) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576194228362) (lf 8265006138411358617658) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7047258153) (lf 8191102041038283653128) (lf 7047258153) (lf 7047258153))) (node (node (lf 954862087519248516) (lf 1105931) (lf 8560262136579375169606) (lf 954862087519248516)) (node (lf 26941055115281) (lf 112161729380396) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353743) (lf 8855491103254022799424) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 8781316788803793485836) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214846491) (lf 16644137080) (lf 2214846491) (lf 2214846491)) (node (lf 94905178115550791936065562) (lf 9150638997438796218412) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288983) (lf 136347495727194) (lf 6510288983) (lf 6510288983)) (node (lf 16712106216) (lf 7969903248337021779988) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 335881) (lf 3473717) (lf 8560172043696106668064) (lf 335881)) (node (lf 10847144907794660253702) (lf 136349911810076) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127007486173379) (lf 116561923440716) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181475939) (lf 6051207670890045292552) (lf 7181475939) (lf 7181475939))) (node (node (lf 5435957261) (lf 3375461) (lf 7674737340853250474026) (lf 5435957261)) (node (lf 1417261) (lf 7527136365566029725736) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1053944574500356154) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030076604459) (lf 8560081958509419560968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 729111) (lf 918826692289069096) (lf 729111) (lf 729111)) (node (lf 97318390276241) (lf 8486340038001930223660) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916691) (lf 9150593979034708475980) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107185) (lf 7305631306099873546252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14966579355) (lf 954875280517398604) (lf 14966579355) (lf 14966579355)) (node (lf 4362575901) (lf 8264979113515059462196) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 1080992560946430052) (lf 123709622509781) (lf 123709622509781)) (node (lf 15973728446) (lf 7969714098252183502870) (lf 15973728446) (lf 15973728446))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 7305793441184017317910) (lf 1138821)) (node (lf 1008894837821505680) (lf 136348502524004) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 35738356162593) (lf 954862083760619572) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832738461) (lf 1103492969715548186) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3293511) (lf 7453277329477995986980) (lf 42334217805837)) (node (lf 3288670245) (lf 8265060165114212745244) (lf 3288670245) (lf 3288670245)) (node (lf 5436383241) (lf 128657222615126) (lf 5436383241) (lf 5436383241)) (node (lf 131407277777123) (lf 8559982879317617229832) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1812127763) (lf 3375473) (lf 8191264192615101841456) (lf 1812127763)) (node (lf 130303739076749) (lf 9150548923247225389096) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 9150503900445091135552) (lf 6375989323) (lf 6375989323)) (node (lf 16175177963) (lf 8781541966586139164680) (lf 16175177963) (lf 16175177963))) (node (node (lf 6862900449933387776138) (lf 98965106933812) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12148170915) (lf 8855355984270085161004) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406084) (lf 8855446078252865290324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007715) (lf 7305586274501646270484) (lf 1007715) (lf 1007715)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 7231844337501482516506) (lf 1409359877)) (node (lf 15235113123) (lf 94568469331996) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1080962874132430900) (lf 15235326147) (lf 15235326147)) (node (lf 14967038111) (lf 5903588682303826657288) (lf 14967038111) (lf 14967038111))) (node (node (lf 253969) (lf 3342673) (lf 7969786164642314584102) (lf 253969)) (node (lf 97318121808009) (lf 1116978477548732444) (lf 97318121808009) (lf 97318121808009)) (node (lf 58829979639883) (lf 16107044964) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 7674584199774221926408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83418980840616371454885892) (lf 3506553) (lf 8560181070686570725444) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 7527082324569524437036) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1053947873035239488) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 6051198665889813790732) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 86322065875085) (lf 15033491552) (lf 86322065875085) (lf 86322065875085)) (node (lf 434217) (lf 1080958476085837868) (lf 434217) (lf 434217)) (node (lf 122609976631495) (lf 1053959967663226966) (lf 122609976631495) (lf 122609976631495)) (node (lf 958565) (lf 7453232284685629177876) (lf 958565) (lf 958565)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 8560199061995336056858) (lf 13221798021)) (node (lf 99517145063557) (lf 8486313007608072929308) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 131953878499386) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 6272559592575707807752) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695883) (lf 3539291) (lf 7231916403891613597738) (lf 1695883)) (node (lf 90068884532267569981440010) (lf 112161460944936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 9150449853951027707962) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032745) (lf 7231889363602151653384) (lf 8121032745) (lf 8121032745))) (node (node (lf 86871553228934) (lf 10470121500) (lf 8560262142076933308496) (lf 86871553228934)) (node (lf 62125695639569) (lf 123156845821996) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353681) (lf 8265096220299510841420) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 7453160222693544607756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080595991) (lf 1116994971229945914) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 112162266251316) (lf 105015911211163) (lf 105015911211163)) (node (lf 729175) (lf 1117021358502264922) (lf 729175) (lf 729175)) (node (lf 1007707) (lf 8560262109091584475156) (lf 1007707) (lf 1007707)))) (node (node (node (lf 92368171745412) (lf 3359035) (lf 8560181050895361425440) (lf 92368171745412)) (node (lf 783718705347707014) (lf 7896044218846057807900) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1035941177349128326) (lf 126457528238156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007331) (lf 7231799291609604079624) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 3506533) (lf 8191264189316566958122) (lf 3288604689)) (node (lf 33538124898341) (lf 864783494143279144) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301325) (lf 8634085135074296856634) (lf 121510062301325) (lf 121510062301325)) (node (lf 13355992207350703931434) (lf 7453340364479616499720) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 5972860937) (lf 92368305684520) (lf 5972860937) (lf 5972860937)) (node (lf 132503030833297) (lf 7527136367765052981292) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 1117004865827799116) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 7674584201973245181964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1318945) (lf 1117004866834595916) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 7822284277342989189172) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570708) (lf 9150666050922397696102) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293443) (lf 7453223278585886048278) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 8560172038198548529174) (lf 1204359)) (node (lf 1335331) (lf 1080990361923141643) (lf 1335331) (lf 1335331)) (node (lf 106115624206496) (lf 963869282344288308) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690034719) (lf 972865488294707232) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 95118293082253) (lf 3490121) (lf 7453340379872779288612) (lf 95118293082253)) (node (lf 7046766629) (lf 8855392004271011168284) (lf 7046766629) (lf 7046766629)) (node (lf 7047159889) (lf 819290) (lf 7047159889) (lf 7047159889)) (node (lf 131407277777063) (lf 7305631303900850290696) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3482023) (lf 7453367415764194721854) (lf 14161191059)) (node (lf 1062944631225090188) (lf 8855446054063609479208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 954868680830386240) (lf 7449862223) (lf 7449862223)) (node (lf 16175177901) (lf 8560199052099731406856) (lf 16175177901) (lf 16175177901))) (node (node (lf 837756402512576650) (lf 1116991672695062580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 837768498751226002) (lf 8265096202707324796972) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9003002018649834291348) (lf 1080980466318475348) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811059) (lf 5903651739295679725588) (lf 811059) (lf 811059)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 7453232287984164061210) (lf 4630618117)) (node (lf 29140078370853) (lf 7822194192156302082076) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 8855491096656953032756) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 6493884492663606050824) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 385031) (lf 3473749) (lf 7453367402570055188518) (lf 385031)) (node (lf 792726454291169416) (lf 94569274638376) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291233317385855918090) (lf 136354877866086) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584161895) (lf 8781388844198808289288) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516339626117) (lf 3391869) (lf 8560226106682844512324) (lf 99516339626117)) (node (lf 16040468655) (lf 8264952087519248678956) (lf 16040468655) (lf 16040468655)) (node (lf 6510223437) (lf 8634085138372831739968) (lf 6510223437) (lf 6510223437)) (node (lf 16175194343) (lf 7010429357724455305228) (lf 16175194343) (lf 16175194343))) (node (node (lf 121506840682637) (lf 15436144742) (lf 121506840682637) (lf 121506840682637)) (node (lf 991273) (lf 8855446056262632734764) (lf 991273) (lf 991273)) (node (lf 972895731106496662) (lf 123152013983834) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007253) (lf 7305793440084505690132) (lf 2007253) (lf 2007253)))) (node (node (node (lf 319495) (lf 3178801) (lf 7453223284083444187168) (lf 319495)) (node (lf 774711505958748292) (lf 105563585773596) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 116561454579844) (lf 117660629778496) (lf 116561454579844) (lf 116561454579844)) (node (lf 123709622460577) (lf 7453151213295266594824) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1433759) (lf 3342687) (lf 7453340383171314171946) (lf 1433759)) (node (lf 102816082649251) (lf 123156577386536) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495239061920104516) (lf 954865381624414266) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136904835915945) (lf 8560054936911655288840) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214780949) (lf 1080949681804935196) (lf 2214780949) (lf 2214780949)) (node (lf 91882494649641645491159056) (lf 131952938975276) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898670224) (lf 8855392030659290234956) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856716849) (lf 7010456379322219577356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375596055) (lf 1008911876090232839) (lf 6375596055) (lf 6375596055)) (node (lf 102816283967642) (lf 123157382692916) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288981) (lf 1080987063388242016) (lf 6510288981) (lf 6510288981)) (node (lf 2007277) (lf 7231817313704694988822) (lf 2007277) (lf 2007277)))) (node (node (node (lf 106507) (lf 3522875) (lf 7969930276531855818784) (lf 106507)) (node (lf 1035923583015338118) (lf 8855274910680699322396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436399685) (lf 117661971955796) (lf 5436399685) (lf 5436399685)) (node (lf 57731139018789) (lf 7969669054559328321544) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715085) (lf 3359083) (lf 8560262121186212380714) (lf 10805715085)) (node (lf 33538124849165) (lf 7896125290236420390952) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 1116994970223149114) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900334283) (lf 7305793433487435923464) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 729121) (lf 1116985075625295912) (lf 729121) (lf 729121)) (node (lf 132504104607889) (lf 8265006130714777223212) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308434414017740820) (lf 9150666036628746534988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587536) (lf 7453250294686092181516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6509830173) (lf 1117009264881107028) (lf 6509830173) (lf 6509830173)) (node (lf 1432179320012783646) (lf 8486367063997741006900) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136354476007638) (lf 891787500862357512) (lf 136354476007638) (lf 136354476007638)) (node (lf 3416479) (lf 7453232285785140805654) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 7674611229068567592982) (lf 286725)) (node (lf 123705863954589) (lf 136348770959450) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575583) (lf 918833286070501428) (lf 12953575583) (lf 12953575583)) (node (lf 12765696389844702937114) (lf 720652914045222924) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 1269899) (lf 3350935) (lf 7674593222366639472676) (lf 1269899)) (node (lf 57727112241189) (lf 864776896402423836) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094343) (lf 128657088397396) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 6051225685288554807304) (lf 1892455) (lf 1892455))) (node (node (lf 14026940553) (lf 3539307) (lf 7969876242132420296752) (lf 14026940553)) (node (lf 97318390292645) (lf 8855355982071061905448) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 9150666026733141884986) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411765419) (lf 8560172030501967134728) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 50031738724379) (lf 1035922479140667403) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 9150449846254446313516) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 121510330785989) (lf 1035944469373599828) (lf 121510330785989) (lf 121510330785989)) (node (lf 958563) (lf 8560081960708442816524) (lf 958563) (lf 958563)))) (node (node (node (lf 1597579) (lf 3244315) (lf 7969903249436533407766) (lf 1597579)) (node (lf 11476967587) (lf 1117024658312331376) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 98962758123572) (lf 1597507) (lf 1597507)) (node (lf 12913148743045081579550) (lf 1103492970789290026) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112711552835717) (lf 3375437) (lf 7674737337554715590692) (lf 112711552835717)) (node (lf 7046766601) (lf 1080949679992815644) (lf 7046766601) (lf 7046766601)) (node (lf 12101532535097922191368) (lf 15033204832) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 131407143297191) (lf 8560009900915381501960) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3506547) (lf 7969903271426765963326) (lf 14161240211)) (node (lf 4228259887) (lf 1116985074618499112) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 963875879414054976) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929839) (lf 8781587002582412951560) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 18143888187405) (lf 13691347020) (lf 18143888187405) (lf 18143888187405)) (node (lf 99517816152213) (lf 9150539918246993887276) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 9150666041026793046100) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007219) (lf 7674539170375017906196) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 7453367395972985421850) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 8633850931400998748188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042021443) (lf 116560715481146) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457250336) (lf 7674476113383164837896) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187979) (lf 3473751) (lf 7674755353052736733222) (lf 1187979)) (node (lf 1044931881915941000) (lf 8264916056523206393896) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129206509461699) (lf 7822284280641524072506) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454227497) (lf 7453232278088559411208) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 954848892909928580) (lf 3539325) (lf 8781560015069509140550) (lf 954848892909928580)) (node (lf 16040452263) (lf 9150395803058917769260) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 1080969471202197568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16040943847) (lf 7969660049559096819724) (lf 16040943847) (lf 16040943847))) (node (node (lf 990878240020267148) (lf 16107233392) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558541550665770) (lf 1116987273641754668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973401685) (lf 126450683117658) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 7969885233938512265236) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 3326257) (lf 7305793446681575456800) (lf 1630343)) (node (lf 10846892702916925472774) (lf 10469802012) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 47834057990211) (lf 128655746220096) (lf 47834057990211) (lf 47834057990211)) (node (lf 1013430876934635680) (lf 8781316786604770230280) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1140957193) (lf 3490145) (lf 7969876238833885413418) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 136350717116456) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301387) (lf 8855392020763685584954) (lf 121510062301387) (lf 121510062301387)) (node (lf 1117024664621465768) (lf 7674638242969750470664) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5972959255) (lf 11275427880) (lf 5972959255) (lf 5972959255)) (node (lf 132503030849705) (lf 837764094731173932) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107619411) (lf 1053954470105006156) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792259289136) (lf 6493974566855176880140) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14966595743) (lf 1116998269764829248) (lf 14966595743) (lf 14966595743)) (node (lf 4094124061) (lf 136351522422836) (lf 4094124061) (lf 4094124061)) (node (lf 794713) (lf 9150666047623862812768) (lf 794713) (lf 794713)) (node (lf 1949918) (lf 7231844335302459260950) (lf 1949918) (lf 1949918))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 8781442895090918227990) (lf 548899)) (node (lf 123708011454621) (lf 126450683117579) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 9150503893848021368884) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1103492969447112726) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 3547567) (lf 7674611236765148987428) (lf 24740957921293)) (node (lf 2751782921) (lf 8633941003393546321948) (lf 2751782921) (lf 2751782921)) (node (lf 7047012361) (lf 123159664394326) (lf 7047012361) (lf 7047012361)) (node (lf 61029808136231) (lf 7231817306008113594376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 8560181059691454447664) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 8634031081983163662376) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 918839883811356736) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458493610) (lf 7969885227341442498568) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 87421711769747) (lf 864790093561856052) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959840803) (lf 918828888695078956) (lf 3959840803) (lf 3959840803)) (node (lf 121510599237781) (lf 1008922871475208276) (lf 121510599237781) (lf 121510599237781)) (node (lf 974947) (lf 5682272796012252938260) (lf 974947) (lf 974947)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 8560262110191096102934) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8264898035527627112476) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 8486511179185817124916) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 5460866824533992112136) (lf 15101321423) (lf 15101321423))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 7453250308979743342630) (lf 7527046280383705464964)) (node (lf 97318121824393) (lf 9150593952646429409308) (lf 97318121824393) (lf 97318121824393)) (node (lf 50033081294923) (lf 136354475212896) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071984270166769830) (lf 7231862342004387381256) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5704491029) (lf 3424633) (lf 8781695118660283990078) (lf 5704491029)) (node (lf 7449468971) (lf 9150666016837537234984) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 9150548936441364922432) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143666798638) (lf 5534689831825006821388) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10478020867438799912972) (lf 14362435670) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 134152566636692) (lf 1008900880974168108) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881991) (lf 8634085150467459645526) (lf 122610110881991) (lf 122610110881991)) (node (lf 134155586912434) (lf 7305631310497920057364) (lf 134155586912434) (lf 134155586912434)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 7674755346455666966554) (lf 13221601413)) (node (lf 99517413499043) (lf 6862999529118679597084) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778560517) (lf 12483067962) (lf 6778560517) (lf 6778560517)) (node (lf 123710025212065) (lf 5903624711100845686792) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1695889) (lf 3440987) (lf 7969930279830390702118) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 98967321215016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053954476615417994) (lf 864793389747929146) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121098345) (lf 8560036922513145774088) (lf 8121098345) (lf 8121098345))) (node (node (lf 5838659603) (lf 126452897726475) (lf 8560289158177139441734) (lf 5838659603)) (node (lf 62125695672361) (lf 116559775957036) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 9150639008433912496192) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943791) (lf 5682272791614206427148) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214846487) (lf 1035930175722176523) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124557991190806554) (lf 9150666019036560490540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 1053968763756265562) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712106200) (lf 8191264177221939052564) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 756683911430455428) (lf 3178809) (lf 7453376406470775062560) (lf 756683911430455428)) (node (lf 10847144907794593103878) (lf 7084387479601361141788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044291) (lf 13690945612) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731785) (lf 3391845) (lf 8781541985277836836906) (lf 2214731785)) (node (lf 26941055131685) (lf 7822284270745919422504) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1080966172667232314) (lf 121510062301381) (lf 121510062301381)) (node (lf 13355992209000575549514) (lf 8781442887394336833544) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 2214764553) (lf 954855489039663144) (lf 2214764553) (lf 2214764553)) (node (lf 132503030833321) (lf 8633913990591875072044) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 1035940071327170636) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 7453205258689818394636) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12819095703) (lf 112159246549068) (lf 12819095703) (lf 12819095703)) (node (lf 4094074925) (lf 8486340042399976734772) (lf 4094074925) (lf 4094074925)) (node (lf 136903762043093) (lf 1117021358502264932) (lf 136903762043093) (lf 136903762043093)) (node (lf 15973728446) (lf 8191075027137100775446) (lf 15973728446) (lf 15973728446))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 7453367393773962166294) (lf 1204357)) (node (lf 1008911880453079196) (lf 136348770959460) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362477601) (lf 8634031088580233429044) (lf 4362477601) (lf 4362477601)) (node (lf 1008927826794610844) (lf 999883787524096026) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 7674638258362913259556) (lf 80999653353768227677749252)) (node (lf 26940786647049) (lf 8855355975473992138780) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047159877) (lf 131955757547606) (lf 7047159877) (lf 7047159877)) (node (lf 128108608643271) (lf 6051252706886319079432) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10134659219) (lf 3408241) (lf 8560199074089963962416) (lf 10134659219)) (node (lf 792728653582860428) (lf 92365688356904) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 7896161332227578953792) (lf 7449731147) (lf 7449731147)) (node (lf 15906726093) (lf 7674755336560062316552) (lf 15906726093) (lf 15906726093))) (node (node (lf 711654513434574986) (lf 98965375451188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12148170899) (lf 9150503889449974857772) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 9150593983432754987092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007699) (lf 7453160227091591118868) (lf 1007699) (lf 1007699)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 7305631313796454940698) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 6862963500321660567580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1116991671688265780) (lf 13624729795) (lf 13624729795)) (node (lf 1008928926440472734) (lf 6051162634893771505672) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 385041) (lf 3375445) (lf 8560081975002093977638) (lf 385041)) (node (lf 128104984289445) (lf 9150620974244193681436) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829979607107) (lf 16643981412) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755045) (lf 7969732104954111623176) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 99516339626131) (lf 3187075) (lf 7674755369545411149892) (lf 99516339626131)) (node (lf 11879702699) (lf 7822230229749414133804) (lf 11879702699) (lf 11879702699)) (node (lf 5436465229) (lf 1080969471202115648) (lf 5436465229) (lf 5436465229)) (node (lf 16175194347) (lf 6124985642184786214924) (lf 16175194347) (lf 16175194347))) (node (node (lf 121506572230805) (lf 15033524320) (lf 121506572230805) (lf 121506572230805)) (node (lf 991285) (lf 1116987273641672748) (lf 991285) (lf 991285)) (node (lf 122609976533143) (lf 1117010363385938006) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 7453250299084138692628) (lf 958549) (lf 958549)))) (node (node (node (lf 1105927) (lf 3326251) (lf 8781559990880253329434) (lf 1105927)) (node (lf 99517413499013) (lf 8855247889082935050268) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561924366530) (lf 136351925076026) (lf 116561924366530) (lf 116561924366530)) (node (lf 123709890961617) (lf 6493920521460625080328) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1302663) (lf 3244383) (lf 7453277332776530870314) (lf 1302663)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 7822338323837052616762) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487820840) (lf 7453250292487068925960) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 963857191810515078) (lf 918820095219302428) (lf 8781623070961850581072) (lf 963857191810515078)) (node (lf 91880723694654925561987088) (lf 11543543852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898670284) (lf 954875277900152908) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 7674521151578461880332) (lf 1974385) (lf 1974385))) (node (node (lf 4228112411) (lf 1116994971498381370) (lf 4228112411) (lf 4228112411)) (node (lf 104466155454634) (lf 116560312827956) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901719) (lf 1117024657037197402) (lf 8120901719) (lf 8120901719)) (node (lf 1007675) (lf 5903651740395191353366) (lf 1007675) (lf 1007675)))) (node (node (node (lf 92368641532038) (lf 3440955) (lf 7674755349754201849888) (lf 92368641532038)) (node (lf 8486285992611741450374) (lf 8264979100320919928860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 128656551526476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772442819) (lf 7305586267904576503816) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436088337) (lf 3539301) (lf 8560199070791429079082) (lf 5436088337)) (node (lf 24741897609229) (lf 8633941009990616088616) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 1035930175722520634) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407546245347) (lf 7674701293364533772296) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 729109) (lf 1080956277062172679) (lf 729109) (lf 729109)) (node (lf 106114751733905) (lf 7822284272944942678060) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308436063486623812) (lf 8855473095452583051340) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507057856689) (lf 7969732107153134878732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214846493) (lf 1117004867103031372) (lf 2214846493) (lf 2214846493)) (node (lf 11732417495893935505438) (lf 864790090541957172) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123159866687700) (lf 9150666053121420951658) (lf 123159866687700) (lf 123159866687700)) (node (lf 3318163) (lf 8781388851895389683734) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 7674737329858134196246) (lf 1335431)) (node (lf 2617548835) (lf 1117019160754192486) (lf 2617548835) (lf 2617548835)) (node (lf 12953567408) (lf 963869283015376948) (lf 12953567408) (lf 12953567408)) (node (lf 52232909938767) (lf 972865488697360416) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112710479126669) (lf 3195211) (lf 7305793448880598712356) (lf 112710479126669)) (node (lf 57727112224777) (lf 9150539909450900865052) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973352457) (lf 15435874394) (lf 5973352457) (lf 5973352457)) (node (lf 128108608413863) (lf 7453205256490795139080) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 3506545) (lf 7674728344649111994430) (lf 10403111059)) (node (lf 1062946280693858444) (lf 9150593959243499175976) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 8486457142587358347328) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 8781559980984648679432) (lf 15906480301) (lf 15906480301))) (node (node (lf 1286173) (lf 12483387450) (lf 1286173) (lf 1286173)) (node (lf 1482805) (lf 954857685714108460) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1117009263874310228) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 7010456383720266088468) (lf 679987) (lf 679987)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 7453250302382673575962) (lf 2483200005)) (node (lf 55528357437477) (lf 7895981168451274506268) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 9150639001836842729524) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 7010393326728413020168) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3490133) (lf 7674728331454972461094) (lf 385055)) (node (lf 1044931881915957412) (lf 7527046293573482151976) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99740291233317385788735498) (lf 131957099724906) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121032807) (lf 6272640657369000624136) (lf 8121032807) (lf 8121032807))) (node (node (lf 117108525670533) (lf 3416479) (lf 8560262135479863541828) (lf 117108525670533)) (node (lf 11745452199) (lf 810742497637990444) (lf 11745452199) (lf 11745452199)) (node (lf 7583965261) (lf 8855446067257749012544) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 7231790286609372577804) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 121506572181645) (lf 15704342535) (lf 121506572181645) (lf 121506572181645)) (node (lf 1405189058732654632) (lf 9150593961442522431532) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 999917878962077846) (lf 1035951066443415642) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2007221) (lf 7453367392674450538516) (lf 2007221) (lf 2007221)))) (node (node (node (lf 581639) (lf 3211569) (lf 7453232291282698944544) (lf 581639)) (node (lf 810740302977712260) (lf 112160655638556) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 116561924366468) (lf 12885639232) (lf 116561924366468) (lf 116561924366468)) (node (lf 1013431976714764496) (lf 7674512142180183867400) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1695903) (lf 3375457) (lf 8560145027595900534826) (lf 1695903)) (node (lf 129205167055019) (lf 11275108392) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104460) (lf 8265096210403906191418) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905372803241) (lf 8781415865796572561416) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1543675913) (lf 1116978478555529244) (lf 1543675913) (lf 1543675913)) (node (lf 97318524526761) (lf 136350985551916) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898653840) (lf 9150539935839179931724) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129454063665) (lf 7231817308207136849932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858207) (lf 105562445217856) (lf 6375858207) (lf 6375858207)) (node (lf 855786745484361882) (lf 12080414772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901717) (lf 1117015860944076896) (lf 8120901717) (lf 8120901717)) (node (lf 2007261) (lf 7305604289999667413014) (lf 2007261) (lf 2007261)))) (node (node (node (lf 221195) (lf 3211583) (lf 8191291205416773091360) (lf 221195)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 5973270597) (lf 14227816532) (lf 5973270597) (lf 5973270597)) (node (lf 13134604255219359170628) (lf 8191029983444245594120) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 11879456909) (lf 3391851) (lf 7453340386469849055280) (lf 11879456909)) (node (lf 11068316686594672508964) (lf 918826689000734760) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8117504253868195217548) (lf 8855473085556978401338) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900334251) (lf 7453367386077380771848) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 729097) (lf 810742499986800684) (lf 729097) (lf 729097)) (node (lf 7084346957107568115856) (lf 864785693166534700) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12544308436063486509076) (lf 8265105231896812109908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1085498367919587504) (lf 7969759128750899150860) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 53328528777233) (lf 1117009265149542484) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405487) (lf 8633941016587685855284) (lf 106115691405487) (lf 106115691405487)) (node (lf 136354476007636) (lf 1103492968507588616) (lf 136354476007636) (lf 136354476007636)) (node (lf 3482023) (lf 7674593214670058078230) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 7231916392896497319958) (lf 155659)) (node (lf 123708011454623) (lf 1035951066443415563) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 8265060178308352278580) (lf 12819325103) (lf 12819325103)) (node (lf 12765696388194831515674) (lf 720652914447876108) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1400971) (lf 3408193) (lf 7969741127546529169444) (lf 1400971)) (node (lf 3288670247) (lf 8265006121918684200988) (lf 3288670247) (lf 3288670247)) (node (lf 5436399625) (lf 131955623329876) (lf 5436399625) (lf 5436399625)) (node (lf 61029942616135) (lf 6125012661583527231496) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879587985) (lf 3162479) (lf 8560172052492199690288) (lf 11879587985)) (node (lf 97318390292621) (lf 9150503887250951602216) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 7822338327135587500096) (lf 1695823) (lf 1695823)) (node (lf 129207851638955) (lf 8781532959386884407304) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 85231410240267290920763402) (lf 1116987274648551468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855301943827363070096) (lf 7822338316140471222316) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 121510330785941) (lf 1053958868151517268) (lf 121510330785941) (lf 121510330785941)) (node (lf 958547) (lf 7453340366678639755276) (lf 958547) (lf 958547)))) (node (node (node (lf 1335443) (lf 3277083) (lf 8191264178321450680342) (lf 1335443)) (node (lf 12013838499) (lf 6346436651858344083484) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1053941275965472820) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 1071953476190060592) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552966797) (lf 3391821) (lf 7674755351953225105444) (lf 112711552966797)) (node (lf 97318121824421) (lf 1008892085149630492) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101532535098593296392) (lf 126458870415456) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1071984270166999238) (lf 6125057697579801018376) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 8191264200311683235902) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 9150620980841263448104) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 8265105220901695832128) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 8560262102494514708488) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10478020867438799962132) (lf 14228185172) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 134152566751396) (lf 963864884297777196) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610110882003) (lf 1035945568885227606) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 6493974571253223391252) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 7674728324857902694426) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 8855211860285916020764) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5704884293) (lf 117660227125306) (lf 5704884293) (lf 5704884293)) (node (lf 1585320401054597152) (lf 7969624018563054534664) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1187975) (lf 3490135) (lf 7969903258232626429990) (lf 1187975)) (node (lf 1400875) (lf 774711501595705384) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 7896071256936496496698) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032805) (lf 7674593206973476683784) (lf 8121032805) (lf 8121032805))) (node (node (lf 954862087519248530) (lf 3383707) (lf 7969930297422576746566) (lf 954862087519248530)) (node (lf 16040583343) (lf 102266124582956) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1116998268758032448) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411994831) (lf 8191020978444014092300) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 990879889489035404) (lf 16107266160) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 94905178124558541550665754) (lf 9150620983040286703660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 128649974808666) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466164312) (lf 8560181044298291658772) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1122313) (lf 3391797) (lf 7453367399271520305184) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 128653330300956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 131954281152576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 5682272789415183171592) (lf 1859683) (lf 1859683))) (node (node (lf 2214731789) (lf 3514795) (lf 8560172049193664806954) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 7084387486198430908456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 9150539925943575281722) (lf 130306155323595) (lf 130306155323595)) (node (lf 136355549880488) (lf 7969786148149640167432) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 188425) (lf 864783496492089384) (lf 188425) (lf 188425)) (node (lf 132504104607919) (lf 8264979109117012951084) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 1117004865827717196) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107241) (lf 7010483400919983849484) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579287) (lf 1116998270033264704) (lf 10671579287) (lf 10671579287)) (node (lf 4362575925) (lf 7527109350565335220276) (lf 4362575925) (lf 4362575925)) (node (lf 8120967257) (lf 1080990361923141732) (lf 8120967257) (lf 8120967257)) (node (lf 1949886) (lf 7453205264187376533526) (lf 1949886) (lf 1949886))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 7453340372176197894166) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 131950455947364) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592305) (lf 954862083089530932) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 936831193717538838) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957888517) (lf 3227975) (lf 7969759141945038684196) (lf 24740957888517)) (node (lf 7046766631) (lf 8855301932278463594524) (lf 7046766631) (lf 7046766631)) (node (lf 5973352517) (lf 14362116182) (lf 5973352517) (lf 5973352517)) (node (lf 108203214782563847118798918) (lf 7453178234893030866952) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1204243) (lf 3309935) (lf 7674755358550294872112) (lf 1204243)) (node (lf 130304007577765) (lf 8855392010868080934952) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 8633995066380284166208) (lf 7449747535) (lf 7449747535)) (node (lf 1062978719843958954) (lf 8191246156226359771144) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 102815008792731) (lf 864790093830291508) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840787) (lf 8486421102795223040044) (lf 3959840787) (lf 3959840787)) (node (lf 119311307415701) (lf 8486511196778003169364) (lf 119311307415701) (lf 119311307415701)) (node (lf 974931) (lf 5903633724897170210836) (lf 974931) (lf 974931)))) (node (node (node (lf 1089541) (lf 3391773) (lf 6493974574551758274586) (lf 1089541)) (node (lf 15235080355) (lf 9150341751067296202780) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8855446060660679245876) (lf 13624713411) (lf 13624713411)) (node (lf 15101321375) (lf 5534653800828964536328) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980976582794) (lf 3539277) (lf 7231916401692590342182) (lf 7527046286980976582794)) (node (lf 128104984289447) (lf 1053928081826021404) (lf 128104984289447) (lf 128104984289447)) (node (lf 50032947060803) (lf 15435874404) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071983720075411622) (lf 7305649318299359805448) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5704687637) (lf 3449251) (lf 7674737355146901635140) (lf 5704687637)) (node (lf 4228243495) (lf 98967589650476) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1008911876090445888) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 5682263784414951669772) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88521223397525) (lf 1106010) (lf 88521223397525) (lf 88521223397525)) (node (lf 532533) (lf 94564711612460) (lf 532533) (lf 532533)) (node (lf 122610110881943) (lf 8855446079352376918102) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 7453205263087864905748) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 7969903251635556663322) (lf 11074183301)) (node (lf 99517413531813) (lf 7527082315773431414812) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042086981) (lf 126456320278586) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179345) (lf 6051198663690790535176) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1302667) (lf 3473755) (lf 8560226090190170095654) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 102265856147496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 8633941019886220738618) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642281) (lf 8781397851398063046664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5838725143) (lf 810733703893778460) (lf 7969930299621600002122) (lf 5838725143)) (node (lf 62126769446957) (lf 117659287601196) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556881) (lf 9150666030031676768320) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040911055) (lf 5903633720499123699724) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228128799) (lf 1053944576446644282) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 102266661453876) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288983) (lf 1117019159478976602) (lf 6510288983) (lf 6510288983)) (node (lf 136905574121688) (lf 8191291198819703324692) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 79174032212100) (lf 3227961) (lf 7674737335355692335136) (lf 79174032212100)) (node (lf 127004935774371) (lf 7527109337371195686940) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023109831) (lf 123158993305676) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 6272568599774962565128) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473609) (lf 3424613) (lf 7674755355251759988778) (lf 3288473609)) (node (lf 33538393350187) (lf 864783493472190504) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323589) (lf 1116994970223067194) (lf 130306155323589) (lf 130306155323589)) (node (lf 13355992209000575549482) (lf 7231979435594699227144) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 270357) (lf 92368037167144) (lf 270357) (lf 270357)) (node (lf 106114751766673) (lf 8855274919476792344620) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1053954470105088076) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 7969714092754625363980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14966579351) (lf 112159514984524) (lf 14966579351) (lf 14966579351)) (node (lf 4094074909) (lf 8633913994989921583156) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930391) (lf 1117024657037197412) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195139) (lf 8560009908611962896406) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 7674728322658879438870) (lf 1335429)) (node (lf 1008911880453079184) (lf 1053968763756265483) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11806208975238779502624) (lf 8855392017465150701620) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1826911) (lf 936836691275677728) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3408201) (lf 7969786163542802956324) (lf 81000833945388945089052676)) (node (lf 57727649128485) (lf 8265096193911231774748) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973254153) (lf 136353804124246) (lf 5973254153) (lf 5973254153)) (node (lf 128108608643239) (lf 6125039683181291503624) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10403094675) (lf 3441009) (lf 8560226095687728234544) (lf 10403094675)) (node (lf 1062946280693907620) (lf 1080956277062582312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 954868680159297600) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 7969903241739952013320) (lf 15906726061) (lf 15906726061))) (node (node (lf 837756402579759242) (lf 1035926877187244043) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12550824099) (lf 7896161321232462676012) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 1035944469373681748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007667) (lf 7674521155976508391444) (lf 1007667) (lf 1007667)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 7453205266386399789082) (lf 1409392645)) (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8634112153373526245428) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 6124949611188743929864) (lf 1843297) (lf 1843297))) (node (node (lf 647185) (lf 3391829) (lf 7453340380972290916390) (lf 647185)) (node (lf 128104447385737) (lf 9150638988642703196188) (lf 128104447385737) (lf 128104447385737)) (node (lf 99739700883462732043010058) (lf 128658296356966) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274597) (lf 8191093033839028895752) (lf 7047274597) (lf 7047274597))) (node (node (lf 117108525670547) (lf 3219847) (lf 8560199085085080240196) (lf 117108525670547)) (node (lf 11879702695) (lf 7896017206044386557996) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 1116998268757950528) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 6272559594774731063308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88521223348365) (lf 1106020) (lf 88521223348365) (lf 88521223348365)) (node (lf 532521) (lf 1008900881242652716) (lf 532521) (lf 532521)) (node (lf 999917878962176198) (lf 9150621006130030886998) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 958517) (lf 7453277320681902964756) (lf 958517) (lf 958517)))) (node (node (node (lf 73735) (lf 3457325) (lf 8560226083593100328986) (lf 73735)) (node (lf 6641602578041397330052) (lf 9150395794262824747036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954875284410613892) (lf 112163071557696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709890961569) (lf 7231790284410349322248) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1433735) (lf 3277151) (lf 7969786166841337839658) (lf 1433735)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 918836584605384762) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 7674611221371986198536) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117657878806662) (lf 954848891969896476) (lf 8781695132953935151192) (lf 117657878806662)) (node (lf 91882494649641645491191848) (lf 126455380754476) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1008921229322190992) (lf 8486457149184428113996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129856913489) (lf 7969669056758351577100) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6375596059) (lf 954868683179196480) (lf 6375596059) (lf 6375596059)) (node (lf 104466155454618) (lf 117659824472116) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288981) (lf 1035951066443448416) (lf 6510288981) (lf 6510288981)) (node (lf 1007677) (lf 6272586621870053474326) (lf 1007677) (lf 1007677)))) (node (node (node (lf 92368641532036) (lf 3473723) (lf 7969903254934091546656) (lf 92368641532036)) (node (lf 1035920284480454790) (lf 837755299309240348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1035945575865442438) (lf 131955086458956) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772442787) (lf 7453160220494521352200) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436219409) (lf 3457383) (lf 7969930282029413957674) (lf 5436219409)) (node (lf 33538393350181) (lf 8855301938875533361192) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 1053944574500438074) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407546245323) (lf 7969849198544423469064) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 270345) (lf 1080956277062172683) (lf 270345) (lf 270345)) (node (lf 132504104607913) (lf 7896071249239915102252) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308436063486623764) (lf 9150621000632472748108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507057660081) (lf 8560027917512914272268) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214830097) (lf 1035944471588290644) (lf 2214830097) (lf 2214830097)) (node (lf 11732417495893935505438) (lf 8265006135112823734324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1117015867454570708) (lf 675614719150833672) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326211) (lf 6494001593950499291158) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597575) (lf 3293463) (lf 7969885235038023893014) (lf 1597575)) (node (lf 2885984291) (lf 1117021359509012586) (lf 2885984291) (lf 2885984291)) (node (lf 12953567392) (lf 8855401024664405458996) (lf 12953567392) (lf 12953567392)) (node (lf 105784551419033653416149022) (lf 1044923082332766240) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112711552868493) (lf 3260747) (lf 7674728330355460833316) (lf 112711552868493)) (node (lf 3288670217) (lf 9150548916650155622428) (lf 3288670217) (lf 3288670217)) (node (lf 7047094281) (lf 15704342618) (lf 7047094281) (lf 7047094281)) (node (lf 131407143526599) (lf 7674566185375712411656) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013723795) (lf 3359091) (lf 7453376422963449479230) (lf 12013723795)) (node (lf 1433647) (lf 1035920280117870632) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 8634031095177303195712) (lf 14027448519) (lf 14027448519)) (node (lf 1080994218401956012) (lf 7969930263337716285448) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 18143888236565) (lf 12886007872) (lf 18143888236565) (lf 18143888236565)) (node (lf 3557187605) (lf 8486457131592242069548) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 9150621005030519259220) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 7231817312605183361044) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 7453277323980437848090) (lf 4630814725)) (node (lf 55528894308389) (lf 8264916049926136627228) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 9150666023434607001652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 7231754255613330292744) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647199) (lf 3539285) (lf 7969876236634862157862) (lf 647199)) (node (lf 8560081976655523119240) (lf 7822194198753371848744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 113813212455107) (lf 136355146301546) (lf 113813212455107) (lf 113813212455107)) (node (lf 7047274537) (lf 6494001586253917896712) (lf 7047274537) (lf 7047274537))) (node (node (lf 117110136348821) (lf 3441021) (lf 8781623064364780814404) (lf 117110136348821)) (node (lf 12819226795) (lf 8486313016404165951532) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 9150593972437638709312) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 7305577262904345001996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 720662262378037388) (lf 15704580202) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 1035922479141126188) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 1053965465221333082) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147495) (lf 7674728321559367811092) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1122439) (lf 3244337) (lf 7453250305681208459296) (lf 1122439)) (node (lf 810742502000967812) (lf 116558702215196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 7969660047360073564168) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1695919) (lf 3408225) (lf 7305793452179133595690) (lf 1695919)) (node (lf 129205167022243) (lf 126455112319016) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495237412451287052) (lf 954865382295502906) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880550) (lf 7231916385199915925512) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 188437) (lf 810740300963545128) (lf 188437) (lf 188437)) (node (lf 106114751783085) (lf 7084387488397454164012) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 963882476483821644) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138960) (lf 7305604284502109274124) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805829787) (lf 1035933474257109003) (lf 10805829787) (lf 10805829787)) (node (lf 4362575931) (lf 126455917625396) (lf 4362575931) (lf 4362575931)) (node (lf 729173) (lf 8634112177562782056544) (lf 729173) (lf 729173)) (node (lf 1941725) (lf 7453178242589612261398) (lf 1941725) (lf 1941725)))) (node (node (node (lf 352267) (lf 3244351) (lf 8560262115688654241824) (lf 352267)) (node (lf 26940786663461) (lf 7527136358968959959068) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047012421) (lf 123159530176596) (lf 7047012421) (lf 7047012421)) (node (lf 13134604255219359170596) (lf 8559964864919107715080) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14026940557) (lf 3441003) (lf 7305793455477668479024) (lf 14026940557)) (node (lf 11068316686594672508940) (lf 8265060171711282511912) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8707800064226900869260) (lf 9150620990736868098106) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900137643) (lf 7674728314962298044424) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10330573015638220111880) (lf 11543830572) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 8855301943827497320616) (lf 8486367059599694495788) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 121510599237843) (lf 8634040113371674230868) (lf 121510599237843) (lf 121510599237843)) (node (lf 1085498367919390896) (lf 8560054939110678544396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 53330676293661) (lf 1035945568885194763) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405471) (lf 8855301945472603127860) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909840411) (lf 666609718516678668) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 6494019608349008805910) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286731) (lf 3293453) (lf 7453277321781414592534) (lf 286731)) (node (lf 106113677893777) (lf 1117015862219309152) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 918833286741590068) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 1103489670777962516) (lf 15101305045) (lf 15101305045))) (node (node (lf 1663115) (lf 3473729) (lf 8560036937906308562980) (lf 1663115)) (node (lf 26940786663433) (lf 864776897073512476) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159879) (lf 136353669906516) (lf 7047159879) (lf 7047159879)) (node (lf 61029942616103) (lf 6272586614173472079880) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14027071633) (lf 3244399) (lf 7453376415266868084784) (lf 14027071633)) (node (lf 130304007577771) (lf 954855486019764264) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 918839883140268096) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458690250) (lf 7453376393276635529224) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 85232590831888008332066826) (lf 12080701492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466419) (lf 918828888023990316) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 1080980466318393428) (lf 117112149942421) (lf 117112149942421)) (node (lf 958515) (lf 7674755338759085572108) (lf 958515) (lf 958515)))) (node (node (node (lf 1597587) (lf 3293467) (lf 8560226081394077073430) (lf 1597587)) (node (lf 15235063971) (lf 92369446043676) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1080962874132348980) (lf 5033730115) (lf 5033730115)) (node (lf 15101321431) (lf 972888578038890570) (lf 15101321431) (lf 15101321431))) (node (node (lf 6346382602072256233604) (lf 3440973) (lf 8560226089090658467876) (lf 6346382602072256233604)) (node (lf 92919941079177) (lf 8486511165991677591580) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532535098593280008) (lf 128657893703776) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1071984270166999206) (lf 6272631650169745866760) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1220629) (lf 3375481) (lf 8560199081786545356862) (lf 1220629)) (node (lf 3154468903) (lf 8855491090059883266088) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 963875880085143616) (lf 16040714443) (lf 16040714443)) (node (lf 13503521126143666995246) (lf 8781623031379431981064) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10478020867438799962124) (lf 14228217940) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 134152566751380) (lf 8265105209906579554348) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748167) (lf 1053959967663145046) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 7010483405318030360596) (lf 1859763) (lf 1859763)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 7453376403172240179226) (lf 10000375941)) (node (lf 95119098552483) (lf 9150359765465805717532) (lf 95119098552483) (lf 95119098552483)) (node (lf 6778626117) (lf 12482986042) (lf 6778626117) (lf 6778626117)) (node (lf 123710025212121) (lf 5534689829625983565832) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1302673) (lf 3359067) (lf 8191264187117543702566) (lf 1302673)) (node (lf 58827026571307) (lf 8486276985408123666472) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634004080183119200394) (lf 864793389076840506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738601) (lf 7969741112153366380552) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954862087049461892) (lf 1138695) (lf 8560226107782356140102) (lf 954862087049461892)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 9150620994035402981440) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411994799) (lf 8559955859918876213260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550600218) (lf 8855491092258906521644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401685) (lf 131948912345178) (lf 5973401685) (lf 5973401685)) (node (lf 136905574121688) (lf 7674755343157132083220) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 139273) (lf 3424565) (lf 7674728328156437577760) (lf 139273)) (node (lf 10847144904496058220550) (lf 131951865233436) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118211393151171) (lf 136352327729216) (lf 118211393151171) (lf 118211393151171)) (node (lf 6913040483) (lf 5903633718300100444168) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473613) (lf 3539297) (lf 7453376411968333201450) (lf 3288473613)) (node (lf 8633913991695749628042) (lf 9150422822457658785832) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 102261293006906) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 8191147077034557440008) (lf 1925227) (lf 1925227))) (node (node (lf 5972877321) (lf 864783496760524840) (lf 5972877321) (lf 5972877321)) (node (lf 106114751766697) (lf 837764095402262572) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295916739) (lf 1008918473428697164) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107217) (lf 7231844329804901122060) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095707) (lf 954875280248963148) (lf 12819095707) (lf 12819095707)) (node (lf 4362575917) (lf 837768492777685044) (lf 4362575917) (lf 4362575917)) (node (lf 991321) (lf 1117019159478976612) (lf 991321) (lf 991321)) (node (lf 1818814) (lf 7674566193072293806102) (lf 1818814) (lf 1818814))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 8191210135125922136086) (lf 1106053)) (node (lf 864779649745649808) (lf 131950724382820) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362592289) (lf 8265096207105371308084) (lf 4362592289) (lf 4362592289)) (node (lf 14832803997) (lf 765696606900404250) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143932933) (lf 3260743) (lf 8560054952304818077732) (lf 42333143932933)) (node (lf 57727112241161) (lf 9150449837458353291292) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047094341) (lf 126458199326806) (lf 7047094341) (lf 7047094341)) (node (lf 108203214782563847118798886) (lf 7674539163777948139528) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812111379) (lf 3342703) (lf 7969903263730184568880) (lf 1812111379)) (node (lf 130304007577741) (lf 963862685945610280) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 8855355995265201438784) (lf 5302214727) (lf 5302214727)) (node (lf 1071985919098699946) (lf 8560181037701221892104) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102814874558611) (lf 954862086109429812) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550840499) (lf 8633995055385167888428) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 8634085149367948017748) (lf 121510330671253) (lf 121510330671253)) (node (lf 974899) (lf 7231799298206673846292) (lf 974899) (lf 974899)))) (node (node (node (lf 872488965) (lf 3440925) (lf 7010483408616565243930) (lf 872488965)) (node (lf 12013887651) (lf 6641602571436743295004) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1053941275965554740) (lf 14161584323) (lf 14161584323)) (node (lf 14967038159) (lf 5682227753418909384712) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980775231620) (lf 3244369) (lf 7453277330577507614758) (lf 7527046286980775231620)) (node (lf 128104447402121) (lf 1080949679992897564) (lf 128104447402121) (lf 128104447402121)) (node (lf 58829979623499) (lf 15704342628) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 7453223270889304653832) (lf 1908841) (lf 1908841))) (node (node (lf 46732801187861) (lf 3473785) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 7449468967) (lf 6862999537914772619308) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 105559827890240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503516619794991923246) (lf 5903624713299868942348) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88521223397517) (lf 1138778) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705077) (lf 1053936877918961708) (lf 8120705077) (lf 8120705077)) (node (lf 119311441649815) (lf 9150593984532266614870) (lf 119311441649815) (lf 119311441649815)) (node (lf 991349) (lf 7453223277486374420500) (lf 991349) (lf 991349)))) (node (node (node (lf 13221666949) (lf 3260715) (lf 8191264180520473935898) (lf 13221666949)) (node (lf 95119098552453) (lf 810733700873879580) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289283) (lf 128655343566906) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 6124985639985762959368) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1433739) (lf 3490139) (lf 8560262118987189125158) (lf 1433739)) (node (lf 90068884532267570048622602) (lf 105564391079976) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 8855301948771138011194) (lf 1679437) (lf 1679437)) (node (lf 7584161833) (lf 6494019600652427411464) (lf 7584161833) (lf 7584161833))) (node (node (lf 10256777031044682629126) (lf 10470088732) (lf 8560262138778398425162) (lf 10256777031044682629126)) (node (lf 62125695672337) (lf 11543461932) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 7896161338824648720460) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 7231799293808627335180) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375612447) (lf 1053944576715079738) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 105565196386356) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901719) (lf 1080992560946430042) (lf 8120901719) (lf 8120901719)) (node (lf 1007723) (lf 8560226080294565445652) (lf 1007723) (lf 1007723)))) (node (node (node (lf 756683911430455428) (lf 3277113) (lf 7969885240535582031904) (lf 756683911430455428)) (node (lf 127005338443943) (lf 7822257242551085383708) (lf 127005338443943) (lf 127005338443943)) (node (lf 963883583311200390) (lf 13691027532) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15504007363) (lf 6493929528659879837704) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3457381) (lf 7969903260431649685546) (lf 5435957257)) (node (lf 26941055131661) (lf 8265006128515753967656) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1008908577824047162) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355992209000575352874) (lf 7305766411889671651336) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 172041) (lf 92368037249064) (lf 172041) (lf 172041)) (node (lf 132504104607917) (lf 9150422824656682041388) (lf 132504104607917) (lf 132504104607917)) (node (lf 963886882651390098) (lf 1080976068271964236) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507191877809) (lf 7453223273088327909388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966841503) (lf 1035940071326973963) (lf 14966841503) (lf 14966841503)) (node (lf 4094009373) (lf 7527136372163099492404) (lf 4094009373) (lf 4094009373)) (node (lf 136904298930389) (lf 9150639029324633423974) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 6272631657866327261206) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 8191237156723686408214) (lf 1597573)) (node (lf 1008911880453062800) (lf 1080990363466727526) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691323553) (lf 9150539922645040398388) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 936836691678330912) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017446539126980612) (lf 3457353) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 2751766537) (lf 8634031075386093895708) (lf 2751766537) (lf 2751766537)) (node (lf 7046995977) (lf 15033172058) (lf 7046995977) (lf 7046995977)) (node (lf 131407277777095) (lf 7231844327605877866504) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3457393) (lf 7305793463174249873470) (lf 12013707411)) (node (lf 1062946280693907596) (lf 1116985074618417192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 8265096213702441074752) (lf 7449731143) (lf 7449731143)) (node (lf 16175177933) (lf 8191264170624869285896) (lf 16175177933) (lf 16175177933))) (node (node (lf 837755303000948874) (lf 1080962875944468532) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12550824083) (lf 954857685043019820) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1053958868151599188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 7969669061156398088212) (lf 811091) (lf 811091)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 7453223280784909303834) (lf 2483134469)) (node (lf 55528357404707) (lf 7527046286976412385308) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 9150620987438333214772) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385035) (lf 3424597) (lf 7305793449980110340134) (lf 385035)) (node (lf 128104984289417) (lf 9150666010240467468316) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291179273090748661770) (lf 131956831289446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 8560027915313891016712) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283283) (lf 3375485) (lf 7969930296323065118788) (lf 117110136283283)) (node (lf 12819243183) (lf 810742496966901804) (lf 12819243183) (lf 12819243183)) (node (lf 7583965263) (lf 1008911876358930496) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090799) (lf 6493920523659648335884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 121506840682645) (lf 1138788) (lf 121506840682645) (lf 121506840682645)) (node (lf 991297) (lf 8634085127377715462188) (lf 991297) (lf 991297)) (node (lf 999917878962176150) (lf 9150639020528540401750) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2040053) (lf 7453340371076686266388) (lf 2040053) (lf 2040053)))) (node (node (node (lf 188423) (lf 3522861) (lf 8560262112390119358490) (lf 188423)) (node (lf 810742502202319010) (lf 102265050841116) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 112163408068740) (lf 116561118134336) (lf 112163408068740) (lf 112163408068740)) (node (lf 123709890896033) (lf 7305577260705321746440) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695879) (lf 3318163) (lf 8560081977201117233194) (lf 1695879)) (node (lf 129205167038635) (lf 11275026472) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 7896161328929044070458) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 7969759126551875895304) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 117658348609670) (lf 1035913683047514123) (lf 117658348609670) (lf 117658348609670)) (node (lf 91882494582086001678942224) (lf 128654404042796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118928) (lf 8634031101774372962380) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856913457) (lf 6272586616372495335436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4228112407) (lf 954868683447631936) (lf 4228112407) (lf 4228112407)) (node (lf 104466155389082) (lf 12080332852) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526963769429) (lf 1053965465221365856) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915397509180) (lf 7010456384819777716246) (lf 208915397509180) (lf 208915397509180)))) (node (node (node (lf 1138699) (lf 3506491) (lf 8191264183819008819232) (lf 1138699)) (node (lf 1035923583082487942) (lf 8633913981795782049820) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 136353133035596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1053968771877191842) (lf 7674521149379438624776) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 9731940489) (lf 3342697) (lf 8560226092389193351210) (lf 9731940489)) (node (lf 26941055082509) (lf 7822338313941447966760) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1080966172667314234) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407546245291) (lf 8560145008904202862600) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5972959241) (lf 1080956278874701864) (lf 5972959241) (lf 5972959241)) (node (lf 132503030800529) (lf 864785692495446060) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762974708232082422267924) (lf 9150639015030982262860) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506789224625) (lf 7453232280287582666764) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 4362346525) (lf 1035944469373550603) (lf 4362346525) (lf 4362346525)) (node (lf 1432179870104141854) (lf 864790091213045812) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 136354006221012) (lf 720650715424620552) (lf 136354006221012) (lf 136354006221012)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 8560181045397803286550) (lf 1204363)) (node (lf 2886000675) (lf 1117021359777448042) (lf 2886000675) (lf 2886000675)) (node (lf 106115624206496) (lf 9150548929844295155764) (lf 106115624206496) (lf 106115624206496)) (node (lf 12913153249393756454942) (lf 1044923082735419424) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 95118293049477) (lf 3293515) (lf 7969876235535350530084) (lf 95118293049477)) (node (lf 7046832169) (lf 1035913683048022044) (lf 7046832169) (lf 7046832169)) (node (lf 7047159817) (lf 16107044954) (lf 7047159817) (lf 7047159817)) (node (lf 131407143526567) (lf 7969714090555602108424) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161207443) (lf 3391859) (lf 7674737351848366751806) (lf 14161207443)) (node (lf 3288719403) (lf 1053934678895788072) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 8855392024062220468288) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236557) (lf 12886040640) (lf 18143888236557) (lf 18143888236557)) (node (lf 3557072917) (lf 8634031084182186917932) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 8855491114249139077204) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 7305604288900155785236) (lf 2007267) (lf 2007267)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 7453340374375221149722) (lf 9463472261)) (node (lf 55528894341157) (lf 774704904525938716) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 105565599039546) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 7305541231908302716936) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 647215) (lf 3359063) (lf 7453376409769309945894) (lf 647215)) (node (lf 1044928033423917192) (lf 7895981175048344272936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 129206509478091) (lf 136355548954736) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642341) (lf 7231871349203642138632) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136283269) (lf 3473789) (lf 8781695121958818873412) (lf 117110136283269)) (node (lf 16040452267) (lf 8633886968994110799916) (lf 16040452267) (lf 16040452267)) (node (lf 7584096337) (lf 1035933474257403968) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 990879889489084564) (lf 15704342539) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638710399019) (lf 1053936877919043628) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777753) (lf 1080987063388209242) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 7969876226739257507860) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1237127) (lf 3260721) (lf 7453277327278972731424) (lf 1237127)) (node (lf 810742502202318980) (lf 10469720092) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6912794691) (lf 12885721152) (lf 6912794691) (lf 6912794691)) (node (lf 1013431976714698912) (lf 8191020976244990836744) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7600842271574581133446) (lf 3440993) (lf 7453367404769078444074) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 128654135607336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920055308) (lf 8486457139288823463994) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957033582760) (lf 7305703361494888349704) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 2214780937) (lf 810740301231980584) (lf 2214780937) (lf 2214780937)) (node (lf 132503030849709) (lf 7527109346167288709164) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 1008918473160212556) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662138928) (lf 7453178237092054122508) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805829783) (lf 1080969471201902599) (lf 10805829783) (lf 10805829783)) (node (lf 4094124085) (lf 128654940913716) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 9150621011627589025888) (lf 8120901717) (lf 8120901717)) (node (lf 16376496348) (lf 8191048005539336503318) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 614411) (lf 3277119) (lf 6494001601647080685604) (lf 614411)) (node (lf 2751782949) (lf 7822284264148849655836) (lf 2751782949) (lf 2751782949)) (node (lf 4765294601) (lf 14227898452) (lf 4765294601) (lf 4765294601)) (node (lf 13134604253569890156580) (lf 8781325793804024987656) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10805715081) (lf 3457387) (lf 7453367408067613327408) (lf 10805715081)) (node (lf 11068316684945203691532) (lf 918826689671823400) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132620) (lf 8855491099955487916090) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411962059) (lf 7969876220142187741192) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269787) (lf 11543863340) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 8633941012189639344172) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307530437) (lf 9150548947436481200212) (lf 119311307530437) (lf 119311307530437)) (node (lf 1085498367650955440) (lf 7453277316283856453644) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6510092321) (lf 126450683035659) (lf 6510092321) (lf 6510092321)) (node (lf 12953575611) (lf 9150449850652492824628) (lf 12953575611) (lf 12953575611)) (node (lf 12765696389844703002698) (lf 1103463281961631756) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3383707) (lf 7231889371298733047830) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p41649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb428bdc08522f54b9e022918a84d7016413552e581ea142c06052e3807e46ea970c0432315203e40780c0a5bf066c0c252dd8212147406f52db82124b6628f80dea5af167c6ae526ba4d6025a037c2b700dd4b5601f91aa80eb011415b807480db037c008806ca5a7193c2dc51d980aa4762968c19b041d4b3e21492b884d309a406052cd864e48f2965c1092591226e49a889aa593021419980de8993021c26452c786e2037a962c1050421133604384cca587018419a80dea583032c1c152bba576133295fc02f012d4af631a8620a3b30a1c1ac91d924794aee00e80de9027204c06052b98dd212ea404c809018148fe91f8264a5674acc06052b7a3b20d6248fc93b123e1e7295ac3c107e52186208835884d3218413452b3901e21fe485887ea5631ddc1bf5247801a030492387eca55f235c42852ad80be07b42d681529127220c449526ba4d60302955c80b01814aa6063837a85970f0416552a78ac6185c300523380c248ca952c07d05954a8e485884ea5430b3494fc093253b214446b8806a537020407d830b24ed1fde3fb88b0a53304a40968a96a52f07c420e5295866a09c23fec7fd117548ce19a92328ab7156c32048c992762322495c92d1255475e40880c0916b24ec45a48499092475c1a952938416107a948c871084148de01f80f7235121c607c92368fff1ffc438528f808601c2946c52101bd4a2e0208070a4cf03dc93352898182491c4255287926621228f1c04323c54a1610f868b04d54a0e4928840a4a7015c0609253029d4a064a28870a4ff041c32c8214a4fb212c92c8356900724d4401527ba4720d5a8bec79d0fae45f448e5279a38219f249ec93d0fad49de02480a6a4d3017c01f9268a4eb01f402c821f24ca0b3441f9273926a212a430c861108149c61058420a4df0164932526d888e470a935c80912662002934c0f700d9499e040803f014d1fde06087f71025203640680c0911b24944465265843e0992931c03f24c3017c036524380ba490a92fc4290b3e119292ec041235546660219198a4b7024c1a9880324b324d442d5257808203fc03a5255810e146c06f4819924a2062929c81910c3249440647f38fe6218291bc081036a48da40bc933102d49464858824a49f104c1a9524d926620f2035c05d00d5492e07c8420a49303044109247926a202a0cac0830329491608981509037206c485884284bf021412f5243807e01b28dec087237949063f9884491f724ec47d523f908a03043f9881084bf0cf4171425784ae005412f41998106066291ec21f04c5066608d8198a4770d4c91cc0c110b224cc4045237808e029a91ac061068248ce110827080e30174038523180c20d041108272922f1d7c3fdc7fb122d48be0418198a45b14a432d522b8e721f923e5c7b90bd61f2a914c22b045a1eaa3fec7fd1261489e3dc87dea44b026c28152238f7a1aec3e252218306069290fc7c50f5e1fe44944865927621923ffc7ff126f24dc3eb521da43218fa907c7c108c2168249cc7d70c86483c49c521b8c82486646e87f98ff224e43eb47c78f6e1f1a90bc225005548563db85650bd604f42c952138c7e484645a920f92762372906c54f0ef920be41788b7925a22da40fc7fd103d482e03485d11cf148263db86d50f91481e45988c7928a231a3e3c6d50f8d48160c18a3ea407082c33152018b4222cc45fc945117d47fe1ea83d7072a0b82433c92d10cd47f61bc836501bd47ee3b287dea3f300940138676a3ef184404d8209038147d6118833f05c147ce3cf9184a3e30cf416f51ef86760b822adc92b125a237a2a9c5530196156a8f6c7b30b86157c2b951eb8026009c22a51e987aa0f640428223067a0b828f3c3ff07a947962d985b10249478e02e82b500e1478630482130422078420d51978866465a8efc0870a4610cc26643a58f760e928eed1dd1e3a120c78551dda3a63c842438f0884b70504012825aa3b70d5c8ecc83d23af24cc42c51d58196036c10851d38932120478751d18b7246c28e7c0ff00d9223e44791cd9216206a8e5c47123931a4c3d551c7871e0e928e2c0d101ae00aa8e1c7b10d0247063eb88ed125a24f2112c225044e1eaa8dfc0630a4611ba8dec525099946ee02e810700d946e607f81df041d46de29680dea36b04642b751b38c1213fa8d8c1e30c6546be2838542a35b03fc0ef8210a35703fc8d4c05d00d9469e0898142842f18242814213842e031c10951a58e361f7a3e6c7b70f99468e3db87caa34319448cfc51f0ab146763e586e4a337017408082b100dd466602e82b500dd465e04385230989465632b87dea313021c2169188a32714748c8c063085611c28c7c51d0ab1463602e851d08e1462e02e810300d94626270851b0989461e28e846ea30b18443ef51838fa212bc8c0c5ff22ff1f5c463917d928a24da8bdc33f05c545e611482dea2ef24a4475c93b11d545d63eb8855123224fa3d0c7a122e71c6c8b8c6090fbd45be3e884af0c0945b63d487a102720e9a091c123032545ae3d286a90d4a0d0c1384a79a2d60f741f48a78a2d72a341f18ccea2d3347c1f38ba0a2cf0fa41f78b80948b2a341f38a44a2cb159c2b4802aa2c70d343b1516184520cec13c515f8fa2185c2b185fea2bb172429c9156a2b70d3417d47c58f5e1f128acc53b0a7e35a28abc4610941) (q (ReplayFast.packedGroup 6 0x10cc8df44ef8206466222fc04523550d5e030916082ef06d441e4171868a4a32018c35702ee42d487d903f21b20c8403d821f0062418407881711f0a0bbc1428413018105c6018906124d205d477840c190920b32018d0d9043e40fc03d90fb064241d47db80311f0a039c177803503424a82018d0751f6e40fc22f8ef121f6077c86c805f02ae00c40ea91250b5a05c4891403180620a1c076810f043e01ec190805902e2448c2d785ad223a0304892445f81f2498a0bbc357104e05dc277832308be1fc481c8e8d1ebe40ec81a828700f20bbc10f82cd10224a7a3f8c7f1101641cc769480b80f60c8c1e0821f05a2202c14392a290170c8c74d88511c811fc603d832321563b0c82d8f77078203b40cf802f05de1fc222fc8411da641d40b78fb281831454060923f101624d43f6845f00192106191807d218e40e47468f5f00b2087c14382ef059a213449288412479431e03e90750646074c1e090c7043e0b44426892525e9431e03e8f771f620bbc08781a1059e20940c2507583be208602f924482ef209c0bb84efa07a42bc869807b07820cb410f882082ef209c1ab817720763b4c277907382ea4172835c67300552fb638987de89df42ac97e81df00be05440898fb30026055c07c828700b2074c03d832309de05c487744ef81da02042d785ad21ce43c428a923b05d202ac242847f21da13bc86f4855923221520bbc82706ae2fb40bb482185a22134492929882ef05dc4108e8d109705d481a4821843e016403e832300be074c1e082d1109a212c49289351082202c43d9277218e044c0a8815503da208407682870182499434192b5082241dc972851520e641ac2d7919320ea125483252b583a60c8c1fa482183a60c8c4108e9aa4ef0c8c03e821f07820b4442589351016213449288410fde074c02c810f108a067474d80ed050e00c40609265001a1414341842308be11c483550c7864601f410f83c105a2212c49a887b03a63eb4410c41107e905de03e832300be3b0c81c905b01da074c1e0816b1f62044c0a88155018e07b48638177126a208442582d124ee002496f417780aa202c0608515217e16bc0bb90c497db209c1ab8bed25694bd619192999082016497b923c97db087c0ef807d0646017c0a88157004a004c013810d023a044c1ed8bed1c223a347d080ed050e00c49799299059a0e9c17482eb04ba40da979c1db209e16cc2d690470912413294cc21f00b201f4426884b124a24d43f788411016003493280c108be1a0c2828471208d2fb607c8081078221140cd80a9014e084438d86090fbe1eec3dc879f1c121c3494c8beca56b209c1ab8ec32072077c07c805f02a2055c0898fb125e60a7495a52f383be102c10a8171218a16bc32c90bf090a430a95ac10d00260f040e980ed00aa388407c807d064620f40cd8185104224d4405885b01820d640b885050ea614dc8629307218520f607c80810152029c8b98210904f0d5c413903d107a42ba930c05f03be054241ed0d3065a01ec10f83c105a2212c49a887b03a620f497a92b4907b017c0ef883d02a2066c0868844904f0d5c191882725e640ec03d853520ba03c420892691ef2067c985805f24c2031c0b6815102263eca985c02d0086422413e82f724b54c2638d8314a5e70c8c03e821f0a6a49a49848f5f206a0bbc166884b126a216c142929e90a3039c177819f10a14b46968819f033a3cfa968cf6b03423eb2428c07d07820b4442888d7100e21140008092a53f0c8c94f52a3909a24944208059064648f294fc0f108220d4a92cc2cd1096214449a88d710b6201c1a9809308164b428e7c2ef05d63dba422c07d03a60f049518184907b106c8dc4827864642ac81c807d03a60f0429a905b01e249a47bb82ef033e0b3c42888d7100e209c9884811a4b2212a29ac05f03be054400985348fe34a7c167453580be473a1abd2f306ae42d487d903f21b2403429a816120c114d610f807b0642016429a930d1f0914d610f832100b20a1491e8841124a21340ae82cd1f6e0ba4438435786ae40f485790d300f6074c1e0832d043e0b44425893510f60fe21abc323246e4c2c987903b20023de403d81d302220d5c844846302c24172231c04323550d5e073805900ba086c13e82f7006e098c422883d11ae24cc40887f1100e207442c80c1001a025c0a783570846118c29a859b21ce461c8765311812600040c2530f843e01f402c8323261e4c2610f807d00b20c8c1e0930905a14c3e7af930d85de0b34984d30910994c2e19190ab20723fe47bb807d03a60f0408882ef059e214446b8827030a067c0d0905b24ba3ec2984c92510820a1491e53018032009c23852b380f64c0293bc07d01020b44167821d05d249dc840461b8c36053c40e888107f1186e30d92b307f14c1e32c8558a60b078c327821088ef018c23b530183124a8e1688825a5462092979d2f326024c1476181651ff1220646b8880a60b4bdc9828ee102ca401a982c40d260640040b28ed2a6070cb402c81d3256a4be491e52f7850a4bda980cef125ff059480652fd881a434a97dc32d03a60f0491e83f925f32104492887ca5ef0a2c77052f5881a103c82f52f39d1a05947ee48a191062282978c285159d4bbe013801308b1466e021919aa5db0aac082806100e54bae0ef80dea5d3088412c5289a512) (ReplayFast.packedGroup 6 0x41c076821f063e024c97d927d05de0b348d092af100e14ec4874093843e0c7c70482ef01264a1c1664093900203b4177802f121e024c8d081a10a763f1a972c2d124b30ef4204523d8182473c0c0803124b2078410f923d24fb059483a8f50a4eb163422c52598302087c8e7803103c248f40608e08a47b03b418f807d05de00bc92c4e0982de3cfa41ec21524fa083a060d1cf00620304412c16f1f5a059495a8fe4830b061441282d08183473c0768181043e01f401881e101f249d40b780f903c238240bd92e51f923ebc024883d0372030410a86591f8e1f7c93484911f7503060f08e09009220f40dc80f901da087c03e840b01821f7c174926901563eec27984911f8d46462959190a39f060410f831f247a473c97a8f6aa39f087c18f91cf25ea39028e7c0ff23b2473a97dc21f063e3e1c97ac2ef2599473e10f831f239e4b3291ed23d246e3a6a972c21f063e0bac96652dda3a6213296ac409259f0d143f1523d806207840c092d51bf605dc72c923d1d5e012496782e902ba39d40f092dca5bf075478b52dd918a0542967c21f063e4b36166884d2506098a95fc4f301554ae607091a8a56b07ac41052a7868a14ac06f52a383c24a8610a927d8c16070a93ac871036a0ba4060840b041d468618f927d05992316012811d074e09720c0c181234249d23cec8c50f39468614f82912192478c84041818302416c8d081751d854a762158456a53310ac22c51a18302416c07892371eee067c209800385de0c7c03e91a10006030294ac715062d49de01b821d24c7024c94e82cca4b70ba40cd92668a6701f4175821d0181060618f803124b63ddc17780e7030249d413d80ff24ae3ec40d080350126200494382cd043a4204167c04300d506067bb9277210206047d8846324c506067bb925d1d8649dc840804d03c2060420582cf020e430c0b28ff90226054c0bd8485218a16bc85f42cf842a05ec0b290c51ff219640898153218616bc24290be830300bc02a80e705de0c7c03e83532342216c42c819b100649cc04b82cf02f605940c090c51ff2202408991a702a614cc2f490c3250b041c108527781ce0bbc18f807d006e087416680c1109a20e41d68240a4eb0a74761526b886210bc3d5526980920c4427b80aaa4cb0c443ef526382de3b0a92fc1d51011496e91b8ec300620784710816f02ee3ec2922c409068a48fe31387e2a47b0c7c175803b242b08741cf82cd048220e442651f58342471a8f8c8e30c7d47be0838554a3c315848eec4450ae5476602191a8a3a74a0c8bc4177808e05da43dc2d124e621ea8e5c16f1f6d471e0878844a37f05d482d484f909e21fc1f9461b83b6186a060c31f0181468603c925aa2cf01e4935515b80b248fa134c05904d1291603191ca928b01048d4494386424762422c3291089250602c92fa859701f416548618646218249fc07f257124ee03f92ce926b016c94249338a22497a496c6af23b9249630891e084b7013412d406f80c601ba48cc06325b9243e03c92be921b0c9c93a490b8936474a377c7cf0ddd1bc63e786f08ddb1f3c37646eb8f9e1baa301c7d10c0517fe3e885fe8cff1ec433f418580f60612131c05904c5025e03c8096859b01f4166418780f6061a0c4c07b0311024e03c8092896f01fc25b446580b61192133c05904cd099602c8264829f015c0a744b580fe12d225cc07f0971025603c809487431ed41d045778f6615da2bdc7b30af515e63d985788aeb1ecc2ba42d180fa0b4225dc07f09750f0e3e983c28c0b1f4430246018fa218021e5c7d307950f263e983c8878f1f4c1e343c58fa60f122b9c7b30ae50b3e03e82ce920b459c52248ed87ce456a340c7b10d0119ee3d8867a8cfb1ec433e48e5925a23b2452c93b114920b649d882c8fdf24943f7486d924a21b241cc925107120564928814901324cc404488b92662412444c88b111121e6445887890af222c42b4833911620ca471c8e511c5233e47288ce918b239446248bb91ca22ea455c8e51155226647288989063239441848ff923223fa47ac91911e922a648c88a8912f246444b48ef923223ba3fac9450fe923e64a288f89107220c48748f7910623da46cc88311b122c644188b091af235c48648d592162352437c90b10dd1fb649a87ec906f24d441b47d792861f5a491c9410fad248649f87d68f3b248c3ce491d92421e723fac91d0f3900363fa800c8fdf1fbc00647ed8fda00328c7c3c103a60ca41f95187867a1ccc1ff82e6a2f30164966516181ee00fc035512580c24a5288ec7d1254d43ee3079214a1e302148fa50d9810a47ba863c08523e1214603191869093040c8c74841820e4682262c087098902be04080ae8157020405543a98f760ea2138c06104e1131e04384c68997021c265427980c209e213ac06104e909ce030827284ef018413b42e7810a0b9a16fc08505bd0b8604282e085c702141714827810a45e2172c08505c9164e3dc859288e3018c238415180be05420abc05f02ad01ce02e80728153020405440a78102029a056c0810159055602f815482a7017c0a945998f7216622cac7b90b2916463dc85908b2f1ee42cb43a78f760e9a1d5c7bb07551f263db87c88247020c09141938106064a0c8c0830321065e041819688e7018c239447580c611d2237c06308dd202e3dd91c68fe3))) (q (ReplayFast.packedGroup 6 0x21ee43d8faf82ca41d48064f858c1a489a7b5c1051ed6105c0f0820f042a182c0e18f85066e020499b85050c563ebc0ea816f1f953ebe19b92e49f0b05940b78f929ed70c9c9a991ca8c374084285902482ef20f40bb861b1d1a3a6c7108ef19de2213a78dc60f0fbd3bc60b092b51ce9388674d816d1cb1186e0188101107a251430d4dfb864e4d1a30dc61b206a05b47d0461ba3360404193924325a214d49318faf02da416229acf3f02da3daa0bbc83d064e087c018810502ee14d492e8e8d1bf63fe430d820f042a066c0da8e41232a498c3ba8eaf061a213c393c3370701186e193821f00b201f40e381e103be078c7788e751e2e0f04088861b256514d6082821f0a6a3a3472c87270336471c20b81e1042a19640b98f148e4f041492d884e8a6b0c9c8cd85351f4240dc393819b24c64b8c7af472782ba05cc7ee904d0cb246b229ad19b020a3e1429a841703c2085432b9243038514d6971853482ef00c4082883d064e087c02c817724ba3a346fd8f131c423fe4107819b036a06dc72092631d5e213c19b87df061a0dec1c0827b05661d4c3b48f191e361434972872725bd213e193821f1de24d0c1e081d3076a213a7fcc4171de221ee1e0887b231d05de0188105107a087c02c80931ff23a3472c8e2102ba05cc73a8f1500be42040cd91c7082e05dc95050819c420414982820f1e2e105c0ea850b20b63bc27fcc031107a0414193919b1ff23e8481b839f007609fc90a909108be0ba47af9043007e458493381b901560adc1d5905189f242048284ff98062466c41e81051f0a3fe429a841725453fe67fc8030908b00c48b082b704f600fc8cd8105107a0c9c10f8fb7021e211484c9127073e4b34055845f09f24464840c7130cf230ba7c2d19b020a3fe492d8535864e4d249a290811f0a14d484c5081843e09fc9994ff9820a490a7c3c27b265538860e381e103c63bc48408f16812704141938f1320963f1c8cd90a5007609fc90a909105d23e1c22f9267007e024c0dc80ab224213e419b84170e2e0e0241ec83d1d8638848df4fb1886e10d43d54e218062041441e8ec31c4205bc7d8817b02ca43147fc811303be054c2d790bf090a11fc24590c32172432432c87770422154c0db90b589da1f7a840c50b20b520f60188101128a20f282dc07d06520f049445039820225127bbc60909f120f67d8883d02da416a41ec031233642047d89039043a04047bf8f7723ea42d420b81e110794d4e1459346a5bb49ac22a4fb7843e4b747db53518a3a11c29a7c1470c1e070295cc04125714afe18792bea69b3dac8489058a6973eb40728f3ea6934d1c7db8f85212242629a3c21f25b9471e77891c71cb14d1613f8faea64b4c949335343843e3bc496ec3c125ba0b42966c21f05d24b329a0c73f0fc54cfe2958470a67b25147d9533b8a5211da99cc58f0fbd4cde02f81eb01bd4cd631387e6a6673dbc8fa8faea63b07b40a850538e261c327dac7490fc53c1e28c850b20a61dbc8254727864e1f8478d86870e4e4c749374177882e37ec19b832701023ed406f8eaf0a0a09fc97281d51e2e05dc2948f1b1e0e1a2c486926f05d2211c1c088830ea61ca2995d32b06f54cc6388932f8e661c2a996c1e10812498408e83d8a5cb0c9c10f807d00b2475c95792e4a6570ba4166532986721db41bf532784f601aa975c05f25d54c961b39160909f213c16853238eea1f7a990c30d0fbd4c7e3288214a63303742aa518f8816463a98ac1ef08114c4e30687de9f6b105c19b80fb253601241858fb4a4b7105c0f0820ea2270ff406f5111866e07bc96d510783de05da87fc1430292045c1d250d38cda1c32857c1012351424601a9314a0bf1cd406f503d807e105c19b81010076485417492671f6b02ac1c081b90e2e1f7a7bfc1012485024e10e8329021e00ec422925b242900c60188093207a3dfc770817502ca05bc82f900720ea3ed27bfd0af263242bc7bf80e12122417c0b689451f69424607090d3064e48dc87f4f7fa15e434c10f807b064e48dc7bf931320be07240b6817902c2067c7da910f200e498c08992ad03d642440a9911123c616bc88991070d1214548ad5313a15e0c9c98991aaa63b220c423531b8226054a0b8c1eb00be05c298cc27b04fe4a3c84853178d0611c2886c153004e11ba87fcf7f01d2443497390ff007249748d48fb50086424498ac2f324294c4e02080431f6a424429ac1a124c5024e01880930a6a3b4c0ba816502de417480090751f654c4693584588a6b14d482e816d02c23ecc95a9000a61b07ac0a84535a61a14d4800530d82ba46de92e8fb2909b1ffc1e14443885611ba0c0c3210d0e1d5c3944177868a46da060c4430489024e0c08321043e024c17782cd109a4a0c14291788127060401880c11ebe0a140bb809302ea48dc74641779c22078407c81771f4205bc9218e8c818300c4060930d02c205b47a892b51e7d4c360608031246e05d4986530f8a5211ba986c16102da39d495a8e58a4ef21bc421526385e649da071c02f01c6498a985c3890785060681c818121554bf62d9846ea5f714742aa52f58ee21f7a93ec5ab08dd48f62158454a3b700a422b4093812640d28e7c22504b138263db87de921f0c84343875723b60992400c133049200aa060c181050a024e01891cf104a03048e78181247a) (q (ReplayFast.packedGroup 6 0x233445484da8f0f1e1c4ee807b00fe0fa47b7882b1066231c4ff87d10c0a1e143eb44db8a72136a3c3c78713960ffc3f387e50c2a1ccc50c900112ae3fe44ff807b00fe1f4430188cd119e22a44918f870f6627bc30689f6a00301ec03f860f0c2227dc4ff89ef1c423e1c45488cc9ff30fbc1f68983132a0b5c7f2c38f07a51e1e456807b00fe01e43c383e107c6260c4ab860f0c2227dc4ff89ef1c4223344548f8709b6286429887331fbf0dbc3be47878fa601ec03f807d1fbe0f1c1e483f10f0e1f9c49b8615118e180c4ff4fdf80f601fc43b8879119e1f5c3c28fdd8c0a27fa456c07f00f222b450c8e9b0e2e1c4438c890111f227bc5058a15115613743d887cf089a27dc49b898307c20f9c1f783eb139627744ab8995071e0ffc09e87e507a60ea419f8f9384460b82456cf93115a3e1c4f787131faf28547db8a0a9f0f01fc03c8f86915b22b45054fcb93960ffc4ee48ad915a215c455807900fa1ec47db8a150e2a260c7e4892305fe1f4c11a823f1396202c4ca4fc98e2a260c1f083e707d6272c4ee8995071e0ffc3f286f707a53ede03f807d1d193e4e3a9807f00f2240447f88ab1f261c6c3898983142a282c3e787b112420f841f383eb139627744ca838f07fe1f9c3f283d3067e14b43a84fb3827a0eaa7d7c92b11f93e861b3841a9f2727bc7c3c53d09b53dfe1a381f1083d3dbe03d807907d207f40d34f6b8c2e44747afc8c911ba4a5c3204ef1889a282a769c51f0aa2037a377c07f00fa1c7c39986ee9d3701fc03e871114162854746c6690de11bbe3778a149c4704f42c94e218ac21812705c07f0a2620226fdc08101f2037a48ec8f51239223e1e083f8842f1324266842d042d213e44781d1109d223e4478fd703b24102447c1d703a6076c7ef484f83aa074c807484b83c6041c96c484580ae167c499888f029d20f63368706904b182c0e24815807e02a229ac3390ede14843a8437b823649820c2c71b0a0105de15992b082630dec1c0876d057d043e090838f032101d6080807481c704540ee81ad0321024e12b825907220e9a01dc2eb043a4682018c031012642ac01d8ed301c641ca072c37f01ba155a071c03b1da605ec0b2816f21de40047d981df0226054c2d790e7020a388c242848b08fe43b487990df0eee19642a982110c2242d2060c04f24e900ee080803b20ba05b499e403b818243b401d80e91efe3de2060d25d02023ecc0b9815d21de400432c8f7f03be46b40398215056e0dd43e481c30aa618342fd403ba336422410d8059207643b413f91b72336422403d810f00760e7c22f90df1efe3de40d084d7012a201440a88390fde0304098409381c6019c07180e1012605dc746903501ca490c7af41778126038c41e803102ee06147788e9a837323543104185a572038a0bbc3271c42466c0708073235209ec01f934b0a6a03949a64093812605dc92e8e8c82ef024c07180e1107a00c4412841703c208540bb925d0cb23c540b490751ce905de07180e1006220f4049882503c2105c10781b524ba39040748f128127038c070883d064e00c40498e8d1f42466c81b803b073e09fc22f92152122410c1748f5f24ce06e48b0803f07560adc8dd90510155024e07180e1107a00c4049884b02ee21140c2484b8cb2061420b81e104290616193884f233646ec01f807304f64d22049c031030a024c422c417066e4cb2049c0e3006220f404980e9064e213c8cd88451ede09fc9a44845806220f4427919b030a212c0cd81b907562112425d32523710616071818501e60584810418581c603846fd8185128a3a6a0c2cdfb01c602c4070883d064e087c0188825066e105c0f0820f033606d40c2884a9bf737ec7f2815d1f5937ee07180b101c220f4193821f0062024c0748dfb066e105c70581e11ed5382e73a8f931c163d448cd91611fe209ec81e4f6b841e066c0c2c11124b206126fdc84f23363dac8068ff104fe37ea7b5cf6b02ba3cfa7b5c32722c209ec0ae8fb6909740840748f50904b4974427417782ee3f240ae902282ef05cc0b48f9281c705dc071882510953c1e2cd8620904b038c0bb8825107a05dc07181751f964182708c67520d520960ba882490f7009c08b811908ee186e34e87aa81c705dc41e8031020a186c0b78fa101c6412c43d8e11042a19640bd904c9c23041406c80db03c2077c0f1903f1fba413c0b38f6b209a3c1c983487b864e016403e8417207e0a2c0bd8165209a3f748bc811303be49049568153209e4bcc2d791d70a2a411a071c16f1f4238440828327043e21ec7c3903f066e07841078215033606d40db8f5f02f6038c3ef904d05d2193c7fc83809f0f21ec082832700b201f47c38215051605ec8bc904d2482193c827850b03b6475a7c3c10501b2078c827850b1ed6077c7ee4f6b864e087c02c807d03ae475c92092af1f0e45e243dc32700b201f420b903f051605ec0b2904d1fba45e408981df24824ab40a9904f25e6142c8eb461b806204140bb883d1ed6186c43d902503c2085432c816520ea3eba812c031107a05dc7b5887b0c3640940ef8fcb25fd409608282150cb23f2c0bd91229f5f05ec811487b864e087c20b887a8c3700c441e81771ed604147d78337082e078410a816520ea07840bd90230c9e186c81281d525c93fe63b487e29f5f3ebc7e5c28b1bf5) (ReplayFast.packedGroup 6 0x181c3dc894707c21ebc3e98087010201dc04280830fae20cc42b8879076626243ef936526ce27041648f57079240ec7ea83c705f6022c046838d071612c4259832303ae491a9b3c3e10fa61c4438989b7138a268c35f926ca6cb060c1f08235074a0eac1c381270ffe0bcc0d453638aca189c2db5357810e020401180110e264d5a817c711205d4d86226867aa6bf4d1c4d952d1917615ca7e9c97f1fa64b34968535d8c2213fa968c63507c21ebc3e9895126ba4b444d389231176238c040808326c207c49af81bca6c3021c040864526c218444d189af0ac24cf42b984d709a205747a853618102020c0e1935f824e4cf44d7535d8102020c30781c3027a0ecc4c44fd392fe0f843d787d3259a1f5c41989af0306066c31a80cd0186020c10881f9034a05747e9535b8e3e0fc43f253598f4e0e929a5c71726954d5e22c850090d323bc4345355810202141b792f8a68f02040419346a6a7049c0e1534f8c0e17a44c1534d91ae475a9a5c0870102152c27f53498cd219f29a3c60b041607029a2c4af0dd54d0e25785fea67b1764999c5610ae94cbe2af85c70ae94cb633482c9095e1bc2995c081003e0044041934f03794c9634887aaa5ff14c4707c9210ff61d723ffc7d3010a020c1e48e0f0ffd4be638c831690eb0b241e486ed11fe21d248bc91712414bce49088ef0cf54b9616486498c921bb2426c7d307c22132950c9210ff61d82817c087010a4cba4bbc6c70d7e25da7b2c24d06313d667ac92a11f4e06847b24f599eb240ba971d19b08414b7e313865ca5b3156427f52d1934e175c4d952cd803e03340a847fd8ffa15d2963c3470ec14ae606880c30ab14ace2b088ad915a24f2958ca150ae54abe399877ca5471ebc3e289291f3723ac3fc87910cf93d667cd81a31eb14a860ce819f1e714a2602580aaa4eb2c242238af6909b0b244265263845e08c43d5525b8f5608c41ec52598a2610a43458464a48701fc2888808a44f0cb40ed880c8c6f18dc310521581f60c1405551f5820a472e0f080dea38f04148dfc1e301bd46ee2958474a3730ccc18191b784460b7a8d6c1e1066e105c204518fa31e3ba414590b2a32703fc167518f853e0a1414e8ecaa2c31aec8aa90cf0d164522861c05f2185388e30585e90aca388a891c6690cfd44860289310a233426406f808307b127ae222844913d543ce26984d11e7543be3af90ed8ff624ba873c8b711f9437e7a181671e55432638787130989430e03185baa17f14ac3f150b9820e03e47a0469d8b5610dc3f1869d08e142d62fe84b4a1571a8c13c50a5866e1022395c6e90e554266042833d01bd42468ef91970e261c22844c121245d39d673f86e91ce94206028802aa0e719bc3d5506b8652087c13592f907ed41861b6871b013a0c5a82ec31f06a620449525059863e087417582cca0a30374065904f84e6413600a806aa0971d641ac50478236054a821c5ab208314a423a4fc98a463f2281fc3d1218d40f6187838581f602aa1bec38501920df281bc41d036e1f7a81ac4212222198a812ca6f07d2330a811c6670cf9403e2af85c10ae9403630387dea003181c2c84149822a06420a2c149002605127fcc11503253f5e38887de9f9310cc2384fb791ca23f222dc2350749114e229801708b53bc61a6853f0d823a6e49087fb0ec5286607e80aa942b22ec4914a0b871e0f62502c8b511d619ec3cb857293ff0e3c1d449f7871e0e9a4f7c3750ef527762b285949397248447f86f0930715942c949578f761f7a4a5c20b0839234646e863e915b22dc2ba47ad86ea10823c3c8330fad1bbe0ff86448c9323e449b43cb93fe22b446688ff0796192437787871fad1bbe32488ad119a23fc5058fb71f922852324c3cb115a233447f86491fad0f2e45688cd11520f2c502807f00f2182430389ef13ee3bc426e4649915a192450c87d1119e1eb4377871513051eb63ef87ad12451bbe45688d110f220cc46688550796281403d807900fa0bf41a3834d13ba272c20c81f10416069c4ab46498dde1922415c35f258d19267fc87d10c9222b446688ff1d3620ac3f2464987962814315862d115a233447f8e9b10aa252c03b807900fa182c32489570efa0d1c8fe89dd07d21f9419b80df06e20bf44c14ff98fc61bbe45688cd11fe1bba7eec7410e7e037c10485510cbd3f2e3a080de8413082410180de9f0f04f41d44f6f869a0bf24fec3450ea122b645689fe932b174c3e248ad87962814456807b00fe3884301860513ee18542ae856313fa17a42da865b23261642456c07b00fe181c456490386de1082456c9ff1c4227da26dc2d70e110f2e456807b00fe136c50a83cb0fbe1ee44fb8a0b1f6e24044678e2113fd0f2e4ca807b00fe01f47b78903120221e446789ff0c06181471086150f3627dc3f3860f07e2255c1e583e91f953dbe26d8fd6932b136c50a87cf00f601fc03e8995124624dc46788f90de21e5c7ee499580f601fc03e87830f0a1bc448089ff119e181226dc4db13fd1e1e7b787df0f761e1c4ca49cb80f601f41f883c707fe272a26dc7d109b622b403d807f1f0e388491389f69f0f231c4158f6f126e1eb43ef4f6f8fbe1eec3d1899507be0fac4e5898305ae0f4a415c8cf0fbe1eec3d6899512461e1e1ef83e51f95136e03d807f00f21e1c4ab860f0c2227dc4ff89ef1c42)))) (q (q (ReplayFast.packedGroup 6 0x39c4a05c4791ced4fc624193f0a8130c9c76754078ee21b92a02c2f7012d1fde3fb8542a807500c897849f2261500e24a84972291500623f848b091244ea9ffc489090a122c8a853fd843e456a937c32724dd4fb606b80c509da4fb42ab53fb906e216a9fcc7190fbd4fde13e93b6a7eb3c4c26a8e42a0c7418c2429066a7e74fcc24d849d22914fce8a2849f228d4fc623e8efc9dd33ba476553ef828640ce3dd91849ed318344c14f5d9eba40cc0d08f689ebb068c0ce8f5c8a071c6c0528502a7db0074007871708ad4fae3d485bca7d34fa47258e2b033e39229f4d3e91c62068474053e98346067471753e78e2e1c4426353e3a7c626c29f2c3b512c14846908857aa7c3199c33d53df80c64f7c7dcc48509223ee29efc06300ba4f3672b84791ca94f2e02f805d27950f1e9ef87c9078e26c429c853f1386268436d87170c1a255c9e653df8f924f7c4d883c727c214fc4e186db12c14f863db93e10daa4f8e29f89c2a7c309ec00e800f08b21b7c4d289b501a6031402f805d0a7211244d08e710e2e05848c282111d2d4f7e1e38491003a003c22c816500c6017c9eec48520214f6e00e800f08b14f66096857aa7af157c2b953d584fa0a0477253d38e261d429e8c1691ccd4f2e40d93cb02da4f3e0b08e46a797017c40d805d1f1b399c0ae8e4a903705d40b781651f19053e135881b029d4f2606b80c50ab24f1e38b85549dd309f477453c180c6018439c86aa92cb0ffc20f43c78f921edc06b80c5078e25949e085590aaa1dc498953c18f6e4f349de80d3018a007400782110c1e04f43ef83ab074e1ea404985970e36115a4b2c7cb0f921b6436d80d7018a1564031805f00ba26a44b2901b02ca3c224b2c46113710f1e9e487c90f6e035c06293c7278215541e387770ee21f944b293cb279b25841d88986a797255c492842092cb03540698019001e2594204838f25ea0e9c308814292cb4f2c4b283ad12b94f2e1da83b113154f1610a93bca7830074007845927820074007845900ba4f129e3c01d001e116406b80c500ba15649e353c98f92035c062805d003a003c36d855908b24f1e9e093c59dfa4f0e4d2844913694f06031805f02ca406c23f9014a77b017c02e93bd277f39dc0b08e9ca77b05d40b28fe6a7774dcc468479d8f821e7490743c781ae03141e353b9856e01ca9dbc32122b54ed63d287a904654ece10d93b1865e09929d7c04500e14eb68e28470a75719b438753a981b6032c10a53a7885a13129d2d22904e14e5e206829f06b106262fe8188a7230744088814ea69b015c0ec91d6a68b15ac486c43b0f55214e08b8015072205021a8c32704d50d3e0eb814e8693016c345807f0dd2087c1a4915b04ca2434423834f11061ca21a4c349059a214c939888325560d44394434986960d249a6872892b34e5499a895927420ffc6284959a7220f8c4ac860b14cd25669c883e307ba25641ef83e1077a4e54313923f266a1ef49a2939717fa2e049d1c7bb23494e5e1a28403196e270c3a6939ea68b31d49ca9363190a1ef43c6878b268a23f445b89e18bb647724acc9e1268e25629a2d23f0e3e327c9a29396a7234e5491f87bd272e0ef49ca9335247e0d1438f86270f7a1ebc65b89c51386327c3a6939118ea4e7c20193a1876e31929cfc6090812037c9cec20d0a9a197a9cdc1c1104a4e6608a922ea72f32dc3a18cbaa6c717a49a792df20ea4d8a9cac7bf19254e4e104937aa7231e243c584af271f248447f86eaa71b23fc4664955842e46ca4a6d38d129a04b44aa538d825604a44c7538b80c209cc01080dea71319a43358d6aa70f1f943b287cca70b1ce43f153838f7a1f129c0c5650f554dfe224937d8cd219ea9bdc60b0cbd4de67e485bca6ef111c362867aa6eb078484c53738baa1b049b8c44914094dbe3ee936d838206fc02380aaa6d71ad433393698cf6136445588f0a6cf248445484dea6cb0e4c09b83a8a6bf1c8433586eaa69705d40bd8644a1a71c6c0528316a077012c0574fd5810e02148694f9980ee3e649aa8fd38dbe1f227ccc9c90772258a7c5c67d1ea7239448a4f4b810202141b38e13849a0c4a4d5c7f90f2615d203bc0771335269e095932e92ff19b43a1870e92a308ec34049478a761d723ffc7650fc512ce2598f5309a23d3a259c4d309aa40521e3c76b0ab102361bf842080ef01dc96689c9011a26bc4d9897f07c21f4c0408083078e2544259860f0f9607040e189ab03e204f430b89890b9a1ed490d44b3878e2544259897e8fdb17cc8d144b3934e26cc06880c3004600448d484b30c22268c2aa84550a72111480a81651df912ce3d983e10fa6020404181c3024e12c650a933c878f26cc06680c3003e0044041819b03060f1c3e589a70422050c0fc812b1f310f1e4d9897f07c21f4c06880cd010618cc4d5911d0c2e233c7098922811b01dc4e492cd135e02340d3c5ef234502364d3934712a2060c061801f0022020c0a191a9025639240b28f8a811717b48d14077a59a25fc7e9935f12a226cc1e389af134e0f843d787d30102020c0c185610fae24dc41988c711f238843008077134602447a581a902b2069a03bc5110306251c1f0808100ee021404184b10c1227149ab89c1059212cc7ab8fd50ffe022c04681d90f320e341c586ed0fda1c8c95544b18c124d2a1e3c9af0306) (q (ReplayFast.packedGroup 6 0x6faabac573116e2452a9cc7d12a7155ce3de8cb4aae3149c3f14de98d961b146f4556f835a064aab6c3e507d62dfaab5c7171c1155a61f58b78aaa30fac11f9550aacf219c3ccc799074155961f283eb1705558e33887aaaac3011caafc0fb014d52ee1d994baaaab1ef4aaa555d96720f9c5fa555b87ce547aaacc3d907aa0cf417055578a7218faaaac6c50bc219f4aa9d1770f894c4e3dc87172625121e24c8493090e44b2aa8c93d10ce23941d0867f087e049c2cb554f8ac62e52aa6c7b518fe54bc5a54fdf8e323f7aaa5c36b0635552611f8b56aa8f1124aa2d37f25a34b4447855438ac2157c6d452258c224892aa0c449256154fe22692b0aa7b17542248572aa7705fc16283d8aa7315849585537889a2812a40d481127954be1f5952eaa6b0fac11f86c529b954ce1f38922aa6302440d5552f847e5372a84c6092a1154b62cf8f44aa570ebc5a35529858a3a32a75d3f71e652406a7588f091fb113447e890111ca22aca2482f909b9549e35a8c36aa4b1ef45ee55238bc2362aa90c3750835547e0ff9218a9cf1ecca738c8aaa3b036410752b18f664ac2a89c7b32a26248aa8dc089060154661bb80dea987026ca615517a8ca19f2a8ac0890355544e45d945caa230dd43be550f8a96197aa86d1fd0841542e095857aaa13152c32d55078f6624f447295058d8a4dfaa81c7e30e3e1baaa80c8e528b219f2a7fc049015d53f622687b3124624f4a3a88ab11ca13741799448921b10e448654fb8db61f22a7cd45929b953de1f283eb16e553d64729448a9e708fca2454c9a9922f4aa78c869074153be3599382a9db03f405454eb917615eaa74c53926d5285650a857aa9cf157c45654e58866148c26354e38f9e1fe2a70c17f0c05537e0ee81e107ad53763e7866924f14e3e3e78669271d536e3b587e2a9b3146c2ac54d78da21aec58e54d591ca448aa69c1f9243153460fc8a8698671ebc3d88c32a99f036c0a854cd84164e6a468c8c911a1532e012922ea9930ebc62b54c786ce0c6aa62c56b0055244647c8910a987051c0e154c1804e005c0a354bf8f161f12a5ec43b099952ee1db8bf6a97314c43ae54b58af2519645d88f08f0b149c19f94b48f0751943c187850de24e343025465926e272c4639464a96f0cfc3f454b585ce00a426654b38d6e4e0aa58c6cb0f8952be0838558a95b1afc3af50e7a1ce15d2a55d345099952a63c381aaa94f22ec2bc52f38cce1ac497954a58a7e4862a51c5bf23455286489875ca93f0844210549d82120e0aa4dd1b50f5524b62b687aa921724b448554998ac238849038572a92f11245028928a92b014422c48db918e236aa49c015028d5246964841aa91f1184346548d889247b2a45c46f0d5952261d78c62a90f077406f49cb8f9e272aa42c5bf0f99520e0fe92189f6f3edc33e548191ca51fe2249122a8fb24a43e2547b8a7e3a6aa3cc5c91af951de1b7841a9f4f08a419d82e69f4b3e942068fa6a8eb1f3c33489caa8e7175c2e08c1e86930c7c1a4539b8c164e6a400c2511001416e0e9905a918b044c462539786464e5a9b5c44726d521d61f08874a09703d4825522780b2489a835c1d720d518de2858636a49f03c4927484583b22112447c329111d21ee295887a921f0a24487400381ce000aa12c1031289250e0768942a7ff14c49ff522187c64882a01c71528494fc624593f0a8035004a01418983aa0622a38c7b9270147d619b91f482ef04240bb42cb86520b2a430c0f110c124fe289893e9277143c49d4935865624d2499c05b126512d628384b4a8df07a40c945038c22140a9abc60926ad51b60ef8152a8d71ac481150ab868642aa95fc0fd257d01be080806ea8d307a409150f18e0243c2413c33b104d43a60288456a1c343a4870847f1da9519e36b8470a8cb1e5c30254638a5a0cfc06f54618a4a1322a2fc53d0c7d45d6105937a85fb45d417e545d825a4cbaa2dc6d90f91516635787c8a8af111c33d5455866a09daa29c22104e951463d386a8a1934324384544f871e0f52919c2a52465513607e80aca53f0bac94f544b843609fc1314351843e0d42812d02507ba0f8c53f4a8187ba0f8c5404cf38d7e1adc6795449889a448aa23c6070b2505ce0b98e46a88b1b0435c86cb1bcd4ffe2429412925b4fcc496490ba7e63c844858f24a7e74ffc9f954438d9e1b2c591544184360cb4131481581ee2052a1fca37147e113451c543d976a11345cc543b844609628b3c0e90a1a459aa1cc7ab24d650de338802aa86b10ac42854338bae4a8a25ac42709a212d2a18c697267d436611490d884d30cb4134542f81fe01caa16c7130ce61304383542b8c164fe2a14d4291a2e171469e54298b82172c6905427844209e2a12c2d70629508e10d8263048a20dc41f4f978096029a72ece5d02ca3e5a2e6c5c70b9a50862e98d92a80b01148d448078642086c17b9405100a201c41c87f304820eb41a953d382024ee29d8c68b2761035606b80d50e2e4f4aa0fc6110389503602f940d08fe121480a541d8c1a165a78fc4791e3d506e2b08572a833237432253f784364fda90cd2190c89505e32987dea82b15bc3d55413a826124424b9146a82744b424e9130a1d70cbc19390ea9307183c4c154118bf617e4a07c60d0aca165a74ece971d3a11e474c540986425022a06c05f00ba) (ReplayFast.packedGroup 6 0x3646c800cac57157caa255cfa8b259826b0d4592a5d30be2ea844907d654e25dfcc2f177e316c6e28d610a721f3cae74bbf8fa258acb1e95f90a7258dc5df563d875a301ab15cd0b2bf23502617c8d118b630bcb14c3ad184930be3e78c2f0a72573aa7ad4f51279573e3d996372a3e0f9459b4c2f875a300a468c7d10ac22344ae7844d2bf2176495883e5185d573e2b087d12b9e1764aa048d191a22fec2ec84492ada54e2468d5f918a905ae468816b193136c629c8d0a82d723440b58c9c9a532814576c895094d05ae4689623071e1edc334816b15da58acb1e84470a7204f4b3683a90b7e08d433f88f111c61bba576cd070a72111cb2f8aed0bc619fc03486c9163f23c444c84a682d71f3c468962302d62c7cb1586c90a7258dc5604b1fac5611349be88f111c6175457bc5390ddd05ae46896232c5605ac3648aec82d711349be88f1113222ec47185d50a7215ec322816b094d2346b11838f15ee2c7c6948d971ada183c09e90fb0bc614e4ade88d11b61588eb1187c89a532bdc58f87d1071e58a4694966f2b862e7ab37c7b107ce582a694c38f1a3a14e42f1860f027a43ecade88d11a512c7e58f87c8accf1b245794b1f8d5e588cb338d41076a2c7ab33d6290bb25964a94c23510152bde57b87c8a8eb1ec425787d1126e51d4a9d8602a26712bc226941b293222e40bf88ff2a520f6257bd5d5071e1edc35796232cce2bdc1d283a723d204f409c81b30be609643ef82250e3a1d942d287e295ef1f443db966d15ee12bc8998d19076a2c22899d1330f8e59bcb3894e9173959c63d883e7127a5374472823b24ea4df2b37d4e91a3544ce22985530a72111c899566d8c1e04f42cc83a900a259ae9358456ac470e3c3db86db2c45599eb3495f92ccd59a62b09664accf342c1da8afeaccb1754aa356639846306460195cd1af711346bd4c2f985e57042269538ab9f0f94ae756619a162dc4a978beeacbf2ddc11d8aecacbb55641ec8025005215bc93156238e3a1f7cb11961cacb71ec4a6e4603918e23e43015659889a506cb2bd4650d012c4e58983b51a5d59562269544aca70f441119642aca315d445c88b50ff623743ae964fac8218fab26c53b09b1592e0df81c1008e051ab24c343274954ce3e79532910f1fec44356198f66248c45d921f0f1a5862b17c5612c5e4472b23c0db0aa959161ff8fe52c87565417055f78bc657da7bfc8cd11921fec46e87611efe190aafec5bf2bf9590638f86150fc558fe1ff8fe52b2a0b84111880aac7b2c1c1da8d14ac77047c0aa5639ac2218fab1bc7b30bb2556ab1acb0b076a3472b14cb01076a3432593cd49076a2c9a57bd62915ed58ce1a6834b15d558c61f882c51fc958beb0f88caac430f9cb10562d91765862468c17f11a14a861a683e7254158ae57d83b51a0d2c5658a83b51a6558a61da8d04ac4f15ac3d556258a361322b11c1b3074d588649e961f916e5866b0c8574922f0d3448b561d871e586e8f4880aa2ff45fcafa5619824e0e9ab0bc1472be548465cb84450a7204b4908863eac2b1ed46c28539025a26aa909c4450a721754909941aac27232c45b941aac23238c48d560fabe6583602581c2ac1714e4a8f4603895e45bc30187972a071854a815609869a1d7aaecc015004a576226ec2f309b9581e11086a8ac0b0f9c5ff560381f61082acbc3ff2b2d26ae31f88dd116a26aab00c525098d57fe09381bea3db11148f655fd8c2a18faafdc12d2679538630a94e0abf3158425785d5088a14e42b984d9115222e2afbcc01181a304c46d8c0eabeb158430055f3837e070c07c80aaabe315848b755ef916a1fe43e887930f9e57bc2b94dbd8fa21f3c6de55ef888a358aaf6c3e7127957ae365921eabd355945ff83e71685579e61295c12a7157963e887cf1b09578e3de8c80abc3175465555dfa0ea16daaecc1472b7952162ed8c7ca8430334a4252d98102021c06180d125b135ee2af92b08467006c11982d901bd17366bd85d50bca17346bf4d7b9af6176caec4d7ba84235eaaeec09b01bd576e04180212ab157662e18daeabaf017403082c0ab330ffcac587e50a5a18cc066959891a3447430b88d091b712bc29c88daabab1324ae9c5252ae157461f3951eab9f2cc41f38beeab9b2cdc1f38bf2ab9719ac39086ecab931f443e78c24ab8f1efc5ea48db8c7e236c30155c5871e570e09e83a6ab832cfc1f38bfaab7f2d041f38bfcab7b56941ea81e1037d56ee041808507ad56e606180cd042a4caaadbd5b3005656d60c79558ab670e541cb802aab63020c04081c2ab5f0ec456755ad8f7e3162ad5c2150381565e1eb80852b2d569e1d695a6a99f477c26494cf0b7956a61ff841cab4f0ecc63355a5837e070c07c8214ab471f443e78dd0ab43328464a8c77197a185c8c1559f8fa21f3c698559d8fa21f3c64e559b875a3172accc1e92909565e1ff91ff07ae565619f87e4ab271efc64555918c6614b43f2558f81ba18caac6c3d321e21eaaab4c3e52ad1562e1ff87e6ab1324dc463916ea43b0fac90e558787d6178c90e55858c2e23448af551f8bc6547aac1c207083d4b1e963841eab0314842ac557f8aca17ac2c8557d8d521a9cabdc52b08dd521606c81ef23fd4d4e357948490cf1ed449e892110ce21541d0935305fd55e604481c2a6a702249a9557783e2))) (q (ReplayFast.packedGroup 6 0x1ba421f921d25410bf604482fc98231b04a974bf783fe2e861a684152c6254a44764b3b8f62190a433c23f10cd2c560df95a501b207848ff4af5875a56ba576c6690dd924e692d95588c871f3c8e0937c85fb0f9c1a682fc82d71edc0b591850e2e2bb4acb83ff2b1605fc3f286152b3258fc38f87cb0c8624e46588d95162a2ec457a8ba0962b08fc1f587b5124624f445d88cf162a361c2ea844927b124e63da8b3b1a9214fc7bf893907d62eb4afa8b9a92731fe449c891303e24b1a59dc53f0d821d7448d88e30bc618fa593c12d2bea481c99e4b158c021e5ca8046438f6e461438b86431862309c60a8af58bc64842321c71f0c86308c608853f1efe57d2321c71f0a7e1b043ae891b11c64a5c3214aed95da0eb457a4b0d8a7e547a57acaed18be2d1c3da8d6118c52bb60b587b7230a1c5c5768be117b62f3cae487b10f921abc57a8b2c95db57140b587b7230a1c5c57695c917e22c345fb4b13889254e2586c7b32b921f243578b0d07ce2bd44908c39186223bc9bf4b0d967e2cdc2b0966516752bd61f3834d28f52bb6609818d02fe020c0b587b7230a1c5c1c788a315da2c341d283a70f92468c11a91e3024e06b40d886af05661b642df85f315ea1f8c30a85a50c5e0f1c3d580df0cca042c2988b130f6626ac31f83e711ba23ac464867d2bea2eb2589cb1322d23664b2d8d9e9627579458a867d1b2e2e6c589834d1c4a556a58ad1f111e12c36576816b0f6e461438b8b0d1aae2c5459385610f921abcb328d6c9b2b1f443e78dce9adb0ed45904d57961a304c3e491a30b7e355a6a4c7d10f9e3712603c53f27752c36576816b0f6e461438b8c07076a2c32603c16b0f6e461438b87c90dbe304c0418c070fc6468c1e3838f0f6e17cc2d283a5074e1eac11281390cde56da603c16b0f6e461438b96350f921b7c1c78c130e3e301c34887ab23461abc30887b70be6589c1d283a722da116411a81b109f614c43ae891311d64d2463f4b138e422e746ca853f07ce07fc3d8893895db228c1c78c13031a05fc041816b0f6e461438b8d6d0bb22bb41d283a70f92468c11a91e3035a06c435782b30db217cc57a87e30c2a169431783c70f56037c332810b0a6218fc46e88eb119219f4afa8d2e95eb1c5c3088c0701aa1d4440085212c4e10c427d4aed8f6e05ac8c28717071e35b42ec8af51a823524579966708924dcc034853f15d92bd63db816b230a1c5c1c78d6d0bb2228c609818f031a05440bf808315ea1f2435786df1aae36c47f2936b0fc6185429f863f11ba23249b995f516254dae35786110f6e1f8460386970d221d342dd87ab0ade1574014801d002e49ac06f825901360ea427d81270a6259426d8c8a3071e1edc30883d12ca60b8493187e507520054014855d180e049c0d88459243a59426abc16b0f6e461438b86df0d5e228c1c786110be636c41d283a71fca48d40938139036209640148225044e11642ae8d572ca2301c90ec53109f548462248bbe95eb350c6998af5089215847c5c6c92a89389e29f86c126e652826d8c7b707a20b8493185a50fcd35b668c8d1f16e6347429f86c10cd235b41d287c9046a1b6433e8d1b11d61c84a504d6d95d658cc11d8f8b0ec5304e0b586112c3a304c1cb964b072a537cad28215028e011c0658017009e133408384fa872b0e541e6964297ef304460a8b330f6214fcae84bf197f62fcc5fb8bf117fa17546b1c4490d821584aa24d578fc616c43564d53a23a233ca994d0d8fca30be29687e698275764aac4c099a5e0f9c5d64c078a4e24342664b8f9c424e3437548db805215ba451c4050fca0cfc7f242f98af251949be416b82d6565c1ff958b02fe1854acc963f18360be445187b511b62e3c5cf95e50a72561a5c7c8db0bb2484c5d783eb2c29236e6b68d631aae30bc5c748a3984a30249098c1285f31f3c17c88a3180e354c6c085e311b5301e3da85d518de14e49098d0c91473044603921318450be633487b10f9e0be4afb8db10a72111c45188a5172d228e2578603114613626d8c7b1114a2e1260dc7b70c1e17ac3ef93870e390be633487b10f9e15c42ea8449177e0be460d85391a1b48749084c1b8f622e1c452c3eb047e137ea80893c85f311242ea87b1166e300c29c863f11ba23ac45295ef28920be426f4bbfac2657d259acfe52c8a088c1d2416b966a32bc59a8bbf02d61f3c60d87b51a1a0f94b058c6e9a1b1ed43e78d0b16f634646d883eb0c1e248c45588cf1a5e12bc26c915f087e55fc6934c1b98222fdc59d83e71846301c29c87cf095e57542f1951f2b0a389c2f58c1a96eb1ad48114b3582d62cd45ba96291a622dd63d887d116ea3434ab6960b18e53436ae0960b18112dd65fd8d0d16fe55b4223823f28b2470a59ac7b1177e05ac3e78b3516ea4dac29c94f707ca547aa7bc5390f9e1ec4ae6951e96eb1f3c3d88bf316ea24f447295cf088e448c11f8b7696eb0fac5bb4b358f9e1ec45ba936b0a72111c25784d9114e228c45488ab11ca231c490953326fa457c1f28b350d5e2ccc2f587cca6d70eb45e84b75abfa1f3c3d88b75124622ac62a8539088e12bc26c4b758f6e53dc1f5860f16e21f7c29c84af0bc61c749b5958516fa2dd42f587c6abfb1edc5f88bef0c1e14e422384af0fbe4dac26c871d17f222a43e3938511c257f25dfc16b177d) (q (ReplayFast.packedGroup 6 0x5fcafa517d8f76303c5ac516d8d7e2d5c7bfc5d7071e2d3c2b0880b046a4d24b1688f09a0f175c3dd8d071efe318c1f38c9d2a7232ec2268c0f18e53dfe68385d7071e1eec3d887cf1efe0f9ca99893d117630c48afd00f21cf1584b0f500f993e303c6354c31889a36c4618857a9eff341c2eb838f0f76316c8998c65181e31526e2c38f0f7624e41ec87a521b21a9a476c38f23d20f641d482c5024e23b2683c5d7071e1afc6838c6307ce58643c495292865341e35f96690d7e175c1c787cf2c320f9c62d4bf7aa522e825c4cb8902d62d6a5dbc62f0fc52e260b595a30f761ec46338cbd19420f9c6a487f9124231dc4428855181e2fdc65f42f58f620bd43fc893729ba244c47c875f05d62bb259acdd3181e3592574c251075123f61ce816b15d223f45db959707fe562c041818d0fca18bc5e989a51906553426f8b3485eb0bd448988eb11f64d241788aec966b1afc64248fd871e23f41ff8b348b83185438f87ea873b170464585c11a0e2fd4ac98dbd0f6217142af8b89194e2d4433483eb22fa0e74a734b898b822e245ec45c18b820ffc6838dc52c7e3dfc8078c910f622d34a9786b30d7e323c9158c92a01f175cacb817f07fe3dac64e87cf169e0faca894f7fab2e05fc5ea85d707fe3dac5eb4dc58b82565c0bf816b17122f8c6a9cc952b461ec46a983eb16b5354e49188cf223a3282683cb8915d20ecc5e94b89ac7e1702574c16b190d17065c485c102d62ba45fa83af171217045ec4bf582d632aa574cd3d1efe2fd22e0cd530b820ebc5c48d071aa617045ef8b2d2b8e57242eb87b107ce54cc90f88cf130e2f5c5ea86bf1a9244748af8be117a205fc2548dc48b83354c6838b8902d62ba42e08c9495d305ac80787b12b46559449188bb194215842ba81272b46325457495a10c2e05fc30895772435403ead187b11686307c614947318760f9ca9986171a9222ec467921b2bea302c80781f102fe1844aff4d539aa62e245e78f7f98c62d1c6e7c7b12a69371660787a323e21c5c30883d907aa556420380150052530c84c854708b213e26e0c23f07d63154a448db18f621f3ca7a4d6d8f62319435f952f18c5354e0b58c669a0f05ac5c48bb798ae321c5d3c3af17a52e863e2917726912e265c4838f0f7605ac6a98ba1181e341c6b68dbd071e1ec42ed8c970ac2587c49e83e7174e2eda6b6cd391a4a50a47bf4d079bc237045dd8d3d1a0e35a25d0c16b071e2e246a98ba1076e34e46928d3b28521efc2af8d5f8d7e1f144948d5791d622d49a48c310ae92e865c48dbd0f6205ac5dd8d3d1bc60f9c3fc8921110a21545d0816b1a7a439c5dd4d539712345c0b583b71b25341e1f38d4898370f9c5a54c0f8e2e46125c4c8fd071e05acb0e817f181e175c5c44c0f82fe2ee63d88ae897130edc62d962f18b12ba66338cbd16b632546a98ca091fb05ac6438603876e315a26fc74123fa560c06f4395a8ca448a17cc6c915d105de6838d232cbe11342af92d1289105ae0b58ca302d6329c1ca84df02ee0be4334816b2b2e0ffcac5817f0fca306c30a871f0c062eac5c48b99095e2e3a301c6690f9e1ec447e8937127a36c46e2860291fb47fc1f58c0f0ac223f226fc17705f20e540b5916d1ada45b43d884df17562e24a1e8b992a724d4c32144df8f6245b43e7892111de137c5dc8d49180a08fca3f4bb9984253cc6af44df9aa2355c607417785f20e540b5838f21f605dc26f8bab17122ee45cc44df871e1ec426f83a5046a53e26a4c7cf1a91137e1c784df1b9d2ee62ee913289bf0f9c2ee8f7e85f30e540b586112ad60be43e58bb924b6325c9b592c7047e19a43e787b109bd496e6168d9107d6496a6d8c7b1126e24f446386010ac236c4607536ba3fe0fac963d297181d4aee3e787b106024e3a92dc23f24b52ee65d58bb917324a5e2b0921c85f30be43d894592a52537292dc7b10f9e520217cc16b072a1844ab590fb02ee325c6e7856105f22ee490ec6c108921774aa242f982d60e54308956b21f605dc64b8dcf0ac20e3c1f38d3b074e1b04224812705f10e56acc839491fb2ce46028c0f095e11342ff88fd11963a3447282f1224547fe61083eb175547c601295b4a2db55a4aae4ba797562e245d38b98a1cf0f9c0bc816d29ce31f25d3cba70b8e44ca1cac16b072a439a301cc210c0630121cac395031a45a41e795c30fd945a6ac887e69eff34b48998d08872b05ac1ca8f7f21cf566c5ec4f7f8c1e0e3c09e95bc872b1edc3e787b102d659741c783950c222f64ab4892111de31f47bf823f16a13dfea248c6c962b021c95d43958f6e1f7cb2e839507ae101c1cb838f2b722c54b258f7f028e03e408380cb002e013c31984cd0fc613ec38e8fb78eca1f227bfc2152c953896472946a9b9f2e641f38d169b8b371411f8b4e9b8b19a4a804db1847e54026cfc6c900d22c7c4a84d95913223c20d9c8e511bd05de3db838f21f658741d283a70f9206c409c81ad0366108420e87df066e0acc0bb877304b21c741bf802901961164a5584fa9b0f1844ab54d57847e355a6b6c7b10c1e17acabf87cd087e1abc3214d57888e448a6a4c4af29f930c609382350751308e29e9218982704b42584c078bb2301a17ac6690ebe0bb417a8fb715d923b68738aec860312a41a683e70f621f5c42b8301011223b449088ef2246) (ReplayFast.packedGroup 6 0x158421d8dc5167a1ac43909545131e2e3a442c16b0f6e576c8f8965d183e2e2420283f10f5606340bf860b2ad61f443d8898b110a30e45fe95bf183a3054a9985632a72233c302898f887e12a4593498b93161d844c74885831a05ac3db95db0f621e6c21d8dc50cee00545fc83e7069a1fe4442841503e211649bd8b270c5613325fccbfb1b7a2fe26e2c16b031a1e6c33895b7014237143158209297a507c0278b269b8b1f8c9bd874d041135fe10595a89adb15842b18d7e9a0f05ac3dd91f12bb6597460f8c19138e35b221dd26b08762c9a60cc7bb0f56341c00d800f003a19dc1d287c90db209625c6c16b23e2576c6e28c291832572460687b70abe597460f8b8d2b9a55026e2c9ad1ad936f6358872105e935b60b595db23e21eecb0d8c1f1a0f1eec3d5818d2bb605ac45183a70f361eec09c81ad26f618aca5e9311164d307e0c6856f003a49ac21c8b2717eb1014aca83d2964f182c3cd84fb035e026c9bd862b01bd1e6e2a6854501bd1bb6307859285db4e348b7416b82d61bb4176838f05f91bb659382ed02d60bf61d98bda85db0bf40b5c16b194e307c0b5879b071e2f620b5c6ed07660bb40b58cbc8ddb0bb43cd838f17bd0bc611f83eb29e2448a176cc1f05da341c5fa879b071e1ea41ff95972b161f9430a85e5165a1c7c20e860f0cd21f3c3d881f1035a190490d859711ba10fc47588fb22460bc43764d53a8c2533a683cbf50f3605acad3838f1821307e1d98bf582d62d6c0b587b10f360e1c1c787cf0cd20bb43d48be30c1e55423cdcc1f0f362fd261ec7cf2b1130ee3d58c378cde50da60fc3b3183d3096338826d0d51307e3cd82ed2b862f62609c44f0b2d2ffe2b2859717e3014422b8bb980520962321c6c50c851e6e5ff879b0bca0bb43dc8c1317e2304c5dc8b2717aa479c1ff817f1ed5304e3cd8b2718230edc5e74bff87661e6a5dcc79b164e0ecc5eb479b85da1e6c5dc87b917e315945c64bb982d62c9c433d5a717c51e6e3cd816b164e479c5f1817f1aa51e6e0b58bb902fe05ac5938d0717e20f641628cbd0f3608fc5ad479b97e21f44176860f0f7205ac33495650f6224dca6e88f90dda2d6c3d887d710ae219c17d879b0eae56846078cbe97e31f4417687b902d61ec461d8b4317fe307c26f86170ac6460c6058c0f1de230f25c6c3ff171356343f24b27ab860bb24ccc7bf1911264669a83e7176523f61248251005523368f485c1835a0e9a26fd5652c090e762b5907285db0bb4651839d05da137cacb817f0b82562c30a85d707fe266464c45c185da31fa26fc2ed16a60e741768c7f297632bc2eb8c5f0f5e1f3c1f3893d071e439c64c439d85da0bf60b58cb285db0e7417682fd0b82565c1ff958b0fca020c0c6862f16a236f4653871f11a232a44d884de8b830bb417e85c118ba0ebc5ec45c185da2d4447e82fd05da170231cc3e72a0d170662e8ca7071e1eec2e08ca9181e177c3d8953311760f9c6188c6c8b830f9c35f845b8f62116ca6e42fd97ea0bb647e8b8905da175c17e86390b82565cac5817f0c2a26645a7463987fe1706a958b2c85fb23f41768b890c72264446683af2b920c042eb83e72a7211343d887f9125253bc5ef8bdd17a248ac5f086bf05fa0bd42e0921a932318e447e82ed073a2e243d895972b161f94041817f031a1854317899107d656748bf87b1193a26b4a9784df0d7e327a4c8d597031a05fc04185d7132226667af95f49323572438f8991184a137c61388d18d7e0bd2466c5d70f62567c46683eb0ff224a4a778d6d24563182466cb89179d18e647e82ed17120ffc18086390bae1d861f38b128c730bb41ff86391b9e318a31cc8fd17120bb41ff83010ac218e45f088d107fe26345fd898b0e2e599435786b31efe2f7231cc75317e10c0662d83af17ad0bb647e8b890f6205acad182ed16862ecc180956518250c065d995972b1605fc30a8b2685db2e340b595a311fa2e243d88d0705da37141f3893d124622dc46786391a920c04afd8c3d1816303c3f387a30c2a47fc1ea4639abf630ea180d5a307ce15846a48be3047e31dc308830085fb18441a687b107ce248c467892110aa24f445b87f9122615840f882fd0aea3044093863922c50c063d883e71246233c95d83010e3e17fc30a87ea85db23f41ce8b8d1a0e15840b595a31712565cac587e5010605fc0c686150c5e180446588cd119e239447f87fb0e3e1ec449183eb187626643348b8f15da137c25484af05e20bb461e8c0b269219fc3b086b10c2210fc2988c3709f61d3caee4dc582d6568c5c48dc49a0f05ac6504b8d82d62d6c0b588fd1712328465e83f107fe2e348b687b107ce568c49e8cbf11ca15843348d4918ee303c3d195db2cca45f411f8d06a2fb1abc38b89991efe549a8b6c3ff2b4637165ff8d4b07d608fc6e24f7f8e724e143bd91110ef1371633487b1127a2394683c4490cfd2e36ad18ca1197a15843d88b8d07ce0d34a9987f91242352445d88cf110a215420a81f118ee184417e85751822049c74d8639837e18ec8ff42fd83e254cc46785610c7218f4afa85ff254205fc37482fd038130462ba8573024e19e4a8d941e971b1ec46088bfe971358fc5c68b8897231e2c33e4b8d9a0e2d5c8b685d7071e3dfc35786b3169e1584899917d17222e3439c93852c3e371430a88cb23ff))))) (q (q (q (ReplayFast.packedGroup 6 0xbe65e889870e2e05dc17c4887811210eca6484df89be221c4528c9d16ae15843e887b12c4122963dd8c0f0f621f3c4528561226658845a448a58ea62d3c3dd87b107ce54cc4c7900e910f579464187bb181e31ec4438b4a89bb4e1491586d709ba101476948878f620f9ca99893d124231a4467892b11fe12bca778e8d19020b149c294e107b113769c2873909ba48aa26fcc5718c6316c3dd8c0f2266315226ec62b0efe1014a8c443b8876022426e8c65075e2f8226ec43b0112137c5d384dd0c730ebc5ef44dd875e170459b856109b917063e7863889bf022421d8c572b3e1afc3d884df17f62dfc1f5823f127a487c4728b9089bf1afc5a387b12a5e358c5f9443b811205ac30587bb0876229a22dc8fd074910ee1db8c630c0610ec5ac8d63169d10ee3e78603099e1eec3d8816b087631941f3915f127910ee3e786bf11a21c7c91f843b07ce116a21dc2032b5a357a101c5610abe348a0c6c62727090226044818d04060bfe6bf816a84070e3c433418d831a05ac3058e090e3a0e3c1cb82032c960f3c7db87e48407468c3058397071e0bc432782030fce003c1e796168407080c32782fe85e300440a395b0831b06340b5838f1afe320c64e87d10ac2221a0c6c16b072e063410588a5079e10720c6c18d0f46303c1c7838705e2158421d88ed09ba0f9458944dd90aa2d0221dc43b0ac2112442a95bf2a710bc65a78bd7089204b4178418d871e063226cc721291d06365e983ad18ad022604485c1197a136404484df0b8206348998b9308920e5411a823f074a302a0c6c4d909be02242e0816b09ba082caed860b140225ec45485490aa2279c0c691fd01be0fec20f48a98e3a255c454497b8112137c2e0816b09b2280426e820b2bb6182c8ba89850c4a25ec4ab950d0e3925561ff933491532ecc6b28c2907d608fc6d844ddab4613748998b930ec23442453c71d0fbd13763d889911766359449e8db1116e08fc6188c2889b3022426f85c102d647c45d18da11ab6362425784dd0a62111c26c88a711ca255489144dd9ab636846c484af0c16137410591750cc6189495684c908a6111c8328161202513766c484af0cd21f3c3d88d2107ce111c49089cb11de22a426e912289bf137c044498582d6082c8f8860b22ea1854b25817f242232821cac395283523b65bb8d631701221e22495e72ada4ac22e0c08b02d5137eaed816b0c4e48fc33b933504661c7c1f883ff0116568c44385c11792352c6e883e709bd17060b595db0c4e19dc119923f0e3e4cd41f883ff0116221c2e08ca10ac257a4ad195408b831eec607816b0c4e4cd404595a30cee576c11983ff247e1c7c26787b113d6158447685c126f614c43cd89e3130a4a8451049eb8f762cd44c886c108b5221e5d189f91a420f9c17f879b1b464dec1a686c103e21d7c443841493cf05ac105860b2ab20f640e08015242a10824eac4471801263e45d8c3092f70634a10488582fe2214a2e4955846a08fc1d28c16914b05ac105860b2c3a592a442d2070c01215622486c12a8919fe2af921c8cef101c0c683d485f3152c17f862b01be026c4aa4177880a1d043f2408982d635fc044817705f219dc5d18bc922662e4a33bc17701120be46b687d10cee321c8998c768cef36846a58d7707ce54fa17cc7d105f219dc4c5867f173e55b4aa0467f969644cc5a446778fa20fac21d8c8309bf1584aa042f985f22d5c4c58b4b22662cc4b1184491f162aea17cc2f909be15842b18d7c89bf1f446418449256215ccae083e71172588c57988ef2cce254217cc2f90ac2158c6898d4f07ce51d217cc16b0c16382438e87b72cba06340bf87d12bb61ec426f913305f20f9ca9992b1119e27ac300861505fd0be65f7962308920be4aa244df89be185417f89e713aa0f9c61e44df8c02233ca998c5682ef02240bb89912b4636246d48d7b1ac905de0bb8b4f193a10ee3d88d6082ef05dc5d78b97174a2cdc5c3855f2c4659543648ac082ef137c0bb8da70abe36120bbc7930cee588c3d8817707ce54cc21d88bb0abe30c46ae44dfab3a137c6988d8508920f9c95844df8cee137c0bb4677acc6303226fc3e72c46550421dcb070d9259c20bbcbf31a2a588c0bb42ff8c163f743f14233880a52dc1e9408982d647c4aed823309be221421d956501122c4c5d140898fa21ec4ab28937118e248442a88ef1ada05ac8f895db047e02240bf818d0c02181430a84a90fce1f8c202871f05fe1f6433b89c70f3519de305937b035e13fa17fc18d0c16303c60f87ab0cca19fc21f8b27143a278c95d8a20811305acaed83d52ab20f648fb965d080a101c00d82c521321f643cd82ff0c5602243f18527236510ee0b591f12bb61edcb2e8c1f0f561994452897d02d61edcaed91f12cba307c3d58665031a2e2420288a5131610ec6e28677002a25ea4c5c5612a9d25ee0bf87d10f622d1c1f28937118e18142548459164d22963e887b11149221626f88851322568c6c495131b5122160b5860b2ad632745a787b12a5e1b0464f44df82d647c4aed84df0467082cacb83ff2b16107c0c683d30fca18ac86c833321e20b8400d8029044608cc3cd856f099a026c5c487d92365137e5c68d07110a305c5a184df162522160b591f12bb6182c3db956b2cba05fc0c68c1f17121eac2028665110a2cfc599897b1682) (q (ReplayFast.packedGroup 6 0x44044e089bd22af35fc846510fa21e44ce3f191198c9a468a889d23f0fc618b40ab864d1922440426785cf0ba2444c3418c910aae11d4230810320de3c2c0af901ca2271f8c32687cd247e18b40ab84cf2202132464e89c1137a1f948888c91137e26ec65a86d90aae2b7c070810300d2482c7938ee51e2a053419284ab1026220c397510f997614c465e923f19221efc2e987c5125e1fec3b183470b9e10848465109849a0e92880c62b21cf14843f150d98e9e1f92862c607193a4784641505b821210827eec4190a6a1fa27bdc6c5195d115602784549da70e4c1d348cd916a3274a0d8449195d15ce3048573088a31ca325c1072519173e7bd8cbd0c961f9c0f087e3068a3b4c2048c630b9e1f247ee80cb041e0eb41da8bdf15be0e3c405824d11993f761a287511f6f1b641da8ade9ef74234769c64b1ef61f9a325c9c1137a18ac3258c63041a3daa325d00f0c9e468a1ebc7e5067e2fd41eb81210325173e4e089bd0c9618b432785cf0fca1cfc1068fdd18c5173e2e7864b0c9e19443158627138226f43f091f521aa1df43bf8c630e321abc6578b5707ce32448d18cbd1da61efc82d464b938226f43f3934121aa318c1db83b5197a53ec56f45cf8c9627044de85cf0fc61f9c9a0834503c2435406f8c63020e196c2f7900e8b9f193c7db959d0ca218ac3259363192227044de87bf218a1f948fa877d0efe1c643578b5721aa318c1f385cf243d43561068d7ea18b18b44e089bd0e7e0834846c3b718c510561f3834d0829416e90f92a30fa608d411f8c4f10162f7a7e5c7d307c61fe239fc73f1f95192e32587e71ef6416a839c24d1015416e63186551fb9403e1db8cbc9fbb0edc7dbd1a319793e2e96787e69f0335fc3f34f7b841629941ff8c4f07c61f4c4de89c1041a35fc31581f126821f8c65d874d0a4232d47bd865b0b7e32744178c8326c617bc6488cbd0f8257aa417c561025615d441792209ef732d430386551906468c65e85df2ae63dce35b921e9ed735fc3f287e7083a3d7e20d8ef18672471a6bfc4030802037a442c117138226f444286071de218b43158f5f041635fc91781c11ed6580c06f4f6b88021f9419c92929ebf22147af8bde9de3045cac5839910a62f7c442860704163bc432e4885822e2214ac59493073122166418bdf022e18543138c9d19220514305820b028e1584023888503813d7e1cd81170f52181c0a0804f0b223bc62f783b3197907f60fe86409da7320c2e28c909cbb0c6c18c835d05cd374638488270d59358e04180811ac52e56a008eff172a3c926e7d1a9058527ae04080c3019a27aa39ec3630e7a1dfa07bc0f70155304610587ac90cf219cad38c10904b082c4124dc5840e10826e0c569245d36c60ee922e9b53013c0a34da7818a035c2aa4d898ad610f26c2d0a91e4a0a04867435f86320c6c1af82e69afb0ee45674d5d8e6e35743be42fb85920bea12ac04d04a935b639887089acb532c16f4d6381860334ad54c29810e30a26b0c1ef07a9357e6af90d51f020bcc84a4d5f9abe0bac17b8f7a9abf3dcc177908c9abb0ccc19c87089a9f0ccc16f4d49818e591a698c0d92551348e11182e49a0f0ec45f14c899cba05bc0ae8e78987b079408d81509873079c9174c31a18a3c54143910e985310b40154c1f81ba0b7a60ec36f063530662b0855f1911303629585bc98170f7c9854c0186de0c5420f8bfd867a0b9a5fdc6e905992fe621c84c497e7017c0f5811f298a054a5f7c59717af1ea41d34bb38bc252125d7c54b14312e9e2948470973f057c815418b831606fc0ef8124972f3b8c880847f22112e5623e8f0a972310ac5c44b8f8e1a1cdc16f4b8d826600aa5c4c391072600aa5c3c5a90f552cfe2f38b3e96ef39f42cf8f0e96870d0c13948cf868609e217fc2ff119d2d06052935c967f57846434b37912e2cd629d91569667319c1da8ae2964f463c151829f051a3af2589caf515952c1e3058e0895e7045c08c87aa93571ecc4d54a1d8c2206124f5c2150379279e08a81c093c7087c82d49918a7226424e5c20901be02649cd4991888a175489b498f8e2a1f7a4c2c3fb2225233646683a4919f261469042ff8bbe233a119c2ff046517062ee85c0842f085c8d949858b8e34aa10bc217097a46f2119c2330bce0222178c01f05e125ee2ed85cf1729233e2e78d12846708cc4bd88668b8317446be4233871e576c04485bf02d619dc46786270466430c2e0497ba9460222476cf931fc9233eae28089119e234664385c71929233e3dd838f119e3064b2e48cfa3e2576c0b58c1f2cb91d8680a93dd1ce1022617f8088860316e498e85b481131d840448301182122a63349376914b08fc5ac4887876630423b0c3b3011118e630587de8113022418091a310cd1706305879b0cb6198c3158208811305ac04483010bde219a26fc42b08e510ee2a4855122310ebe16091d905750c06ae2808885f31ad46f8408985fe022417c838f0c7210ec17c838f0f46022426f8c0f0b820ebc2e08bd1165a0f9c6a483008b832f3c6e08b4689bf10ec17c838f0112137c1d785c11659137e17c838f01122d1c3d88bcf2a5e1afc632443b81120be41c794c885f310ec04484df110e0be431cc63929122fea17cc4df0cee576c452830122661d84a9582f902d522965a386772bb6316c899816b1b9e) (ReplayFast.packedGroup 6 0xb0c0f080ff04213dee268875c923b24743464d6d8cda1a9a39ac7350e1132761ab82ba8e7b19a447788ff0e7a19f2619c051185130c63e981f907c648625bbc1dd03212d0e0d88192943b48a413a49cd9162218a4e0c0850676037a4dfc2e305be08c438349bb823651ba4cac0fd0a36139c054801709892546399877a919b1ccc38448cb916a2252460c98707660f1c4e344db8cda136a447c7d30f9e2732442c47f2271156e2f0855b24451fd63e983890fe91ff61c387f48f0b1ff43e2473d95da08d416283148c031c641b7877a8bff1ee43d585810751136e38a84da8b9f1a8c5a14573864a412a27ec1d3111d13ee3888d6c895b1b5c39e44ab814a28721f2c7030f090f5e3da8c32878b044ca36438d8c0e4d8a1c5c7b1243504c619c813083e713f43ee84fa83570c8c8eb87f3272d06a63d887f882b31ec47cd408f86da0d7406f400d8b9e0564006808f189e0f8c1ee83df07c229946318bdf16ae182c9bd89570c5a18ac9cd8c31061e100420f408f8b9e056464e81ab197a0e34532860b26f6198c30a86270b7e32442b1808f19060ecc5ef87bb071e587c3ef88cb035218040bf838a811f173c0ac8c9d071a29949bd86271922158c30586630b7e18ac3168615001a06ac65e808f119618040bf81bf027a2f7c1f281f2871b00342e783e9071900362e781ab197a00341db838dab52318a1c5c1bf0382011c81e83b712ca318a0f9cc63110a479a0d4c71b011232ba006c5cf02b206ac65e8c4f001a320c30393630cbe198c648862d0c5616fc04787d30f5e24f2047c7bf138226f449583b72962318ca868cba801b313c2e78159193a06ac65e8635137e26ec2ef856107ae324499a862707e2197c9bd860914ca31cc095882f03e6060c2ba8445116622f4a4c88c7250220cc25584ad0c020f140d48621071a0e2c047800c87af313c1eb86150abe06ac65e85df0fa61ebc2e785730aea049c0958a650c162ddc0df45739176313c3e981ab197a1ebc49143d78abe06ac65e85df0fa61ebc0ac85cf26f6230c53241ab82b2173c3db83d70bfe16fc2f785ed190632442af81ab18c62654460865f26f6562c3f386090ae6299462783f10806327463988b3117a04ac0c18195088a231c94088331c4206a41e284d3070e3e8c822804f25b923060d58c6307ae17fc2df85ef190617b4648855f119a23042e789c1137a1854316862b241e327406f8cb528b62b7c3e486af195e1084224836d28362d5c45c88ef12a126560d58c6302b20f5c2e789950cbe18b431595a9186327044de8c4f07c60f8453289cb16ad26560d58c6307ae17fc305864714ca562c1f18c4e835705641eb85ff0b7e17bc64185ed119a22543db85cf0356197c3168157132a0f9c7048b5727f21c6c65d8c73195e114c29d84450d824054833815f094d2656618899514c930c61eb85ff0bde320c0ac85cf0356197c64e85bf138218b44de862b01be30c463984452a7130c6ace8c9d0c2a1ecc8fb8b7782fe45fa4cac3d70bfe17bc641959d0bda32442af87b30b7e230e09588ac83570f5c2ff85ed192217bc641855f0b7e05642e7860b0c12191c2b98c9d14ca31ccaea88bd025607dc1f48445106606940d588c30bfa3eb48328915809e47ac0a148c3a0f6134c83b45ff82b2173c4e089bd0cc61984303860b0c121854313862d0c5632746418a6518e6324406f85630b8e04ac2ba88b3117a231c41986010bfe05fc0c18c4f1186318c0fb83e920f2134c0d548c387fe107c1b6959687af05642e780d91f16189c64e8c91122a1f8419c89950cc6182c1eb8c4f083e230c6314995922a1d3c65a8f8b0c4e324464e85630c2a16fc2f78c83119a230490749159f16189c6488c9d0ac6185406e80c902b2173c4e089bd0fca35fc202834118c6313c46186630b7e17bc64188cd1182483c65a8fb70d561a9c337846e9187181c3058c8314ca171c2a8c1f7105d05662a8815922323e2a0acc8c318c615440ac8c730a8a152c4e089bd0f3618b43f18751076a1f2436c8ade918715440ac8c730a9a15144e089bd1afe44643f3455182b231cc4618c910a9632ec2a685450a62173c4e089bd197a1b2c2d0892f0ff61d8c1a385511afe107a461c15918e615342a286090b9e27044de933525be35fc2f68551a01e318a0acc53102b2154465d88c3011632f2461d23f0e3e1b2c2f3875d1226245445a892b218a52c49b1878d23ba320a2a8c9c12202056491f9335137a15443b58d7f18c6403c252c5ed0f99056688084cf138226f464888c30aa2129439f876b0e7218b465a847508c21f2464885cf197a3dec8a59071132a30f480f815f02b22ddc4a28fc4932b452c8248c9d099217f48a048c3894a1c7c65d8c912202133c29885571186032406380e10212040c65e875102ae26542f78c8323da22e43fd94590eb9265665d871f118632f42e88683099e26fc64e84c90f9a1abc34c86d9195e2b7c2238069241630c47728ec7094e053425593f7112a23ac34048c38d961d7487685a18f7e2652252c4a51976443c88986cb1979129688089c1137a15448998cbd094a19342d044a5937a27048809133197a1544252862d0b43455c3f444a58b9e440491f8c910ba244cc65e8f7b0f7e14c40ab915f0fd248ac30a8cb508ea3274230856320de40742d0815f1186225c252515f8aa2))) (q (ReplayFast.packedGroup 6 0xcac42885b31e8a14648c68683120e3d1c36380df06820cdc79986a71e6e087c3368289099a099479f88470dd2220c0c049079e9207ac081851d00be426479a832b10a216cc7a28519231a1a0c34d84ef0d263ccc79890911e7e1ba4394827f22de241aa80c6c70eaa1d5c7a08f37066e2462212c68b084a145c23252bd8b3616cca338f450ab214640ed92bca5a74b4c2de536f8e2e4dbaa7ec0df0e7e4d0428f877ca9f3040c16154f7a9ee3bfc2429136a9ef11e423f8f1c99d31f3c67454f5809a050aa79c71906d65262a77c5a70f554f462d89228a34303d48d04fe9a9de09da74fd3d11d3e05947f453d182f64f42a77d4270585539e35191baa58f345468292c71a2533a63e887d319d1538630884f89fc705d40b28fe2a90743cc7de4fc7a9063f1c26a8f40a907135c2688f3e8b9f14ac2e786a3005211da8bec01708e1421e31593409f1b0114035472b86561caa6b6c3e929052bbe3988d6c85472bbc84382a31d492bbe14b82991d9528ae1ec81e707a50a865ec8b51047e328a14dc29b03fe07e4514429b95de07dc515419182420642140c28105360a847c6828105360a84754429b85020a5414d82831d793e361448ea49037206c8be8f8ca99f0404a024f65890a11e47814dcf88922f6a507c48f228921d6335818310e9276e1ba82c2939f04f430795b0932f1ebc90d49938fa61f3c4e7498d8a7a19124bbc55f0b8a15d24b8c561025615d24afc081010a1c647b246cd810202147b246c78d8e1b34a67895f0766533a4afc9970d7e264a363c6cd299e25dc363801100421b349aa825d299e1abc4af86d10d8a25c24afc0c30022373a363c6cd299e0dd44af86c70766264a4afc3b312bd25de1db83b313191b3636694cf12ee1b144ed4977876e533a3c3c78724411b3650594cf00ee504c9aa897712e21b34507497792ee533a503c3b7133d12c650589d3140e1f4406680c30102020c4f282151ac60f740de860f024e27ec3d984b0a52b02040429294a827282c7a58076a757021c04293aaa5f31e9c352502d8102021497c4f638d5e122ca0941a19ec606848164f5d81a203342f785eb0c650a8614782a1053641fa11ecf5d0479532ea6594e11c660bac71c54e185de0bcc75454df818646a2766c3ff06ce01da75dc0cf019a01dc20446799e6219e479d4e759cea39b2422cebb0dd23b32088c11110895376add8fa100ed533e35787c91391282e04280831415532e71b8ea705ee3b3a9bdc66d26f553260b08e98a9871c6470454bdaaa64df2a5dc6c5261552de38d9184a9570c64a50c0fb0151526612683149ea71b047a95493901627dc02682dca9230fbc3fc548f8d5a1fc438354738f7651caa44c2ad0d59521625f8706a9031ab436e547f8a564baaa3dd35500ed45de8bb946a981b30343f154758d5a1b82a39c30b04ad139e27380fd0a36155aa37c20b0cb902560d08094a8bb09e415c54598c5e4d02a24cd9b0baa376aa1ec5db2a45295654d812d14a950de3a0877aa2db03d48b654338dca1a9a9afc7150cda1c2216ec2d705ba09627afc60d1f6d34361ff8d0d0fce1f947af95a89ef71c847bd935ea8530da418d542183de18ca9fdc3470e793c6e3dc8f1aa7bb4e6c35653cf868248d4138822b07494eee2d587f0a7370d049d24439887213329cbcaf300554e3e1ff841aa71b0fc41e142fb87c20bea9c3ca0528f94dee3a186a4a3b700548ed536b808e02ba778c52d1de14d8e3a187e2a16718c43f34d6183d23582774c7430d4d232e25088cb2835136635c84d885030a047748eb6850342cc1438281212d42ce843829321654d7602a935c986b2cf45f582c918694d7602b805b1ce5399e0e881c91ccd4d4e076831f043a00cc175829306a64fec12053438fba070207bc7dd062d00fe01f80f6a61754142ed9552a5bb4d3c30385e9259f013c2c85201a7ae157c90052c78ac64d0a27dc66d09f54aee30785969eef152c7bb52a98e6220f2951c085067e192a825c2e9077a0b7a612cc25209600aa93bd0c713ee097292dc34104e130be6178750a4770cfc17350318a3a11d23c1c7cf0f053e7e32d81070cb93d6e3d987f8833b3d6c0d0819d1ecd3d6e7ad81a3206108f611e8f3c96573e740cf8fa8847b3eac0cf8f9e800706840014239847a2f6c11c8b52847b08f411d8b2c8d9f1b3c59186c116551b3e36786c91bd948e606f802104e148560b0817502f239e2908c7b92019483e0128140a417008c22b5207a4c60b7a8ffc69904e547c6177831f06a547b693190c6a3cf1f7c276932323c304242ab51dd818e036c2ab4f91890a3e428abc01322ad463e01380130e26115a8bfc1ed02ad45f60b681f110364f3a7abc07d00f63d5a8b7d283276545b619292390ae5417610e82eb20b9457e79b8f310a663cd28abc02708ad0e6601480270731452e080842087330e64935514180fa0c7c175923aa267040c0394aa7954e07fc544511984520cec138511382020cd41c1510fab4a077c0df51018a4610cc23b50ed8a321cba862d237057141ee38c8314a0f3044c0aa5077868609da838c1eb02ad419e4c294911fc94196028825ca09719bc23586a8a0931afc822c7b125461e2c3c49278a03f1494262500f8f5216da7dbc7131c113d4e29d84470eba3d4c33d4fada8823e8e93b83ba9f370dd436d87ad2a42) (q (ReplayFast.packedGroup 6 0x1b47a387530eaa3d042498f430cb2212430c406d83ae3cf403682631e71075e07f81d71e660abc8c58573802e01aa0ebc0ff03ae3d24a188425802e46a20ebd42f03ae3ce415b8f37084a0014795442581fe4664798942f04f6075c79c94412506217415b8f37081a15cc7a0851d108623540ef910d2352005c95e426391223ccc131942e80db10947a484b51e6601b4290904d1e8112d607f881900d60abc7a384b52a6a3cf240ed52f1e812066022881d055e20647a3481d802a0d04139881d1e8e1a6c34c8f3d084a3d2240ec04510333cec25a861988fa3cf225ac05d01fe0784363834101be14747a0845f069f123c79d41d7896a01b2000c45f27a63cec7a380011e72078420b927f00af123c7a0400188be466c9e98f470cf23cec02b8f3d000246ac2cd80170fe221440f98fc718dd015e9e995351e8d00069e98f4723363cc414c8101000201cc40e82ab248251047994005800a00260b28e2a800b075c07f845f23b246a40398f3b1e62005c002887d0c31001613d881925060004a20859b1e6621441578f41091e3d1a000c06303ae015c9c8834f1e5a05840b2810d000a00040048f2f1c56117c0ee80ff23b201cc798827b1bfa21f444088392506510479982af05563d1c79b86790646090c1758f351382141428e91d701ea3d026fec1651c56058479780ff00e609ec8ec8f3103ba075c30c8f3705560adc7998f47065a19e4a1183ad07e60ef49174619864618622cec52b01fe01740429375067e3ce406f92eb065a071c0ee8f2b1e5a167440e88812482512c798919b1e6e186620683f68b3b4e442cd91ab077f005cabd426381fe4664798827b28824a0c42e8843239a20fc93982b71e6e1034196821b084a3d241318f35010a0cfc1df80db03ba077ca9692cb1e590efe19f808501fe01749518f41209a037a131c42501fe466479886af1bfa380417592a506aa0d4c1df80f51c1d01b607f805d03c2098c79e84251e920d14036426380ba03fc9ba8f3523323cc4a1782b71e6e0c9c10d827b03c2098c41f927320b21b9c92995131e9112d625a8f33055e1a6c82844b58a461474294850500ba03fc0f092531e9212d42ce8f36896b0cbc07f91991e62086c02c8f3f00fe3d147a0828501ea1d6422f8f3b21e6098c41f88472506226c458880d096a18648d75253868a50c4295802301bd053e36386890d0e3cf49538f48800f075c02b8007101a494c941800904d5001e0028007029d4ede03e821f27ee4edc798827b050e0b3c7155527a35238aa86fd0df1c5553ae2458f46a7a3057c79552cba7223caa8ffc6e705cd462e34d905108e145be02e810101bd457e0b08f2a865301f4194880ca1031b9c8af422986420c9c79b92cb1e6906e6219885080eb49ac840407180b6141c03f80f308f212040388f3b1e863d1403a8f370372411c40692830451411e0e381cb03923cac79685ad208d08a6283807f23c63cc48b782291e7945be82186830d3653aa114d1e31e6208a49d79526845309ec157916f1e663d24a2087e11e7106e618e831f06420c9479a8f331e9208a415791fe80e354bc797863b039e01fc23c8f3b09063d1c03a8f37008a03cc284805b00e2478c13d82af1e623ccc10d8321276e203c23081b8a09b032c31ec479280a3cea14ac1531e5508b61108f31209a08ae6ff8015005208b4115918b045208d406580ff0206040479b831304523cd41758f431e823cbc31e80291bfe11bc23893d10d3619847a382951585462ea77846f019601aa827c221054e09ca448c4251e9203fc1a18699055e413a212c59d084a3cda2cec2b7285d109607f8425231601ac8b78f40884b03fca028f3b0b3a010c798827d1e660abc039427d84fa1094345889124824ecaa99d3d31e6d16762cd859d2a723caa2cec59f0b3a3d149e9851f1e6e54cc7a0553981fe077c0a98013231601ac7a0916f056e3cda2cec59b0b3a167c7a18f450c9e46c2a96c0ff00ba4bac06f8f2b03c654b2a9ac45f2a5154ce2418f4722de50baa97c48508f238ac22f8f3aa2df45bca95c4851c5554a623e8f3a8873149421c552788f23ceaa91c4271f1a3cea9fec07d27f9547e144827d050e3d1c7988e2b2a3613bc7a0551b89063d1c24291e31c55546607881cf22b506660cc8f3524de211c44195190e51066629481ef00ba42641e880ff1e5e072c0cc8f2aaa331b9ca89c6e92a0f477c79f515b8eae1a1c1448321207e01f403d80071e6a3cb4487826507a20cf4174884705c6220c3738728a07f0c8402c915b23ae49ec10c821f11ae0ba479a8729207e431c37383cd2ab1138629180630eae1a1c144832121323cd410f926f121e211c17588831e621ca437394e509c23cec24b91d91c55493e24e8e2aa343059479549bb83e2072c0e48f2b1e5a507c4dd516f864a1d6413d80f5055e0ad47998f310d164ecc23c92831e76217422f890786b2104c79747c783d6055c0a885ad00263d0c24084891e82462c7154331a33609fc79842cd843e0b3479e828527610b3610f832f23323cc413e82eb04ca1a0c7e48f3f0dd20b34939885b06623d048c6802724c2493c79743318eb246820edcf490206214428e918d0b3616cc2d786831e8a3d0c28c89071e720cc40ed872d1212235431086350ab215543e38f69167d241e7a481eb0206147402f90991e6a) (ReplayFast.packedGroup 6 0x3cb403d803303a60d548eb9241004e4cec79e868b04d2512ca8f828b1e623cdc8cd8e2a86ab047408d85190a2e144c7a28f3d1e7e479488041c782363cb41f880571e66047401282cb038e3cd2192cf4902363cb40e983f100ae3ccc02c811f023a00cc01380251bfe1eac33682cb1e6a087c1e0832505a21ba479f91bd0fd50cb608e811b004e146428685171e8a3d0479e91e510a10c9603d803324e64aac28b85132a0e3cf2165c3d505cd071e1a8884310fe13f202bc11f023a00946ff827900ae3cf40c0c6a10f55015e08f811d004a09e4138811b1e5a00cc02b40bf897602ee1de91fe80af37fc05b80bb00ae38aa05dcf490a2e016c22e827b00f600040e382af1e5e3cdc7a381c9082603c48eb87f30301015e6ff87ab0d2a53aa019c0251bfe0c7401980bb1e9209e402b8f2b023a047c05b40bb864a3cdc38f80bf00660c74012800704f209c40e382ad0175015e0b28056817f00cc18e801f004a001c13c827121561a6c7a48f47064a3cdc48c82ab249e3d0205dcf471c560d5424e8f408173191c3ef40b78d3e1eaa019c31d004e004c00c801f004a001c799832f065a0c841938f491e723cdc79a82291e8200cc8fa916f1e5e38ac05c95b301760b844158751016e37fc30d82ca81773ccc1968f39065e3d2405d87e11e8902ee79983271e6a0cbc7a487031e7e1b9c1968f3901720f4479683bd06423cdc00f8033003247d479782291e8202fc05d810d004e18ec2fe81891052228446c84bb0c3a10a42cd957b1e7902e679983211e6e001c00f831d00660cb479c801901be0c9c79a8025218e0db420440b7823e4f42019cf33065e3d242938f3f0a563cf4214852d1e8a00641148f41064e3cd41908f37065a3ce405f80bb017202dc18e810d004a1d2417082e706060ef41e88f311e5a086c2fe8189104620a43f788d90066187c715863b0cf108a61978f49000e148411447558e021eaa369c5270d131bfc266406f8a56001c19c916f00221b1c0378f468ae7120479e428382124ee2133c3392519090e00081e582f638aa0e3c2b705561aaa0d5c32b17f5058e003831d064a45bc79b40f385060a24798919b1e6d001e0038f4503da3cac2b98e2b00023cbc1338f3d01b6031c0b191a91e86005c93e40078ae638ac1218f4101de099c79e81ab1e66071c06d80c70a1647648d48f31002e01142388f3b0d06123c00393f70ea9001e1218f4101de099c79e81ab1e66036c03f807b016e3cfc796843303ca079c7958f39000e166c23740ef81de03cc408467980023cba31ec22306060b82133c2431e8254ac1218f41018e18f202bc0571c55090e0d58f3310fa3d1c14682430da63cdc43e8f470ae638ac0d58f33018e466c798821b0cf2099a121c5731c560004797824322bd19e62128688848706ac79981eb1e720cb40f28f2d0ae638ac3698f3723363cc410d884310fe20fc41b887d1e8e000479781c7018e036497391a9081e4c0c33c8015005a0fcc79a904b04851a263418689231a3cf2369c1ab0ae638ac43e88810da60d1c15d4881818e476243ec5731c56000479781ab1e6637fc4408f37064203c443e488181b6031c06c82b70eee0dfc2ac917323b921f62b98e2b09de3cc40008f2f03563ccc0b08f2b03d607940f6887d1e723cb47a2928300f6489c424c51510923cf243ec1ab28963cca424c5190a223d2479f8433286118663b7855883b7498c17341ab83563cbc00081df001106ae36981c703e205d471582af055605847a38f371e56104c07881eb03ca07b479c84191e5a3d1403d81db1e82142c31d875b0356277c4ec865f0fba1e020edc6d302ea38ac0b08f2b05563cdc1578f47018e4b9c8d480170c323d243ab952903b63cf230cc6d302ea38ac15792e71e7605e47a181611e56212430c8f3c90931a8c2d790309073036c0638558903303c407688119e5e00047154181864a0602369c6d30ae638aa004c0091e551d56a998f468da7031c039429f853e3cda2cec1791e5d15ce0ba8f2f03be4682270c5170a32144c79e8f4527763cfa0c0c75706b1053e03186c701be426418e8341066e3cd47998f37043e053c13280ed108e220c24e81811e821ba42708f3e896b01ac715448b8a5611da1bdc1eb02a50d5636383551e6a0c7448c8f3d06f6122c715437b855644621aac31f06563cdc7a481090a424b0a191c0571e550b3e08292ea8597121479e429982ea3cba131c3430a561d42036c4831e8d015e00081611e5d000622f8f3b00021b4c79e4001800209ec0368f4701fe0a64002c2cf1e610006000800525da3cda002c0ff00da3d1c3638001000a098c7a4845f096a3ce43ab8057285e103416540579e8e3cec28e8056859700041538f31096a3ce419181df01fe01744e08f3506f60bac10e8f2d06aa20441654263868651fa002cf2b000a50ba0ebc5732319001600084b51e720aac0028f36800301b47a380ff1e6650bc13d81d704c63d0c22f87551e7a16748d591d91e6a005c0168f310cf2087c99f957b0d0616bc9378f2b107e20dc12182eb00023cda3aac45f1e761b4e036861988fa3d1a131c06d1e8e117c2498f3a83af117c0368f471e76075c2498f4283af3d240eb8f3b00da3d1c7998687285e09ec07f84631e6219e49d9847d091e211c79e8f4111ee147432c86d30aaa1f0ca0841d79e76)))) (q (q (ReplayFast.packedGroup 6 0x9c05a8f450a32002c71580f11e7a4c5c40c93fd1e6a0cf41348f3881e3206434593f71e62546c075d2e11e81002e05f805902363cb403d8033101a22348eb9241000e03ac79e868b2762002c232859b02ad03ae02b80dd023e047401380071bfe29148868f470b5e127c7a140b5804e02d428685171e8207d479e40b580b2206405f805702363cb403d811f023a00cc01391d7248202d479c80bf02363cb403d805701ba009c97e8f3d0d1609a205ac81901ba032419e915b1e6a3d1c10f82cd276238ac05a8f3c817f015c06e80c902363cb408f811d004e006400f80bd03aa07240e98f451e5e3ce4883800123ea0d047a48e2b1e6e3ccc14380b51e7a12247a180bb8b5a45fa05ac0071bfe053c2d98f47239211da02bc11b1e5a009c05f81711e7a015c0ea92fd1e89015e00f8019000e02fc06f80bb1e5e42e40788f49059e3cdc3ac850d01d6038405a8f3900ae3ccc08d8f2d00f6071c81f40bb81e23d2419680ba83eb16cc42841c782e23cf405f8027262d02ee08d8f2d039202fc0b88f3d004e4c5c02b8f330066007c00c8007017e037c07080bb1e7e03ac08f811d004e37fc9fe8f35099a1c143d5417181763cfc0788f49003e006400380bf01be038402b8f3300b2046c796807b0066009c345851702e23cbc0e491d711ae1334373872e817703c47a480eb003e006400380bf01be038405a8f3900ae3ccc02c811b1e5a01ec019810d004a144c0e38f3d0d1605c479781c9101e475c3e393fd24a2235c7a28f35031202ec39741c7817e009c23780f11e92144c00f8019000e02fc06f80e100ae3ccc02c811b1e5a01ec08e80330b3647947a281d50bfa203c46a8622830f133479f4171aa5e42e2078c0eb003e006400380bf01be038405a8f3900ae3ccc02c811b1e5a01ec08f811d0066043401380251bfe1f843d58f4503aa1a2479f8511248617f4407881310b2494446a88a10312188c1de859b01e20b9c79a93fd0d061d442048753081647f41ac8f3681e31b9c33684bb091610a479e40eb803e02fc02b8f33023e04740138dff051e3d1c0758a451e7903ae00f8007017e015c799951f1e6e45bc0b840bf80ae3ccc07880bf04d63cf205fc0f104f6015c79980eb017e3cd428280cb00b2046c796807b006614a4291852b1e8a3cfc7a481d50bfa204c450893f2a4605c61458e2a81e3015c79980eb017e3cd4282805902363cb403d803301e23cf429485230a563d1479f8f4903aa17f437488131142061a078c0f11e82004c0fd40f181d602fc79a8505019602d479c80571e66046c7968033003e14740b8851f1e7a3d247a2868b03aa4ff2075c0b51e72015c08d800701de071c7a080f11c5603b40758f371e5e105c93f82431e8503c679680ef1e82146c79f851f1e8a17f428e8f4900023cbc0de80f11e6e07d414186aa83eb00047978f3301de3d0428e8f3d0d1607d454f426baa3e3cdc14583311c5502fe08d8f2d017e07540e48f451e5e14a428f881d1e7902fe00980bf0a46146c79e8f4103f7032c13540bf82363cb403d80330a0a015c7998059101e494440988a1017e032c0868013004a3cfc0fd82e7077a06247a285290a3e3cf47a0826b890a549a0fdcf3f1e92141403d803300b2204c45091d711ae1b9c0c385fd1e8a14a428f8f3d1e821a2c21487290a7612da0c3c505004e004c25d84b9084e133c22b8f3a817f141408680250a5614b42938f3d1e8a3cfc2fe8189085202fa05ac0571e66016408d8f2d00f60474019810d004a0fc40e980b5038e07ec928826b0a0a14ac296852710263cf47a28f3f114217f40c484290782061c25d426b816a071c08d8f2d07e2015c799811f023a007c0128dff04d61a0c30d93251e7a3d1c14785150597074c0198027043e0f049fe926f0a1e20fc79f9273099a1b9c168428f800e0a241478f3722de38aa135c027016a071c08d8f2d00ae3ccc08e811f003e006400380df04d607ec43f83f1004a0d5416584fd1e690d5602c8dff0dce1eac38083548a2b3cd43aa82ca86ab278c79a426b9bfe0d541358f4487a31b4c3d543559bfe0c9479e85091e820d542878f3e86ab0d542a787332c010c962d9848a83f702d40e3811b1e5a074c02b8f3300b201ec08f811d0066009c6ff880f064a3d140fd85090a0e3cf479f85b30c3644020fdc027023a047c05a811b1e5a074c03d803300ae3ccc02c81c7101e007c00c80070a0a037c1928f4510be210c1f880251bfe3d0485c92db02063cbc79b8e2b08220a1c1ac875303f63cf42878f3f06aa1a0c9378f350e060b2a1aac7510dfe1eaa0fdcdff03f50c966ff826b8a2a3cf40fdc61b267d071e00c801f000e038407780df0a423d0205ac11b1e5a074c1f880571e660474019810d0032007c01280071e92071c07080ef01be3d0428e851f0a363cf47a28f3f0d1617f405a8909113a43b449d81878dce0b2c79a40b581de3d0428f8f450a363cfc2fe80b524a223540c3861f033618d40fd91d51e5d071e7a4811b1e5a074c02b8f3300b201ec019832506aa475c407880d2482235444681c70b360f4479e868b08ca002c13543d18b36046c79681d3004e16cc2d78f451e8618dc9a88f40838f046c796807b0066074c02b8f3300b20d548eb88d7004e0f447a281c70d1611cc79e41c7806643b437381c687a3015c79980590236) (q (ReplayFast.packedGroup 6 0x40496180f31e6501660048f470d8e001c02c8f3300e23cdc08092c280e300ec02c8f33045a000479780711e72073420880b31e82143405840b3807644ca058c0091e8e1d5c1a3871f00763d043bf897512e645b2038c03b24b501660048f470d8e058c0008f2f00e23d140e780b11e7202cc79b88190eae016443040b380e23d140008f2f039e14640048f470d8e058c02e800702024b2479a926f27fa210c42380ef11aa220c7a0872d21da1d4c37485591e7e18d478381b8816314640048f470d8e000479780072a323cdc19b916e80e300247a386c702c60004797800700e202f40e681c91e723cb4a80819880e300247a386c702c601c479b88190eae074c02cc05900123d1c363805d0016217442c92831c1609949d98f3f04323cc42198043005501c60048f470d8e058c02e800702024b248b78f35066e3ce4937884310fe002c003894101e20fe201dc0091e8e1b1c0008f2f00ba001c13d803b1e6e0ac41558f311e6601c405980b101de3d0405f8f490d0e4ecc421887f01d6246419b8f39081e0fda075c27b00763cdc1588f3105563ccc00380091e8e1b1c02e807101de3d0405f8f490d0e4ecc421887f016202cc08080011e5e002c07592c922de3cd419b8f39081e4c0c07883f281d73cf413d803b1e6e0ac479882ab1e66001c0048f470d8e017403880ef1e8202fc7a486872766211c449800b0a36147c79f8f4524b224cc2cd829480e300ec79b82ab1e6600247a3805d00e208a41978f411e9201bc0e3407180123d1c363800700763cdc02e80711e9202fc03781c71e8101c60048f470d8e001c01d8f3700e245bc28282ab1e6601641588f3104f60004797868727664a0c075880d039e3d1428f90470a523d042b98f4281d73d1c79986870e3e01fc1e58f3f0a461aaa038c03b1e6e0aac799827b00123d1c0008f2f063a0ce419b83331e923ce479a8687039a4ff42708178807706247a0810323b200247a380eb1e921d5c363805d03123d04081800703ea147406f831d10320d1c13d80011e5e3cc40fd8f3313820d0413784191e6a0c4c209807100fa0bac01d898124f61c945be41fb80123d1c3ab831d10320004797868704360994487928305d6217479a8861067a3ce2075c0091e8e1b1c02e81891e82040c00381f50a3a037c1a383430576062407541f583123d0479e80091e8e0796973952883130004797915f000200247a38189038d074e40c8001120d071e2418f3c80b70404039400986461abc0e3859b00b63d0427780091e623d240e98f430b5e4f4c89992e71e7a3cdc1578f3b04fa3cca0e9c0010b3901c60008f2f039e3d14823817880b7071c0008f2f0016001c6ff805b039e07340e48f451e723cb42d98f3d00e23cfc29289bb098a48bc1e7934480b7016ca9941c78016001c0a9405b8002016c79e81899e5e002c00381530b5e05e60bc8f4280b7000479780711e7e002c23c8f3b00ba0114614850900b603bc0038dff082612047a191e3275e054c798827b0b5245049318f34830f1a5c36e411f820e1dac29093068013061c7a38531001242e408182991c55002679b876b0a42001c0048f43038e074c06f80851e6a06247998699023d074e02e805f21bd06261428f430ed6074c0c4841304863cba0e9d26f0d06047a0c4c285064220640c441c790320c741a2833f06863ce479a8f33081a0a148bc8189a50621741a982eb1e6213bc0f2414f885650c2004c76b0a4215642ab8f371032001c32686591e8a3cbc42481cf0826071c7998059050a06243418009029e0d1419f8f391e6a474c194414f8ea2053c06f400980ba017c00441c79e6e2064003806106861a649c589c105521d4413d90808313206400393b702ea3cd47158085067e017406f41879e8e1dac2908109050638ac2ac817b1e86196414c41718aae18242ac414fa6ae17bc36e411fa3461b7208dce2b2342002c003815081e30ef4078410d8e2a0c6a078d22f1e5902fe0848266816b147c02bc64d0c6500ce20b881a801700cc71580011e5e002c8af4033a342002e019810d004e37fc08d811d023e3cb403d8057017e002c7a48339068a0cfc1a18f371e723cd479988190782016405a80f11e7a0c947a283d11e7e0624288924881e3015c0058f4906723cdc1a18f33050a0cfc79a917900ae002c7a483431e66016408d8f2d068a3ce419f8f350782087c19c8f37103202fc06e807b0066009c41f928324e62034168850f0dce061a05ac05700163d241a18f33067e3cd419c8f3710320d1479c80dd02363cb408f811d1bfe1a0c30d93251e7a3d1c14482ca8017015c0058f3706660cd479a8f33016a20fc078868306a103c605a883f00ae002c79b83351e660ccc79a80f1126a3cf2078c05701ba4c0205ac11b1e5a015c0058f37066e3ce41998f3507820cd4799821f01ba00cc013927305a21b9c37481868017047c08e80251bfe002c79980b51e7a03c40c0827481e302d479e800b1e66015c06e802704de11c205ac11b1e5a015c0058f3306823ce419d8f35078202fc40c807b006602d471580550a2e203c43f840d07e902d608d8f2d00ae002c79983411e720cec79a83c1023a0f6c0648013264e3ce40008f2f082220641a3905d1e620a9c20c8ae48017015c0648013001609ec14384b48017206405f805701ba046c796807b0066) (ReplayFast.packedGroup 6 0x144c39548919d9a5372446c4831ec9220e07391f09103282c686487f83c64c7a40ec81d24550b463cf82d08bfb04242fe434f80ba0d3a0fac63503e9098e351826290fb183460942ab8556444a434c7171eed21963368ee890c30dbc83d485f8e22233242ec71918390bae304939c835b06d41754199835a0662424c7112551211e03c8f569087159496e483f8f7a3dca41bc7191801201e073880690531c445c7435f8e320d7a17ac7cf05e9208e3e78dbc903b4f047bf4517880256521a4c5170691206600988c490271c446ae48118bce2342407c6c529ad10d621584350b2d1fbe02692168fd74c743f5406f861601ba244c6090cc507260e494f70912120423d8efc839307243f78495091a3c223f7d12d09363be20e4c1c9225d0b463d382d0827704ec09a8c368f8f0d0413b4799a70a0f2c915478783f207fc5454769889a175c9c3475b8f5e24f490f88e50f164dda3acc5e12aae237446f88eb125652fc9bb47579b2a45723aac7191e351cdea5b816a8e5f1fe429f88dd2c9e383a396c3731b891ca629c87048e4b1ef4359921e8e0b515c2238b1e8e0704ac7df47018f6622b237fc7b325651b4e31d948c8d3f182c81a894a8d2b1c6c78d468d8c16480a344c7b311851a160958784829b182ca37414b829a052c92346798a4201c2330c7b10d6a199c8e094568c77519433d46378c12543a311c6670d6a1a320e4c1c9228918767cf85570cb5186627e835707a50e8633e8869074117f629086188b971d0c41e870f0e2a209a2d9c60d0b210fce2c683f28b3b577c32e4573820a0852296c5b902260c02291c3ff0a371d0c3f24515809e16348f5814687430e241ef83a08a23468c95687e68a1f0ae427ec34104f113c62f787cc89df084c40d44e1895e0bb43754427884e1f9a26ac71323090b2e11f88eb10ca1e6433e42a385460b2a25dc449088e356225cc04102c512d63b487de891735fc859873e88cb1a6483b44518c5610a63a687e2884f107420d8ef10fc910462088a3507ba28ca208c3e707c229aa1fcc06317210fde3d98a1487eb3bf42698efa877b12cc809435386a60ef457f43f3809e530422c402f805e00dc01c8eaa87b73ec423743d1802a00940a143cb86824c521e0c0c92a390ef6222927486c704e40998c3686ab013c9884353889249d21a8c4cd03e50d3e07f937486774b543f3433183d60d04204432d8a361312194c2c92b950c9649e87910cf50c8e08c94c486431c54704431f87c61e1a17cc04729d90bce26a8f12833304540cc42eb81f20b5e02380a885a33ec423942cf8d8a111c334936885470a3415142cda88a0a9c36286bb1bc90a9ea2282a71bd90b2e151828b04fe3ada153d44505f1040e08186c52aa50a7e01482df05ca0cfca1642998bae487a14ac4f125e90a3e38c936e85130094009825885071c5416b831884fb14f43ae42738c1a55aa135c71722e109a638c824f2a95099e39987e484cb0d8ca1b42438e320dbc3c0422d8e6e417a10fcb8907510866228941c83eb07d491f899883f719bc23586a483eb08640fd873903ea087c64b422b8e360c6a114d2ff0cc1087e38f878d043e181c3048c6b0a761d7448988b513c231ea10fc74d0e9e1c7c3c683b71332189c1c69335135e26b463d8c5b0bb6100c4aa90d5273e197c6358531088a55d43ae41fb843207ec3de8dbb1b961ef43df8da5071a360c3c685db2a8e370a10cc7bd0d9607d439c8c9a83f71ef43a18c9a83eb25646df41e5804e005c0a041dd83ba04ac0968a5283bb2a640948c1483af2f2c5dd853d1725074e0438525237d010e0218f831eea0bac7be41cf839e3e540b78e76839f05740b28e5a839b07347f581651d4107360ba81611cf50726a7b84911e15071e33686dc837319ccb13419983ba064a0c4ce031c0a52a20bcc079063e0bbc93d41738212467a0b1d2151d3d046e2fc8592822f0d9c21041038d8a1a0207ec3e7035103ce129813f075103c6389871b02d503be07e80a681d707746b289f7022a55ba05ec71b168102ce1d283ab022e011c0dd80a90c1a050a058cc8902d205ec0b94071868a472a037c0fb009202ac8c2929a80db04545a140598bfa4b5a021c04321ae0bcc84b404385ee0bbc847403ba3be07ca005c59f1f990026389883c800f172c2eb8d12800b155c0b891a48003046c0fa800500123d1c02c8f490002040c7a0852b000e11c2002c0091e8e01647a4806f1e6e00040818f410d8e017400586830d463ccc1908289000a217494182650432086c79880430056001e215834e800b01647a4806f1e6e00247a386a31e660a24190800102063d043ad81d2800301647a4806f1e6e14ac01d80091e8e1b1c0008f2f00ba001c06f831d06860cfc1a28f331e6a3ce4144821f00da1a0c132928310ba4a7c002406d80023cbc02c8f49068a3ce419f8f3500de3cdc0048f4706863ccc144803b00da3d043ad886123a6217202cc03b00123d1c02c86830d0e1a147998f3d01623cc482780c900e102c60048f4700b21a1479e86871e661a0c01d80b1019208ac13940b180123d1c01d80590d061a1479e86871e6601c6035905122f901b608181d680b301b47a080091e8e01640f28f3c80db016479e800900d9016601d80091e8e0164065851d1e823e341a7405980123d1c02c829f00b200247a386c7000e))) (q (ReplayFast.packedGroup 6 0x48e2c388df133a158421086590ca2430c3dd91952bae195c97a81f11d3e49c4357805d00c20ae411a80d701a6006c9f6861d0b32164451081270746048caac888f12da28444ad8a0113a21ec418f496d8bce27c22d0c5a11351237e2c388df12d74f247c28da691bf26c42b095d70d5e26742c3853101ae031446f8a1113f215642ea87ad26e207c4a0c48dfabae26c4357899d0a62035c06285590f5a1b5c0f885e10c8a237c49588dd116a4e0c3e28a0913ea1e34a9e4561933a161c2988f3312f23d144d893c91b4e17847c2842112d625b40f885610c8a237445a953d12dd3d16799858712f23d144ce87bb280e46542104f45933a1eec031805d0842465432c93ed0bce2e52510c7130d2b18244ab45879e663d1434a85871442271a795c43f238528869a7860712c23d5c2f3806100ba255c16082b90d5e08d44f845879e6625842c389c692bb018c02f805d281a1d84795901a8b0f179c7a286950c0e2674030805d0032003c4ae82350b0e45d432d81410bd2255c16086af13e32c944da81031742111c4de87131341161e34a895d046a3d144ce806300be0174210864f039210fc2c385b9164a040c4da495d80c2017415c46959e8a3ccc030805d1e9227c451085651eb2257415c93cb01a6031400e800f0036084495d90650d2a115a4aec3b312b93d667ad801d001e3d6422b4f5b933a034c06289a5293d3d6602f805d0c1a073c79a93e294433d2402f805d0bf202c24f8cf491e8a26c402f805d039e14fc29c8a21262627c27a4c9c71e8a3d247abc3b3130d3d264ce80d3018a3d227a8d3e327793d2609e949e9e8f267400c800f1e913d167a3899d0032003c7a28f49a4e2050a7a3cf4700be01742fd80b09e8f018c02e8f4727b607227a3c99d24e23d1c4a693db1e7d3d1e4ce806300be0e9c21087a925a617da7a2c06300ba3d0e9ed8f418bf6072279fc06300ba4f7c7e08fbd08fe396a13ed45f2c8209f2766cecd07513cf609e8f870f524aea79dc13d1f0e1ea42c94f3980c6017c9f54f379fae05aa79ac71712ad3cce1dc89c69e6315843444f2f82860ea2796c47f20d93c3e3db826b13423c3c4ce805d003a003c00d89b508ae096422394c31206195477f4e9f933a018402e83671d3d3cae2488e728da7112433386d29e1f2674062806106ea1b6c1d743d3871e0f4a783c6130fbd3bc609e92ba9dd31c84b044ecd8f52165a6c1c13d1b053ade3e8893c9d531adc504422b814a08aa74fc24d0571269609e8bd7257526764d2899d076e271a4d2c7c923463a7c36d86d913723aa404585ef135211844d24ea981ae034c062855927c64f124d2c9b500c6017c02e801d001e11644d284491df205948084ea18bde230274fd3e513393a064da937d137939ee00c800f160e050a733c2851d5138ae02f805d1c173f8c7388e0582c23a5a701c71912ad3806390875c85270a4c7634dff8cce1ac433d4dfd809e58326f6c7b125e537a61ff95bb1a192c963df89a8911b1f746e146bd911a1af43648de6911b2c8c35a8b24910b22347908885228d379602880928d531e9c3d486a92c924be26e5c2a92901370e383870d067e481a6dec33d118536ee35782430d9d36961f88426911b4ffc4468f0e9b1b02ec83887e69b07183c2cc46eb8e421bac3ae4d6d819602aa6b5d12b224e1ba486d4d6582a24de23bdc9ad0b7105de0bb87e50ef21dec3f1840725b5122e2458d7f0fc935760f787e29aab3e9c18a4d399bd237ac3608df29643020ca4346d181fe108217dc85705f51b3e36786c528861b445904d3181220002507cdbb2836363223ec47d141d34568cd91930841326e89d914908f245420d0c1a11eb10cae814832b200514962928bf880ff1ec43d98d9a80fb01f403c807f1ef132262b18d1491af3ff480586e9200d12ce3d288d6877b12cc1de8f5109ae4082286c5090a1a141c8a14c6ba93a037451a4c1d8cc6078c32d4c178fce197433c865a982b111cb264c1386ae0ae20e5ce671d02072c73246758e2a19d416a8708980319342a9440d849a0eaa0d0c40f07e210340d08fa4879f0214a31407b80f6497a0c8c1e7079e06425fdcd55089235aa5e5c77702124ca42908004972732942308c8a85df422c7b882ef21251bae26886ea87a70ffc1e94b91a9663ebcae54b8fa27e4394374913496870174020939696830fbc5b04b1fa1ee3e241779114953f07ac0ef841d1a6129ae3f28ef10fcd295661c81bc94a71eac1d3811900e928d60848558942b106c86a842093c71ea42b3856911fa3e1a4f0c44d12024d824efc7a70d4d13fe27f8f9709f113862b1818309c1276635a866728ad1e762e485630c2e1e724e0c1f90bb220ba4ddc7d10fa62f9a4d7c5610f0926b621588a108e1260629e876292eb1b5c40e49738e8620f24a0c1e12165190e3d786428eb71b143ad493f8022482a49dc53f1ad924d631387e725be24ce0f0833a921f465c5fc85b892131fcc9a64907848e093c01548f78aca400246cca55025604a460b48d7824a30da0d1cf5b11ba1ecc22285390baa0fdc32281a326cd23562a5878091a30ab47d38312919b455c2cb48c58f0e34e40fb8aa891871e8c3d481da914318bc85f489d823a0dea449c7a70f52498c7d3923b0d4d1cde3a190c8824304840cb45cb8cda172a33cc1070cf11cae26a87368a27) (q (ReplayFast.packedGroup 6 0x5de00781768967003c2594db1801e37a260bc00f182d1fbe00787ee93c7003c4f14a6b801e29aa529c00f14a5241e0078906942b003c50a413b801e04ea33cc00f0cf11a7e007869e884f003c2134d0d801e343210fc00f043d074e00781d28647003c1914da7801e4e4a61bc00f186d30ee0078c3a86c7003c1b1422d801e08b2245c00f09153696007925480eb003c03a4c33801e30ca05fc00f017d01c600780709aff003ca7e4c29801e3e02440c00f110130960078c2497f3003c9514b8d801e48e2047c00f011d2e260078d7e964b003c86a464b801e192a50bc00f20cd1cfe007873e9423003c6144985801e261226ec00f09b928360078b888f37003c3cd443b801e10ea4e5c00f13952826007950c91fb003c47e4a05801e50e2500c00f26e927e600791c693eb003c8fa482b801e20aa4f8c00f1bf5082600782089097003c4254801801e20024e8c00f2221271e00791fc81bf003c06f402b801e00aa4e1c00f22c926f6007916a93731c6440e49b585661df24d8c60b28563f5c0444657a6fa4d2421f82350cad26a61c784071ac21f9a4b0c5d912c126860518318888311043c2499da34a135411949878fe21ab2426c00f070e3694426497d8f763f5a4bcc00f01b647749c9495b8d7e11344ad894e92df003c2288f8092db0a7475f496b8e3638224b0c44d140a09f646e891304f92576226876912b71e2c3c692d10cf5254600782eb22ea252c2a28d7e929f54dca3e485f8f4e0e4413390c710bd2536173923b067a1f924a4c7bb04d523ce3368dd091bf177c34448db8c223eda17dc2fb2691230617a935b1099223e38d80a50631207e3fd93fb0ebd195e28184ab04560424a6c42fb85f623ca26dc33d137e136c8f64147a662051c42f4651801e1c44399877901ae40bc3f1911104cd1876007842708063dac0478dc48bc3189c2b045a1849a0d9c1d582c324ba10822b0c00f0fc611443f3871f068a52e49c94541804a236a292d37b10ca465c2e544db97f214947da445b801e3dac1b98a1488970f746f6412f825e1e12220c12713ed0fd6a328574878f003c70842378e86136a0b6c00f08b5051e339901e81af1c444a840d58c8a58448b140c59b620712031c7d12301018622785b280a7088c93b401d801e04e45c6401b9d2e05b40b08e55263639c200cc3f51c79003e007806100c6267402987b7003608dc00c83ab23460e942f787a721fe3d1c3e4860b0416252c00e945b0d5a1f845e5865e803b08dc029801b133a00648d185ef07564f6c00790ff04161104029801900360eac11b91a30bde3d1c3e48e7b0ee6035c062864d01aa155a00cc23700a6006400791a30bde051c9e5800f046e014c00c85ef028e267400e820b0cb2253422c8f3e8037014c00d8237011626a206ac0d50fc508de1e3805281a714fc0e7401b80a6468c11b801b00a6034c06285ef12d615044fb813d0895150600d80530bde08dc4b580d3018a150409e860f134a0e9c4ab92692112070a2a0c0d3018a112e108844a846f006c0298ea12345006e00d859b0fda014a00dc053046e4f6c2a0801b12c201a4787401b80a64f6c2a087b701ae0314007801b04b20014220895d133a0064007820b0286057479f454180a626743e491a3056610847a386591e7e05744ae453788fe42ea26cc66b09b108dea518052824739f40ba8fec80bb39ac0b08e9480a7048c4ce805300ba082c22582368247014c02e899d046e1ee430787df0416271c091861d06ce0dd406b80d3018a00640078557257e479c38981c1134a48bc11982fc80bf40f40e2405d8246035c4ce861d06ea28d411b89c700a6017c02e83b3130e4f8c09e81ce8897017c02e81632796163422042378246267430e837501ae018c02e823700a6267410593db278638aa220ce2b00c601749de895d08f21244a644237946a3d0a0a0c5e12091014e30e899d0282014c091837501ae017c02e8019001e08dc0a1844102c617a451a8f508883014c00c800f028208dc0a1856501a60314031805f25a6084211bc0c500be01741d380b127964c1479c41419eae271a029c99d0246003c00c805302824f2c20b805f00ba02c406293050fcd05f61d98bde80a7271c091861d133a014c1d582b300c2018c1d39451046a0dd42b089c3136a26e48bb85a0829705940b08ea280a7271c5928019001e050c30e899d02460d9c1ba834700be01744a7897d1352270c2e9814b02c6162c02983ef00be01740be81751bea57aa029c61d133a01744d485d302460d9c4be83ef0f5e018c0b281611d3237dc2cf921b1362014c4ab414b938e26a42e98123133a18741ba89c3164a00640078143018a0d1c06981f10422181c4ab817d00a726a42e98123133a18741ba89c306ce25f44a48b25068e014c36594b1125224bc47587fb0ec61d7c29d85410a6e268451089bd1d0226d44f887230882112c11b814a82fb049ca5886511262207c0be465180c6017c36594b1125e1fec3b18531090a25742c6901c8c3b3ccc4b045878f121e4c3c24561933a0dd42c385611d52161e35986bf142d15864ce83751419048e2c3899d02461584938896b0bf515862c381230ac2034c062865904211586210899c82471584091899d24e223022b0c12300be017400c800f028202c2091c587133a017c02e88df084219640918f470161) (ReplayFast.packedGroup 6 0x34346314c9d993a2cb28c0c6bf05f919160fc8644a2ef147c87349fda66a27f491f482b871e20aa8b7c7a9274a277a0f6c7a50f4e04940f681eb0fcd3fa631887e29bab1ef4656409f813e09a26aacd55057920ae415830314551aa63d186a89b733fa41604bb581be4cdc31885b690eb2a945da8dd71b7221d46ea50dba8b2436a8b6d2c71a391cfe859873f0fc9436e24580c7040e28225aed0db16b945963c687bd2bc64594638516b884e421c2018b2514114596a9f8cac8e771ef439d506d8fc21dfa4bed06d12fa2a1a8afc3b718c12a2680889f694832df452083e715112df61f483ef16f937a6405838f1bd145761ba82c30582509c1a0841aa2b707bc20e4f2f8052009c00b82591e5d45160c881e7029305241d3514387c233228a0d14107c20f7c5965141968a0fac5e6513fa22609441249110a26b09b49da512b953e10740f785bca24f1ea41c98300a2270e941d5813914194446506801d074d443e88783e707ba2d12887cc3f07c22d1a886c3b714b1441e1d283a722030a24a7a4ded872237b2879d60713792cbe1f783e3165d32761f583ef14912da6a79824d06d6327239dc7bf191d1aee35d86c50e7632b2528cb6914a1435e0cc91e8a1731c6c7c2439787fe565cac587e503d20e5a857c3b317c11cee39d90d6a15718a42ce4f658f723d927b1cf6327e23be42478f08959f0edc5674b81941a2dee80883a693730ecc565473b8e761b1485c497d87de2dea39dc73b12fa3044855497d8e7626e485787c312f91cee36386af170242ac1ba87ad040a083486180df0e7615243bf4b818d5e42ac3d691d50e7227ba5b6cb8107ba0f9c5b64b8197020f846674cff8fa61f3c67f50ed828a000286fd3350c4e0bac5c448ed8ef250d435543fd81b20ff4476464987c20b2495887970c9126e64dc90d78d961b1465849b9a1ae1b1436386af103a1ce4915938513721c5c81a83412156437c3cc84dd02d631fc3628b53195e317c6378ca314c61f3c1f381a2a1bf1b1c35783750efe212c3d650db87ba0f9c5b349b98d8e1abc4dc50d78d961b1465886c50d8e1abc40e818d0e2e31fc6578ca318de57e464c50d5a46e0b0a861c0c904de0eba85cc3b718bd42be36282fca1570ee43628adaa1331f4c3e78b6a943328649a150978e921312849caf30285423e024804d03893496215957c999b1f4c3e78ccc97d7189c32f4b3d86ce49c2528cb3d07c20fbc5f5816b14a12da61f583df07da2da40b58a408bb7176c2f28d9093a3107432e89d10cc517167a3865e800f001c69285c51a2d2a9e0fb8aa6a11716243ef42438c02090c33c9476a103153c2a380dea0f747e4579506d87ce0fa451f504d889a0fda5aecb7b07c2332a208c411209a0f8c1f78b5ca0cf00a482fc01704b1417600980aaa00f1f4c80350598aca16f24dfc9bf0e1541464e187aa95df13ec3988aef0c02209a827d04f0efd2d961f38b64a09f02dc3ec8780a02304fc808504d87d21042825c137186d23de42188f6a08f4b3c2c948f788ae23da81fc4630f5940d635386ab0cde4c3a814c1ef01bd407e3e9866925c906a63e981a89b5b17942e98dac982f189c60b5011826e00aa805c5f70d3d14ae2958070a00f1f3c67a4ffd93ee0e3c1d2824904a241cc3dd83231ffa30ec1b1866d026e3eba7fec3230f553fb647e8feb8ad630ea7e6c20d1f6b0dcc2104faf871e0e9412891e913ee3e9608a81429f3f270c03046858bbe1a127cbc9e30b2527be1ba89ef0efe1c5c8f74f8d8e6227ba46ac71711a916762b286070b393e262f488f68b3b4d3c2f4859c83530f840d44f83827a37eca234f438e2e40ca6fecdfd014a3d0a34fc20b268e1a7c0a64f818c124e8a3a3c7450e8e037a0c4c09103113dfe7d88a449efb162c40d44db8e661c4426d82669ef34e147ac922a9eef18cc19d4f7586f248320a3c7330f72159413387e323da051a176c1830ac60bb2750c7551d413cde02889c29d431ee43078f369bd337a48f442ed85da4cb24bec7b90c1e04f44be8e030fbe05ac38b8dfd0bf215942cb91571d41136e26d81469ee70dcc1b080de9ee327c41894f6b985e1f927b2c5651875305e60b87e29d1b0b247464f5b824a08640154f5983de563c2044f578b2e3b342b4856704a6092c0154f5186b60da406f4f498cbe477419d4e6182ca057473041df83be055a7a3c0cb01b6083a007c00f0fc93d1631780de9e87183c2c9856901893cfe20b8a6a9e730f1c3874e41877a059400cc01909a34fd426884d71c81308e1ef8c229e6707a49174f0f9d762e22754c7510fd13a8e61c922f0c5a1f9a214c62f0851031606281c29d433a64b074dfd8c1e164c2cc85690ace115c6fe804b01893a7e792816520553a6661c90b3245d3a5e228845a9d2b0e0c1894e81897a28d26fac7e31f1637d419d4dfd9bfa115a73dc1eb0b7939c615f90af057538ae15f94cf0575384670885bd0bf1384661e910e9bf704f45eb44f3819a036406d81e703c225e46d384f3268537de1a28979067537d606d87509bdb0f441d44de983263fe414489fe9ba30ffcadd95831ba2122ea2c848a9ba30ffc20f820107fe5644ac543d387da1a221cbd46903260e5cac640eb87fe513c1e9838f271e56a4884836101d513769c2862d09b90f3e07d80ac801f003c1e74b21801e2c826e2c00f1ed5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44fc09c821d0dae234434d82af087a139c0e4483580c644241c983910f4e1ea4206803d049a3ecc09f8b4d106a08741b4835b05ae230c18c87dd134235546a986970b1a362450382f49aab0e4c3d48591224e24fc4624b4d80c6103409f824d1f6600f436b8835043a0d1c1ad89a10e3e179c35d91d7274243bc3e249a18fca25e66ae8408906b0934468826f0d32090616b80c708121f9210ed109049a0ae491b91a91c260324461403d80c609343dd803d081a0e941b38a4b1126384c0d5c1ad084103ce10481be807b03cc031824d0f7600f438d86cd081a442444981ab111e005c87f41ab8e361eec44989a1141900f6031824d103a03cc17487bb073609ec34186bb08a644246748893169a0aac89394e50bce44ec85490f9229e00f410e8241106a4a1c92681ab24de455413190ce85571f0c35d85bf0bf64cd491f8627248a1d3c066897919d222b2079c0630b42018c126881d0f861eec35d80f30e361b342069109027e1ea44498a0d1ce24c2422782ab0b6635542fc846b03f617f44424d558c1a17a4a0b84f90fe2221240ec71906d6355491b831a81e7018c3e1824d0f761aec40e80f31e7a1034884813f0f52224c7388dad06d20aac05483190fba164470d85530bf2221413185ab0fc5386e1c684510aae2214237826300461f8c31692c281e7018c3dd80f3112603cc8ed893f103a09349b2840d1c560bd42c6842b25f21d346d683690556155c4854dad849a435470940f38f7603ccb354cff8586224c40a8e12903b1c644af881c99a71d346e24ccd8f5215a42b388fd075105de4f1887d227d018e03186d702ee504c1ba8c978f5a212ca9040ff8dae084407f8107209e0b02425c739270a1004425877e99071eb436b8739071a51644f74b7b889231a25a6d1fd15d31f0c40846858892111c669417780c605dc3428a0b09b921361db8c5490871eec2b2934f108604dc61d468582ee018c0c687988bb71eec1aa8ae9262105de03181770bb6282c3e186d70bb62cfc0b586bb1c3e207438b88ac8bb71b5c39c93850bb61a12338c67116f505de0bb80630dae1aec2f3879902d6387c8fe4799a70a1ce436b86858f3240d20bbc0630aca1b5c3dd87391fd2176c505838f02d624e40bb93131ff2064c3ee88cc8bb71ce47f4922b0dae1e6475d84090d56207406484ad0e2e4bea031c0631906504c6d88e970d0a176c67f86bb0f5e2d340938cbb16b2314442683a68d0b320ca098db100c633fc74b86bb0d0a4e546d6921e8d0b1a146414c91986e4142641c06327412d363d7893d243e22dc3c685751909297e23586ac918b1eec1fc8c3a9183282c7fe4063918a504c686840b00c6179c8c286bb0f5e487c3c787bf188a2d3464688c1192123160318a5f118a1aec2f391bf23f923162f3816b0d761f0c2fc91fd04261f3c4628e1a95131ea443e821894cb273c89f844f1349297e03185e70d7633a48fe4997939e04f47cb47878d761f4c3c487cf200e1f14a4b8ce080c7018ca098d0d1d2e109c2f384291e1e0dcc21082071906018c342d413084e100c2148d0d1e1e0dcc21081f11d2e179c8258391072633a40a882f508d6416430a87af132e31245a8884d194d0bd680888fd0755018e03182f5071e1a142f3878691bf0e3c3dd931106aa09444ff47878d7646fc8fa4685871e1f0c59f85fb02d6084c35d91f50f121e4c3e78e1b0f0e2aa43428d8e85eb018c3dd82f50c4e4cd4922894119d2237c30584f30fbd237e35d85e7247e1c7c3d78e0f115a14c43f5c60917d50bd635d87c3167e17ec17a8ce90c87281c90f878d23ca44fc198c46b224d0bd635d87af199a24f490f88e511be180ca828a6480c71eec2b2806314160e3ca3895630cde2a22031c0630aca04f430789cf227e009c00b887d1d3257ca031c38d0bce1aec3d78ccd14ca281c1c685e70d7633341c685e70aca1ebc3fc921f12261e348f386430eb6596c17a843f046a1c7c8f887a70726426410c846b1b121ab4254833120b218540318a5f192e24ec62d433186621faa84cca5b18aa24ec6364ccd8fa61f3c84c8ccd14ee33c40fb853f01a908661c8901104322832532cca714ca24ec63142f58eba0bd429f8b50a3e315943dd94712ac60ea43379010a3cf328c531893b18bd3a6e2988e9a99071aec3d791f10ff224a48f3921f20921e3411a91e50756049c3808c831696213462151fda3ae487a8fad21f0f1a4792644cc891a2524ce49987e6a3e31aec3e987890f261f3c53b868519c1479ea1e88df0f8922b63d7893d11ca1fe449487c50f161e3446f860326c222b40958a5a91bf1e3463f88df14c547961d283a7046a049c824870118fd412e8ef87bb074a0e9c3d582512095477e3d485690ace05b270fc2130f9e231470f51d7876e56b28e9c367058547363f291cb8c5e2e224f3c20b0c16279c412497b8f8625ec1f382fe99f733ec3598cf696cf1aa41d34a3f947e29d41f78b66947f0f841f18a3ea38f471c53a83e9199525de69389771a31292e38d8a4aa38f0f741f18a86a37f1f3c00651af8fc6109c210874d06e63c3a8d0c3b317b12c861c08db88387070c9d48b20a333182c938836723271c744ab518da11e0e161858384a3170ee45704b2f82aa41e42b4944694971eec126836720e644244498314945f2cbc51783e1149546163e987cf189e) (q (ReplayFast.packedGroup 6 0x257c3dd94b7013e18e404c81bb043e17ec2aa873f0ad61df41a28bb485f309344ff86bb125223ac9be843f09ce24bc1b587190e7a0c6c989871f05f21df226cc53f1acd046e3188f448113423448f86bb110e022439d87c5125e23d449488eb1256046c3e787af09b2275c30195052bda2d4a26cc73b09b252ec30149d7849a26b638c836b1331267e38c8c7f11521cf4634871f052a1df24ceccb116a63ba46564983866a09e24a7c3e907ce28e248fd5ad02361aec3e2892911d656b43e786bb0f5e221c0448c5718b231842af866b123e0e1c1d282352046317a273c94f1de1046e44389830c1e139c39d86bb0f8a24bc47a892911d61f0c3d7894f027a4aec2c9843f0bf246fc006937d18be136408d8b5307ce1fe24ccc31506360d5c862411b8c1e253c09e87870235062e0aa8157023a062a4c1c4e70e761aec3e289290f5e260c1db8c630e9e538a4c1c8870f5e44241c783b718c61ff4a7147878e32484226cccb1195a32bc26c8c8c87fb0ff40fb94d11a6d00de01b87868d3b228434e42198f5208624bbc7171ee91fd63da87f492bb0ffc78745d78bae2572407c61113391af640786bc912726b426f47a38f46224a165c3eb05951d66362875892b3183c79d494f939e278a43fc10710fd01fe3d7807e879b0f346de487d8ace21f2192c7b106490c7e3e9831e82f3039c0bc48079416285a3c3c291100d178613f8fac89b31f0426c44e7807a221a1feca8703fe2a9201ec5e707fa139c3c3803d0d76253c4ac85e116a60f84625495996960f84621494f96ae0f8462747878f0e139c0c787c3027a273c307817723be164c4a785f919061c7478d494f827a273c0bb8c112331249e02790fe9087210c1f18b40908729bc1f08a38903b41e476981548f0f00f427383fd0f0d195e32b83ef07c229da3c3c78707de0f8452b4787968a0f8c518465796d60f8c52143fd89ce063c3e18a0b13ee3ff41fe816b027a402a1fec18f09ce27dc1c7880b23d20ff47fc44e7831e0d9c1268643045641cc3e184e70b41190e8398367081a09343218a07043a43fa321d07306ce442412687bb149633fa10ec40d027e41cc1b38787043a190c7d38dac8bc34c2c3c69546859f04f44c1418f807a0b3c0c785e102d6443a2f0c2cf124d063e2f3803d059e063c887444188822dcc1f08cc288830f9c1ee8b60831f0b3c04487bb14160e3c220880b04a247a40c78fec8ac32e6c1f38d18888300f416785610112282c1c788430d76202c11a897d17421e34aa38602859f1f0c220894f167e0edc62f83b7129e17842209073049a00f435d881d059e24a43e2878d2742180c90e8c62859f1aec4759371059e22a432b8d04929f29b42f0d07301e600f2220c5e708820224839838d049a20741db8c5f0d7617849b8894e8bc3244c49487c512b2267c2f0494f8c16275c99a923f0c4e4e8c6fb4441807a0224839838d049a207453c90250bbe41cc01e9025238e256c41a8a5e811300f42208089221d1bb609e8dfb0dd90226044844102d6249e01e88c993321d3e52c83ef168d11062f383b718be0edc044803d20e6232435d874f0f8a24a449387d50f5e253c631844118ad253e35d803d0e9e1f1449493711a251106334844091931f0c079813d0bf237f2079c0f30ffb30fc1f18a5881e70fa41ee8a56811300f40798089221d11062af87fd1aad02262f3803d01e61aec044894f119208cc4bb95ad1a32349c2af844092ef0f9c5a9494f81120e3c50580f3119237ec7c3813d10fa47a40c788fc919303cc01e86bb0ac225f44cc95ad17ed022601e80f30d7628dc4a7808914762a04ad687c5125222d4464838f1a1634644bb812713fe47a40bf95f118112a06079803d146e253c1f3808916a528ee6a0803d07ce2d5a4a7c03d0d7615844be87bf147656b44a78a7196e60fbc53f4a3b87ce0fa451d943f2c5628e251bd5c501e600f43df897d007a03cc2b086bb146e56b422394bc946f00f4079899987ce0fa451847bf8f7e29f41f78b708f7f0f9c1f48a368ac315845bf83ef151515861f383e9148503ce01e87bb20e615848b980f28ac31f0c2df85611f060bfc1ee85df0ba6335a2b0c5610f7e174c54047bf8ba633122b0c3e907ba174c53840f3807a41cc126881d01e6158462583dd18bd15862b0874f8f7e56b41ee8c448ac31aec3e28929125e23243fd874f0ac2253c62083dd18a915865a68c4307ba275c8b686150ac11d3e52f894f20490b3e67083dd1a3903ce01e824d20e6207435d93651d46003407982cf238d03ce3038451049a04f4ae189cf1e7a03cc3d3844304de1d3c35642cf94f2297c29d8447059e52f4257899894bf297c66083e314f92d3667183dd1a3d29b61268fb2903b1b5c40e4a5f87d20f74536406384de0d6c15c403d80c60934405803c85571c6c04e9428807b018c12687c3007a0aac2068367140e1e1c273c24d081a0d9c5038f4b0c86114c87f92710bf6139a503c0470082234415c464386ce10341268fb3027e0874468924b01510aae03182ab0c8620d2456c7a714be283241ac71b049a10348848391115a43fc051831b106a0c62456c88f045620d61ad82e68f0f09349848fa70439190e03190b9055700f436b86bb106a1e1c15585e719d24e8432188ac8f0f20d43e186bb10221e1c8fe44e7a2121e9c3d4840d049a) (ReplayFast.packedGroup 6 0x2c5614585378a6e124424290b68a6f14dc8604a079c7a390c23c8e3e923b3b5c79386e91e29234e5a788af88ea072244dcedd08f23b7a422c8451d85187e7628e8f0c3e3b52442ce351c7638bc9818e3690db0b0427e841a909f0ad4406c3ab008243fa016c02d0f9120167b18884805b468c3f6945b005a196432684210a6b14d43f146219da23c143748efa805b1fb47e68b15128a102c13d839b005a21b41dd432b82ca158c3b042c79c0a1d8204bcf091e263a3c02c8e7680cf18240f991bd0cbd00b6205945b0fda2c541e88fcd19ea013428782ad06c2207400b847326ba0044023802d140e3ebc172889b0c6a09ec1cd82c7083a30bc10286550c9e038c06f8957109e211c282871d099e025c0b280670ec22034248832a812f211c45788050c42025c391ce331c6a178471d4621a1c23a3c762861fa6063bca163d45b0fda2c541e88fcd19ea013428780130022005c0b68387103a11cc0238a071f5e226c3579145082e0b1c7f181650ac7124423f901a858f234c23981cb0ac5025e0748097101a150c16387231db5158e31a87cf1b8a100c282862b2ba6006c3f181cd03e639045fd871f0c3e18849c487c10ac611846fc891c8a1f143c20d4cf58f76050c1c98119123d2c5644d87ed0816281c7d78fcd04f61eec1d383ab07262074a0982b304a20ad469188fd0842029c10286550c9e2ddc3ef88470e3a133c0f987f1097a2c5418e8cff039e338444180e910b61fcc2848803006a395a44dc7ed1a261164013814307560acc21086590fda102c6898459004e050c1d582b30842193c40e8453140e3ebc2168197053e108c7e680a7099e5014a2d84df04f60252441c88319c1025667f8ce1039e03a4441885b1136200c01a8e590a0e33d201ac15d006a02547324cf59cb2397c85a8e48910733d40ae8e6d110639ba68ec16f02ca3e42689c04f00a20eaa67fc16f02ca3e440e74cf59ca2220c7294ce19c5a0574000450988f214243b0934d1e01335e8708b971106390a662cf231e261ba476a4cc39e323b643748f288cb7174458844438cb6242c294844299831e9487940e582120392657c71d2abe07ca644d1d9235204fc1d54c4f989e196421082b326ca0e943d487a70722504c17a843d09ca5892631c8711f6a029a627c58d13ee1c7403b8c458b1a1ff622787fc9837178c2e88dae96ff1f8c3f2840316fd2fde2a992b917e718348ef85b30b26113c09b8bb5843205b25c8d28b251e0eaa5bfc5290c65023606e80cb23aa0232429d233224a0e9442983aa94bf1eec505838f13ee19c452f4b79883a1f9c20d810526092dce29f87b118612dc63d3843c8ce31e9c337867096d741048dd87e296d341c48bf87e6919711144654b658a761c125b0c12b16bf1124480937e95372a6c6c98ce503f20f8c70c94a4953b36bc0fc8a9c96af0b245d14b53a2ee2d3e51a94af08411d8eb1c8762969b1f849ee4b41874a0e9c02691a6954b27dc405838f1ff22a946f44aad86721d422eacaad0baa170c6d54aada8f2363a08fd19f023e1f8a554c4492cae5232552c30907b12a5e02780c11517009c0a14a81843a1b9253cd1d5295d29de821843c94bf16043d54927924e0eaa3cbc7b3124223bc224867b0f2e4ac232bc7c928b6281c7d7865714be338454b8d8f1b2e1f4c0fc853f0f62486252fcfaf0f66297c6eb8aad19ea29be29f8c3094bf112452f8a6d9c4e59046034a5f9552377409589011bfd281e1b3840d20e6093450390fe949714fca6949e18c1217bc04587bb234a1144440910700ee1ea43d38427142a37142a680fb05d61f849ee87f1088607ca1afc12b042f1ac433389e082ef152c10b9508815305dc054835e9487306c62b4a3d90e2029c2a6866294770d0c3f24a39a2ca487a51bcc431892312c2eb8c40942f2f4c5ec85d717a10c96494892b11d60c920a4c0850102030c0678383062d043e087814893c72fcc2dd481f903e0f745b2499fa4760f343f24203840632224cec7cf2921257e1ec8a2b1ff1207e8a18b788ffb08641d347bda37a07ca044c5e701111da61f483e714791d3e1fc91268e4b2a241d34089876e02246be46eb88d6140e2fd830086e317ec89342f9a46a44647f242cf8a06284405e42999f6604f46f289a482ef1c64064837111860c52044d08d02ee02243e78887031e0a620bbc177110e063c35d83b718be318463286690f7a52cc39094bd125224bc40f88fb0ff61c6c3758c5485330edc62f874f0e4a31820bbc089110e0edc38c824d06d60c6c0c787bb0f9e1aec6308c5f0f7a4e0c494892f243e23ac3fe8b6905f24dfc4cf409996964ccc5a740898112221c04c83b71c46315c0c78c610f7a52ec62f4099910e063c3e786bb02ee02640b5910f076e317462b8c610f7a0a6204cc09902ee221c0c786bb049a0edc6328c610f7a2e4416782c5111d026604c816b221e221c0c787cf076e31843928c5e813305dc44380890f860262167cc5d18ae317c3b48c5482ef221c0c786bb09ce10fc0bb8a6d059e488c8af42cf925224bc47587fb26fa267462f4177910e1d540b58089059e273c09e860f0aca1f0c7d9913f02ee094401384352be63ccc708491fa3f21eaa39fd07b02851cf691f89fd0a423d1c5f546038a7e380210fc3dd07ce2d7a04fcb7107c2330204cce0328b2093438c836b0636))) (q (ReplayFast.packedGroup 6 0x2c5c51687bb103a106c0f08ab50aaa1b5c1288d150e2e02c42298143004e11cc0e44d15805a2074a8891bb0162050c0138cf588b207222aacb250aaa207488383a301612ad63b88b288aab2c9458b8a2d005a1eec126824b04a61c6467a86e112ae15547ef86912126106c4fb8ab48aab465408391d5124a155267acb2523452ca68ca9284964b28b4591c02d0be6193c3ff8b04962f28b4016837506de1dcc40e8b05220202c2588d1d506a2184a582c5f70be619547044ae7a0622e5255ac7190f762ff46b38317156a072434b8fde956b0a54a764a2d945a207440d4a2d805a1eb41d18903220d13864ef871f0d762c8c5888a2d16522b9c5828b170cd21382121d3550485287e3ba9416942b3ec4abd485b874a213e1c8850e8d171a2c763480d89d6114a02cc4d300b1200e02691ce8d1742f424890ca864f0c9c1978eda8b8310046bf40979dba3b8c76f8eeb1c72135c3458bfa80d701ac142828b1dc901ae763829d216100b601680970b82200c035881d0f9217dc69c8e1b1019200e04b884f00d7025c0358d15012d1d366d084451aed025e01680970b821d342fb8b248e9b025c3e4414b8cb22012091c14b024514dea0984cf9d2e1b7204bc097005a00320e5c5370395025e04b802d101617cc26745d58e76487a267d1a30baa27b46f58ab51b6e368468084490abe1f4c1f192b0812f025c016824d13da3ebc3a684cf23461b7450f8e96899f025c159824d13da3ebc3a6841b04a23f34053914508420924172881d081609ec3dd85f70c9e19646a0945b0e3a33d4a0984cf074e28342118b6b142a574c04a4035908e33fc670888301d2216c3f98095100630cc01a85091cad1d3601685c10be6468c03f8df3156a37845378d00812f00b42e080970e9a1f34592cd391bed1d3637291a3012f17dc3e486df1c261d342fb83ab21fe005c1d287c90f4e17cc04b841d083608344298b249c2717dc3a683ab21fe011c00b87c9124e207401685f31f021b7c04b841d0cb2132c63940978e9a17dc1d590ff002e0e943e487a70f5217cc3dd809711391d362fb87c91c2636b42f991070dbe1e9c1c78391074601dc12c80170e9a107420d820d164b0dfc99480dd29151d363d387a9103a17cc3dd889d0e9a2c9440d4e138bee1f242f987bb1c5e384c8b984529c5f17cc3dd841d083619549904e13805a1b7c40e85f30f76384c32a820d0cb238bc1d387a90f4e3e046ab9265099231ca717c5f31c26083432786df04a6050c00f896e9c271b7c129881d0842206c1b685f30286007c2288dc4960339045804c739c8231ca5dccbb908b136b69199235083500b63dd802d0f861aec2fb88111b5a384c40e8e1b1c3f0e941d587a70082424a70dc2b508c6386683e81612055384e5c88dac9c2344ec7928b95092240c48a84e058856242a6fec027002e050a6fdd0ff07552e7e792913b0922454441c8a7902ae2e7c83e4df9892221448a84dad9b5a00b43e188110bee1aec6fbc81d1d3d37a676b8ec71cf241ac77a4ddd819203641084dad93da00b26cbcff31fde1ba47f845358c9a14d24f6c7c30dba00f4372402d805a27b46d683ab21fe17dc408881d0022005c027804102c63a7c6cb86cf1d2e0b326deccd313bd36b66d68daf88c64b8a6d6c02d103a20442fb89ed02c602c40268143003e009c22c8e9f0d9e0b3474b85f71b2d357628e8a3493db27b41d590ff0082013c00b881d005a17dc6ae94130dba058c74b8d969b5702fc42886ac9b2f475453c8d9693db35740168251056a1b746c994131d2e20742fb89ed23aa02c40a1802708b2365e23781c89b2717dc40e816293db20e40ab89ec97472e8c5af8bc280d70eac020925d229601aa6aec02d0dc93556082821101b20dfa4f6ca7902c500e67d891c507b500b60168b9100721f224f4c459100900e601680390dbd278614e8297051641fa4a9c0e50cb21082266ceaf1d721ba4753437b9d5a3ac423c8eaa807300e48d1802d12a6025c5bc41cb83963b12174cb1506a60ba204bc3a50d2e1a641d590ff008e013c00b8011103a468c2f986830f7606443f08451164a278426684211796188400c837b039a0b1c04b835304fe072a4a9c3ab21fe005c8d185f3074a1e9c3d4802d0f762de444ed39b08a2522a1bdce691d063ab475781111d6900e6357802d0f7635548d185bf0be600e4210841b041a196432a8b410496094c1bd8691212627dc1d3923b113a3e049328d6719a6575472089e913da2d844a94b418f76441c3d487a7071e0e8c6ae437b8072468c2f984210c9e1f8a174c1650ec100e68d18b79005a355401c841705d20a24883837b130f0e8c40d42e9882e1a44129898707460ba24c3c7bb21260e9a01cd29b234617cc01c841d020a196432a8957061a0dfc883871d066a1e9c1d18de5130e07ca01cc337246a00e434ac37f220e032c3d3839120be522a01cc41700720e9c174c89d103500e61818253061a0ba491a841725361eec1d181431682009c08a845900721a4c5794039a34617cc3dd94170d2a132c01c8621962a0d4c7f141cb9d7e11e47604039a6ba281c0e58621108a331400c8479007243ac8b38f109b1f3bac3748ece9acf114c9d184f589ea03da6abc0d11aad357691a809300ee005c6ab80712915355e66987e30a524f726aac02d0dbd35062f986550fbd) (q (ReplayFast.packedGroup 6 0x1ec02940978aa63f342ab407b88a611642168713285a009c339870d067e2bba029c02d003e1d1c1968251049a014c442807b0391014e3f8847323760b44013870f0286014c20d407b96d61eec3a38421003e0934128841b1a8200b42f98a21015e092432781e109fa504c7e6881d04f61b9c205935d039628b418e833d068a0fec087832b108e281c430809701ce074437c90931106073c42c87f30a1601ec9a685091fb5074619581cb1c8200c43ba87611df23a2c7828ed103a20d22516ca2d0dea1f8a516c0df0e9214ba442c32d0e8e40c444284210cb228b440886dd172928b64428747084219648d1432d8e8e007c016866d28b617dc516892710160eac16182b921fe1a6c34c8017008e0724582882711e61c3c389832c960b1c54a634aef85be050c4fb4a2d803e0944a2d85f7005a19b440e87bb212602c2442c74714f210823a3c01f103a09ec016840b07360dd41b9836706c21d1c6f68927074a202c1d587a70726353c87f8017008e23b45168279057e1b743e191a30be628845778b05083a2ddc0e5832b06f622142f087751dd92c164ae87490c561f8a577cc0121ce155a516d41306c20dcc1ba945b0bee20445ca81c9055a26446d58a2123b923b63f8957b0e1d1d1e00f8375056623b42fb88110e8e0b346fb474791da007ca0982b3054a09441b0837306ea2074016866d145a2bbc10287470d4d2bbe2fb899123aa242c237802715cf050c0584a2d91da364a4c8c553107217f46d28008910b187c44284d71d163b4475f93031dd923b600f889d85661f2243dc26f01be130c2e5476fa8b6143a355c7f10d2e1c3a34ac5570a4236940688f388a93155c8ee89190a421aaa1ecd1bb0e1d0b762a985fd2859007e5c8801e850345646bc8da31322378a00fc281003e0b743e488110bee00b4493880b075643fc5778b95002e11ca16ec695003e00b4140871104860b743c0854908350b7634a801f05ba0a04121802d0e2246e43e484fb07b217dc8dd876f12151a5600f88ec87b31c243d39106803f00b414083d9003e08b638887bb0459007e1ec801f1bda00b4140871106de2c1440591a31a9e22721ecc01f1bda0a040168711120610841d2880b0eda353c1ec401f8d2a0a0401687110f76007c116c41b03c22ca4957401f803e27dc34a8281005a1c448dc8b052346227200fc695050200b438887bb009a050c00f8027145a106c0f08b290efa21ec116820d0be633d2516c36f22011a5614086950059227627d86e08d2b1c4448184210eda44044fb83a723720f663d3870885030f64140869487b31b94140c2811bda00b43dd91a30f920e9440583ab0be61ea43d390ff0022005c36f83d90caa083410283210e8e1d1444e87f10836353c38747458d5a4f74892841a87b30a043e4802d124e1b7c1d590ff008e005c8d185f314420e943d387a9103a37b43dd841d08420a4c44e869717961d1426282e983960ba41bd801904fe2b42140c28105bb00b41c789f7009a050c08a82dd07b1277e2a9880490c33c0478f8f0c8eeb2dec637428185021f2434ac8110bee1b3c6fb4679867e0b7a2aac7090e16021c1e342818dca1eec8ce82810aaa106c01686df0be6195410683211681155601691b90dca468c08285f30caa0c8491993290dbe19b435687f10e1d0a06210841d066e207401682811b5a1b7c3a1869485031eec12986df0cda424c40d402d805a155414086790f5a1aee92e83aa8cf32e44140c5551bda00b4140841f86ea0b0c1dfc6d70a1d0a062aa880b083e00b42aa8ded0f9228b41df8281102217dc3ba83bf005a15546f6841f0f92277c4308a2d28f620442fb8927083619e435d43bf805a15546f6841f10c20efc516c27524b648aa430c861247618024efc41f11db1f246c947758f021c5c229835310190efe2aa841f0f9200b41bc8ded05ca20442fb86210eea242c1df84530856137c38b957b11d90efe48587f1101a0d4c38b81f30ef20efc053480da27644dc24e8efe8eeb1eec3b79323101a1aee5ca851d08ea277c3ba46219b0a1b2435d8cf91bd62f0c16480691dad107e2aa880b0aaa107c8d18811145a37b41728621005a20741d5887115ce357c20d925b00d62ae2573c3ab21fe005c4388927234637b4172840b0f76105c3b987770fbe214c58886e10c121a0c34584cb1bd239041458ad0883f2c8c3104293a24a496c20f428785264f54759828721290a4e858829321092b260279092958b14a49a04abd809e1162512cac5159228945b08abc8c43155401687bb103a108420e83a50756249c1bc87730eda1ddc42987a90f4e43fc4ab80170c42468c37086ad1aae11ba310c5f70be61b545b58609039618841bd827f06a60b1a516c555005a21464309477079a0e922aac02d0aaa40fc94747759e5e21422aaca2d0aaa2c5c592802d0eea54841ba82c10a921dfca73890a8a93078408382110a9225723bac555145a2c5c592877515ce1f74883839104b2005c55a890a95cf1dd42aa8b17164a00b43bc91070722096400b957b12151dd62aa8b17164a1f34408802d0f76345438b87670eea441c229841b0f524e6c4ef8ae69a2b28b42aa8b17164a1f3401687bb12ae2ca48ca80d903c2352420d84eb0ede20443dd910722de2b9a592c7c90bed2c5e2aa8a2d048600b255ac46f245a47522aacb25005a) (ReplayFast.packedGroup 6 0x8440618b81004e054c058824904a22e0421887bb0746294a07fc01f07f600cc3d6952103c2084406191df04e617e498991d523de0dd40e883a301fe22ba1fdc033003e4c4c01a8bf107f6007c13985f9006a0744280813f25d2096483382272af90fee019801f262600d483390e904e61b8401a801f006617e40e8813f04b20fec21091d523624e121fdc7bb0ee6255c2c2822486bb1dc41ae4273806653ec13991a286bb1ddc6a48b29084109ce13987c8862310848ea91ee84e700cc904803520ce11cc01980350622007c3dd8273002a08942c0809284e7419c0e682730996482412c8011027e012440e9453065600641fd8421060e47548d8835c87f73cfc40d4311803e1ddc21091d504e647ba019c01f00660fec27882d10a6a2fdc16686dd06223c9426f93f28a6b0fec2788033006a1b8c28084df0dc60b4435e8289121620e40a98e9e89e3468c1fdc0330bf20fec44e84f08a13165465744f1884237748ea875123621f8a266ca0b1f310fee2fc8fd3006700cc40e80b1003e0feca0983a3209500e601c81c887f700cc8d182d123461b3c3728df68207030c067837e806700d400f87bb0bf2516c3e48289039a00cc210841b03c237748ea8a7928da18cc4f88dad0fc6040c34b871d09921f7c2c5830719fe00641aec4f110c10c1e0e58285162a3b7c5cb84791db900ce00f80350bf2516c0e681030e3a0c1c0198d55083900ce40e8032860f162c70441cd80a2163404941038c1a01763dd8bef027e16048e74035803e1eec10e803526ca0e9440583ab10a220741c8805d04ea040c303900d1f021b7c3e482a30d7a0f1420c8e9f0b1a102c1ae830f060e0734617841d16ee196440287f116022e3c6b58cc30922433482a930321ed073620b85350cbe410c4024103874a0e441d5813f10163e645c0810323461b8c28084df089e0fea081cfd30bf1017600f8035075604fc1d2839110a2202c10e805d0c0e3e040e685ef15021e8c0818421035a0c4a081c7a706da4494abe80231b79017600f8035075604fc42883a5043a040c3ee871b039a017420cc421083606b41e68312839b1ea48d185910dca24fc1fc86a880bb00d41d28391003e0874892836d0f4e017404387f119a61ab202ecb790f760db401a83a50f4e007c081821d0f52355c20b83ab0bf21f242c68307027e1c6ca508391224a21442a9881d08320174266846f0046023c0f781cd1c8213c657e8af90c2e2bea266c7a70f5210f45068e4112d1017613f806900b9106620c8b0109e21a5c26681651b2d13c6195837a8833105c0348e6902c23a4a081c3a507221ea440587bb1cba040c18a83cd03b60d266ee841882070e941c883ab027e0204428821d06da4494a5080b31b7a25ac3724035803e14243c3801f0a12181c01a8253049608d410e87bb0dbe13c435e900d1f024994184830d083648c459383c502062cbc74f41038dbe2c9c210801f0cb2040c36f83490b2b1fc440243c58bce196a081c43f0dbe13c435e85bf15c6462c39d94b1125e040c44b8b0f163a2cd457f4349883610840f0801f0c0e2fbc1a4900113862a947cc4349878a1b7c59384f10d7a1964580880523760d22284c24b0a12142e1b78719120651dc0f08ddd23aa08444f88107062e461c3be4509806a094c125801f043a1b7c02c850109be242c2a9871b067d14063e686bd06210fee2a9890a867f183422792d917010c461688e1080b31f242fc4035806a007c1258253010e2e0421680588357475421040598496094c04389c300b25074aea40598496094c04387bb026e014e1d18c90806b094c125801f0f76014c01a93550e32240ca3b89c3048648440f087191bba475410889f1020e0c5c3be83cd264900d602982530496007c10e87bb03560cfc38d893f22ae115c4e1842b006a0164a2381118746281202cc5ef0b1a1b945b3403580a606ac19f801f043a094c38d84570856154c01a91a30dca242a01ac05303560cfc38d8553003e08741299157049624fc4e18dad08ae10ac211841b084207840a9867106220c24341840b0f7616344fb8b4d228a073c68e8ce10222502402c80350a7214ec58c4059850a4bdc76f8ee71cde016474441119d9239ac7428ec302223b0219fc01f0f764034129824b003e087419f91a30dca2d4c1fd89f7074e1e8c354831701020fe21fdc25304960d147028456868b163c22792d9202106ae02982530496007c10e87bb03561f74184871b0622106c21081e1068a2fbc09b83a307f6468c80086e5007226f21fdc01f0fba2fbc21085ef0cb21b9436784210f7616041d183c51b5a2c9c4028b010c360d266618b8f09220594813434584a6092c3dd8211018619c47ab89c307461eaa0d5c01f0f76403402982530496007c19f81d1068a02044e185b303550d160e883a3026e094c12587bb062e0214648433f803e108420d8ddd23aa07844f8831714be2ff2029c24b003e08743dd836f061a0d74029900d067e0d141d382710f4e34943544345861a1eec99c433f8f9217e4367832d973e0b462f38c1a83a32f5c2ca410f8c1a1402029c01f06de0c3410e86e523461eec5bc8d8d0fbe105c7be401f8f76007c70f8daf003d00b64c290c70e1e01c4210401f803e014c3d68747045a00b2029c747003e0cb40298ded05861dbc36e4053803e00b41288249049a)))) (q (q (ReplayFast.packedGroup 6 0x17bc833808d0e86522a03ec01b0e2a1b7c3368dad0e86523a01ac01f0b1a1eec38a824b201a1b3c1a282d10aa6115c792842b27e500be4a98804804317e4280401b803e00d400d860700420e941d582c7072204fc4ab8b81005e113c38e841f00420eac00f8035058e0e94017858d2346006c3038957027e0e445c0844f0e3a10ac3d387a9103a00cc03c82a30d520f1435e8e9e80f31d94a3a402f803600d416380791f9a01f401785271b8900be00d8021003e0e9403c802f057201f43f8860712ae0afc3b987a9200217bc3d3948080fb01f403c802f00420ae400d801f0c0e255c15f8773006a0eac09f8cae816f07cc139407d805e008403c82b90036007c30383a512ae0afc3b987a9200200d41638c4f1d2e40c203cc01f003600841d287a92002181c4ab8035058e01e4210841b041a193c32c807d0ffe1dfc295880480fb006c00f8021074a1ea480080790842196401a83ab10e2181c03e4079803e006c01083a50f5240043038957006a1eec03c80b706ca12d43b9916f100a038e5628474816f1eec01a801b0042007c1d287a9200201e41638607084e10041bf80fb00fb098c00d8021003e0e943d490010bde1b9203cca1f0cb2042402ec37f08021072017c01f003600841d287a92002181c4ab83ab027e0e4401a802f0066017416184210a1e193c34c87e280bb0dd4156850880671eec429939b083500be00f801b00420e943d49001006a0e441638659083a00cc1494021803e006c01a87bb058e0174128824923be2e040178021288e0e8c9354021804201741ba8251006a006c7e680a7003e181c3dd82c700f20b0497a92110eca20741248b81005e10ac21680270f5a0814188827b0ea618d4205858d0c9e27dc2978b7701be0c740e7850d26ba01f468e888319c2216443180e9116220242a180e709a63c5a03cd521049200ce74b84fc805f017401083750f760924a90801f006a0b1c8ef825100363f34053860717de0e8c3d690010cb202dc16092110eca193c188827b103a1d4c31a840b005e1fc49ae81cb02a60cac075895d140e0c9c43080e30a0a01e4073803301d24d343fb87f32482135c1ac917921a100be02e802106ea1eec1249521003e00d416391df04a2006c7e680a70c0e2fbc1d187ad2002196405b82c124221d94188827b103a1d4c205895d0a0a18d4017800c816f0aa427e80b70efd017601a8021003e006c02e81cd00a2181c5f88093147a03d202ec01b1b5a008400f86070f76017480087a50ace468c90881772afa1af42398e11100a0f149918b2682ef1d9437092f50d5a2ad4331405d803600d400f860700b9054e3b0856302a503d638b817681cf07540ec8e64805f00bc6628019108a0c9c07380f506b227342a140e79b1e3b82017c16511ae00bc2488ff712863ffa017cffb1286400a010c035058e007c00d8021005e181c0738bf32325039e01786070f762fc48ce895709da110a017c607058e31148c94021803e006c303803517de00bc0739001058e477c01042c7941601da010d1a30c0e255c1638bef027e0964131871d004215342a28dc4858f1b9438e941317e5039e163801f01ce006c3038bef006a00bc131431185c20b9406480d901ba201a163c01f103a039c00d860717de17bc1d18659058e0b3409142c78842042401a841d066e0dfca09904b003d098e40287f103e6464a073c01f003617bc29b86e48067281c7918ee319ae39dc28c80e7121100be94d9290803700d400f87bb00660e9440583ab103a1ea41c88077027e2e0400d9313005e1634215858f12ae098c48593230621098e3b28773084247548e887e2805f00cc1d2801f00364c4c01a880b00ee0e4417287a9103a1eec01791a30b220b443ee8263172a0b1c3c0877906ea44948dd82a309c23a7a163cd490a3a2ca450442638066202c01a83a507220b9400d802f2346007c98987bb06ba098c1ba83be84c70724370869716fd09167208ad0805f007c1d5813f074a4c4c0578391101601dc5c087a70f52207420587bb073617e42c587c31f361f249048e0925ea09d43b98b6b087a12a4183802f0656532c55d8ac329d22b1a00dc01f00660e941c883ab027e00d440580771702006c2c7844f2325006e01a8033074a0e4440582e50f52007c00d91a30b660b442a981c90fe2091416382bf101a098c5cf8d39092e2472163c0330036468c00f83a50f5216cc2a981c90fe20eac09f8035015e20744f682739c8231da122c6e50d9e2034792849122a1006e00f8033074a0e441d5813f006a202c03b8b8105ca1e9c3d4881d08161eec1cd85f90b161f0c3e487df01fe006c13d8c630ede0ab438e81f302421fc40e5832b06f6178410d84170c3e3bbc23c8eec84373a7413982c6803700cc00f83ab006a1eec2c587df00361c72017c1cb06560dec503827f043600bc122883b10de0eea00dc033074a1ea43d3801f07220eac09f8035101601dc5c087bb0b161f7c07f801b0fe207cc1fdccaf2521006e019801f0bf21f2436f880b074a0e441d5813f006a01dc5c087a90f4e1eec2c587df01fe0b9440e843d0e8a13a42328b790fc20cac20181cb06f6218413f801b082e532c55f8ac30c2e2b0200dc32b1d3a006c139c16102a7502c73940ff8aa62d3c272851d087900ce00f83fb00661eb4a9080ff04e617e4124825103c2) (q (ReplayFast.packedGroup 6 0x1dcc40240e3a0da560a03ec1c7030205dc00d80e30f9a269440889570e2e00d43dd869f058e03b403e87ad06ea5484425915c80fb20346d6906706a61a2c146807c81db4c8c28e876701da065c4f78420838f038c00d87cd134a20445ca418182ee006c07187cd134a20444ab8717006a1eec7eb869f02d60e941c88b95038e20344ed881106a60a8c0c091250efd071e99182c3032f1c5c81892fb0ece03248b74181a2f6173c31040ed8a3a0f6a071c18102ee380c07681970dae038a0cbd067158a11ba0c0c1770f764bd40e440ed8f7605dc00d875308163cf48d1881112ae4bd43b987650e2e03b41d286d7109d03b60e486e10d061a6c143868b06a6427c77f913d22064ecc19780ed256d05de00d860f0c1617cc00d81770f5a06dc0c0417782ee060640e80b082ef03d400d860f0f7604cc09c81b71206419c12c856f044903d600d83ab103a06dc0b140eb8ace014404bd31308ad01f689d8b951bf23c92029cb891fb900e6387871c805f409c248901880432b6c2238ad0803f3bbc23c8ef28037007c00d8c8917220dcc368401b8036008401787ad06ea08b2017c0210036007c017805300fa344c01c9365074a202c1d582c328260e441fc8a0d1a9e16341b08373089e025c48540398042504c010802f003e01f412480e50072344c00d8b8108564dec43640e79d3e05ec0b48e7c81cb344c043842d170100e601080eb004200e400f801b005e01f41b08373282609246898b810856113c339802723721c3c04b890b0bf21d2422d4097a3ba1a5203ec021005e014c00d801f00fa0e941d582c3057e504c3d48391027e0d841b98b8104f2039c3f880e480fb00bc010824900fa025c43640e9878e1eaa04bc021005e01f4160824904a2006c029801f2186504c8ef8b8101ce1fc426184c1012e2012073c66d0f7610f40c094e7071e481c387407d80420924128802f0036007c1b9807d010e1fc45c080e5898613042ab880480fb00841b98361054a4a6c1248251005e014c01c801b003e01f4a0991df170219cc21e80e501ce03ac6a740e58ce610f42a4846901be03943ee85910bf208148ad865e81cb1eec41e870d142a0e3c6a7407d8e26043a029c24d23a500e63e4802f8042006c00f802f1a2600e40299365074a202c1c88a110dba01f407285cb0571039636e8d4f12fd02566598a69195632fc5b98c5280fb1c541b3883d0d320ae2029c01f00360084017803900fa071c68987bb049a0924a098b8123be10b402989f7111a164a029c02f1a26008400f8039282609245c080270dba1eec029407d8bf2288449f84ce807300bc00f8039075616348d14039805e344c010801f00363d7c22b842322ae24fc8ef91db1422516c26f827b0dce102c12682a9056602bc210841b103a468c0f091570f7617bc2c685531bba47544fb9207032e18cc0188cff039e33842698094805f008400d801f00fa071c01c83a528261ea436e802f17e640042c885530fba07243f88697107900be1d28391075604fca098b810f52202c2fc858b12ae1c5407282b91a9e1aac01740e59f9a0ab443d8205084100e603e8021003e1eec12882490dba504c5c091df004e03940e88bf320020e8c2a9803881cb0084a098e970bf101f6010827b0036007c205839b0f86516c7af807d074a202c1d591a3103a504c3d487a7072204fc2c585ef0aa62e043b783211c120ab46a780e501cf1fc41ec40e5887a072c37a832b06f60c9c7d1944a80fb007c00d8f5f0042516c126825104920acc16389c3084220745c0867300fa40048ea88d280fb1eec2f7855323aa1eac23a83a300b3054c67f815d279a073a010c01b003e1eec01083a507561ea43d380590e223f5c90880330b16163c8d1807d0dc2140203ec7110e62523a02cc01f00420eac1d287a9103a006c03e87c90d9e01642c6803305460f1474f40598042006c03e87c90d9e0e943d4801f00b24004196405980420164405801b00fa1f241d283910f4e1ea42fc8a2112a600cc40287f110ca46ec23a8c1f0e1d0166010801b00fa1f24367801f0f761c548068059065901f6372801f075604fc1d283910f4e1ea440587bb234600cc2f7858d0b160c8470486df058e2e0403e87f10d2e1c3c16f91ed1bba107203ec7a70f5200be21e86f50d59008600d801f0f7600bc3888fd70042160c2c7858913ee0e9c3d383930722468c61988491b861b8401ac24312050086017801f00361c4490880350f9217e401081d10e6213ec09f8601287500d6017801f00361c44908807d0bf2074409f80350dc250ec27d40358f764c4c388921106ba00d203ec7bb003e006c01793130e2248441ae9209006a419c23981c90e224c4c3dd8fd70afa162c4fb83a70f4e204c6e192070e6a131201ac7331fbd00be00d801f00fa00bc01a82c70f9201440e68bf10d9e0a24833943b14421c4c1e3870d11da0b448c480e4806b007c03e802f0f92014400d87bb0e2a092c01a900d00b21b3c19f83a705a224fc2a983f901cb4fcc792402f80fa007c40e801b01ce1b3c07482c70512419c07a8a210c0e36b45f7813f28760f1c4768177005e384440283c501ca2c9a0bbc607198200bc2c840f5a0ce17e4168850103a23c94336813f280250ec47640e98f761c54806805905a23a7a073c7c900fb1b9403e801f00361b7c6d6866d2346) (ReplayFast.packedGroup 6 0x106c21081e10422030c8ea91ef1bba27c43a9801b08161eec21c80551a2616241a28e031fae255c1d589f7074e13245ff91b7228a0fe413d8c8322ba1d9467f80031106057442c8e631ca2396444585128007391c7378e751c5a39940018e6c80ab006c03585fb0aca106c3dd8055279e48a464184fc80ab006c20d842d228a01ac2fd842103c2377421c85650422030c8ea91ef13e207c43a987bb00f209ec64182b9046a0944112824d17020b7c0a3835902b616ac7d883a3016e059402a8181039e12442838fff1e9e3f64802901703aa05e20c0d0210922404a05bc01918e602dc6378c6d18e24e24aaa415b8b7a185419580b7003231b42ad8c7080f3006c20d842d00d617ec21081e11bba10e42b28211018647548f789f10f7601e42d591970d3a1f8c9c287ab0e664cfc1c888c30a16419c205839b0dc21af4593815b008606042688aba80f315942de87e10efe1df403c86710dc110b6210806b0bf61eec1c789f71016162c7018fd721ad01ae20d842103c20844061801b087201ac689842d0e9e0e9a216c9150aca04dc29688c50ef501ae00d841b084207846ee843923aa47bc4f8842d167e03ac0e4806b28ce009c00b8ae680d74f3c035442d8aca16442db87dd0fc21df2035c06b085910e683a8ed302a110b64878244883f381422c43bf877e0f6e2fd815e865f182c991832f22e90f66331865d02124c8c28f8556878b1b9411e43bf8aca3bc21accd53004e132a1a2c58d122901f61a9807c866b0cd49d2433f81ba032c1bf432f8c5218944e3432d8d2653ba193c1430646424c08986930b790c768e4852c80a301445dc4311921648f40afc15f01d6127c24984991df9007e188801f08fe124488f4311a2363bb42429116805f00bc73e430ba47e14844fe42438cda0a9211ec5530615067e11e93e908fe06740008243033e3e72185c45301d50a964968feb00550a4e7dc8fbd08fe3f02146c491090a43f2143d3cd1cb5098e7e394831f75090e7d4847f1f55076637089de839b19b4a3841c7969a16f20cbd4cb032e124424290fd21ba4d4c84d4197a9962e5c870935305dd060624890a7222a4d4c87b415f81d6057c24a848d1e41057e781849b2271056e78190a1220a4d4c872414f81b620820a6c71712ae13ac3c0814f0ef904460718f211f9e056c81340e381c614e429f8b0281c72c6429d8afc816322b423587e120b101f68348f0302be406202fc5e70bc62c6a016c4630d75006e00d802d1b5e0eaa00dc02d003604e492e928b1f6a46a2016c01b005a017c30880f50be6082c4a5807d13ee0e9c07181be80fb006c03e802d0162017c07a85f3027204444a59271066e053418580fb113a0dfa0bbc1ef09e5053600d807d005a02c402f80f50be604e408892710c223edc4a5833707464d1c10587bb0382079c3cd8f810cbe1f241599311100610e40f94111929649c419b9347041618447db911310160e940148bfd0f521e9c4478b0701c647dc0e0837f257e13dc274945b14ee197a07ac9cf188a269202fc01b00be03d4938860b04160eac8c6882481eb006c09c8133016200b402f92710c164d1c03e87bb01ea0e8c3ef830d0e3a0f1c3e492710bde0acc938860b0fbe1eac18690670add03d64a592710416202c1d28b07207a4d0c071c1e72111017e00d802d0be6183c09e89a51f6657148ab895700be081c93480c480bf183c09e8957134a344c02f8420816300b400d87bb0bf2082c9a3860b24e217dc09e89a5038a344c31c8c45207900b68d1881d0162038c1d1802d0f76006c07a835501ff273c09e87fc81c700b4689801b12b2038c07a84590856242c276903281eb00b400d80ed08a624fc8ed813d12b23cdc2c940e380fa1b9400d802d087e1a7c16880e30dba2074689941317e64a6489f842f086203d401387bb022202c207ac1630756049c40586e5282644fc0148bf300fe1b7430886af036a255c38d8713062227b467480f51abe0ab4356871f18a632f43248c8681eb2e8c5e440e3803600b403e80ed0dca265c229402d80361a7c00d8d83102200b4075807d0036360c408802d172a00e628e8b4e805b006c01690330c224e8c03e86e5103a0b1c89f803903921fc40f980b1036a058a01cc6dd0cde1b945a780ff0a3a14843d48dcb074900b600d807d005a082c0a6868d0a3e416c2ab402d8036360c408807d0aa603ac03e85530f76006c07187df0dca1b74a09913f00720acc126842108361c7410381c90cde00a43f88469005900e603e86dd0dca006ca09913f0cde00a440581c90fe21a5c34d82b906ce353c01c40e38036360c408807d0c16154c07180eb901a03ac24784911e4903ae78e849722a1038e03e801b01ea1b94159881d084206dc058407d80fa006c07580e302ee361c229417781da273c3e48fb3188a1b6ca618bf081c7006c2fb85f9027a2094025817708ae10ac0714177939e3112071cc110f76038ca158bf081c7183c09e88250096115c218820b1822476c14987bb1fae27fc41b9211175e4a2481e807901c6197a075c07d003605dc0c0813d12b203ac2c9418180fa3cd422940ed8c1e1844229407d803605dc03e80ed030248244d29041206245d42f941818fe2006c2fb85f9139e04f479e8435041621a47ab8825211e35b423740ed80fa1eec0bb801b134a17cc9388a1f12ae))) (q (ReplayFast.packedGroup 6 0x16bc3e487cb0aa6102c3dd827b28b60acc12682510552114c7e48421083653fc8ea8ddd08e2009c2118fb102860e3c0c891b70fc61d443738031039e390428384b7113e1fcc441849102de05947c742458036468c2d587c90f960eac87f8017030f50c43f141038f86154c0c381d700d21c8c0818eed1d7e178475541d783ae0a5c1459082830f1f0c2a9835301c6446c84e85e12175040e26b877480d70c1c122405f8036008400181870776017c6d687cb0aa6114c1838ae115b22b6c5368ad280bf006c3e5806b061a017a035c01b0f92023436f81031b5a1f243e58289220e1ea43d386ad06724ca4035810502a20fe21ddc1870042006c3e487cb0f86000c2a9827b0566093415484530842106c440821d83c210e46ee801b0b36102c1cd91b7228a072c0a9832b077621ac40b924d272245e474341878042006c3e48003030e1b7c1d287a70f521f2c6f683ab0f761d1421b8421083641d410e443787561f2c87f8011074a1ea4216836d19a510b619c87c9067e4ca4035810510420fe620e821d8fc216f20c3c7cb075643fc00883a50f5237b48d1876f06e62de405bcdc5080618bc41085bc80bf184c70440218006154c02f802106c2061c05b834504a20acc2fd8310829f17ec87f8017174e11c40a785b6816f017c0109413043a006c1fc824904a22e0421b842b030e000c16682b30aa61eec0af94ef0b5e0e8c05b43f9830e017c010836100060d1636e81fa843b000c2a9821d063a061c00186dc843b061c00185530dba08741d38805068a242a10ec02100be0d840c380030dba07ec124941304a22e04013801b0aca0d9c2a987bb0f4e0e3c8939207100a30cc2c4821d0e1e229a1e2ced91d963a449818ef6843b087421341fb874a0afc1c88278830f0084a09805f0006154c00d81fb08d60c040c3845307b5061e00d941308d60c041b0846d11820d9c2a987bb05661a4c0c383a508a61ea490385fb167e432401e94e50502454c89b90f5229a1ba43a643018ce251c41c9839105e907ee010805f0006154c0fd8301063b114c402430180360acc1b883a483f70084a09805f003619c4a38839307220bd400b81fb24660acc61241fb8042504c00d867128e20e4c1c882f5002e449c02f83730006154c1d5858d100a0ab40ecccd302b5075e758827f1d89008601081d683030e9415183912249008602f8003003607ec01083ab13ee0e9c7cc818103aa01e41b6825313ba28342d584671851060601081fb0756000c1d3839300be006c2b287bb03b20604180830d2115008600181fb0dc6017c429855300361b3c18e838f07220e8c7cc90110546110c21580e3004244e218ec00300be04fc09b81fb0f760e9418e81d504963ec49d641d5867e075218ec00303f6017c3dd81d90302163c99041fb8006006c0fd83a70dca1aa41d385530d9e0c74689893f07f10c764ee85af016d07ee02f801b000604fc09b81fb07463d9406180cd0d8e4b343728211024507ee09f94a110a6154c00d83a507221b9413a82a32022115c4b48087259a390202fc00300be07ec18e435986ba0eaa18ec55308a61b741ed41fb83f6504c02f80030aa6006c18e83ab074e09442298a0d08d63d0218ed41300361eec1ac804d0746092419185fb167e0c7411e435980360e9416182b90f521a6c21085fb20ea16e20fdc05f03af000c070c5fb167e0f1202fc0030036017c07083ab049208b41d5825128260e9c506846b0726075c15481fb083608763f0930d20b1075e1d3841b016328341c9930d0161038602f94130036159400187bb027e04dc21683910746283415c81d708d60c042c5835901c2263c10e43598f4e04fca098a0d08d604dc2b283010b1a36241c780cb01b621ec1ac41d789fa0d2413c40e18006017c216838f07460ae409f9413141a1e9c09b827b003615942a9846b04de0c042c68d8908360e6c2058827027e02bc09b8565060216340cb85bf256a41640f780df01c21324373846903ae1ebc5ac8a3116a229bc5a24469972e4384299909d06f6118e23f90a2885b04dc09f941300360e947b2835d849208b636e886c80bf06ac00185530036017c1d583a7072208b46dd825306ba1b945c0827528a62c9c0718f2102de3f3a13ac46b0d5108b61d594ff058e08b41d383ab0036154c37286a900f227746d685af232e2c9c122405f86ba017c1d183910006154c00d9011085a1b8c13a82a3088610ac36780e302be3c842d7845b82ca00ba221c1370aca0c042c681d8885b11ac174c6e50d51017e09b813f0006154c00d87bb074a0ba46dd824b0dca0d747b2901128a62c9c071805f22a216347d881d886bb030c066949e85d30e9409b813f0036000c1638f65045b06040ead06708e106065f881d88007006c001805586de0de402a40038036000c3e587c908a61eec1ae94fb2412108420d91d51bba07844f88277087206041d583a70f520e440ea84710a16419a0eac5bd0fc20c1c3be8fdf048a419c9f341818006482400d94fb0842377413b841b03c247544f887c90f760d743e581d50f4e06048be909283ab0f4428591068303106c0f0843908a6006c3d483a30b7a08b4a3082e882f341d42fd85ba82b730dc356414783de17ec80740b79cc200ba03ccd1307f101ae54f912b13f216f2001c00306f2006c1b78055858e122a001c06b0bf6) (q (ReplayFast.packedGroup 6 0xeac83a92d300663e043dd808d0f4e022c37286cf030201f4564809d86a640640b28f0280fb17a47c4842b11ed00ce04683a507221ea41d5880b0006006c045807d0836108401990c710e21b9436782a300862ae203ec2c7011a0e943d387a90756000c00d808b0f760cfc04e8337082e0dfc063838d247e189c86f882121262b242de801728620604367807c813b0eac1d287bb011a1ea419a833f058e1e9c001801b0116107483a810525a60dfc03c83391f12424c00b943308e10236001801b011a504c1d287a90756108442d907501270ba4969408d86c2000c00d941301163a5c1a2405f80361eec2f48bf3004317a430383d880070084001805f1e6a02341b7890328ee249407c897720c221741119186811b006ca7d8f350f96023400d87cb29f6441c1c987a9241213340498421083624940a381e1032e3592049c01b29f648242668379091502366898bb9124d017e010801b0f96017c3e486af234616fc00186df0126023421f8d13124e176c46f823504920acc1c3807b0842106c0d58ce903e237741f887510fc6185404e80b3029a1ecc0b88185147e486a0c2cc07072a33aa059c0b319e1027604e83e1030a0f0c439887711ca22dc47186810c82283c6ec8dd70e4221d204ecce916a202740c881c7176229b45d641c7872a48145df41918cae2f1a0c2c2c902e3195c65d414d90860e2c66e40b399de29cc5b08cda813b210c1c58b9a812725ac126871b298e0aac059408d803600843e4805f0dbe09ec8d187c3000622045bc840108060234210885b035629e44f882a903e63f2410e408da8261f241b982b301be0eac1d2862f114220849f5405f803600843e487cb2346000c3dd80930e3605341d383a506aa0f44129803b054a017c193866f237a02342108a79013a4c120a6c0030042006c049871b071e0e440a6801104a6344c0518e5d06320c6c199836d132207cc25f8dc4829f2b5c5138ad915a62704566414d8036516c3d4803301261c6c3e5814d0046116401d414d87220e3c45687432476418466940938f92516c3e591a30f76441c3d487a707262de42018151038e16ac0c8403b810200ec96c405f9faa090a01dc087018603440b881f2804300ec010842100063cd402f814d01263f2449281478a9e027607c81f28127006c001803b0042106c01e8197270900f6505902d00ed008601d805f00060dd41b782c7007a3f2401083ab074e4a6c03c814703e5008601e803b06de0dd4001805f00425584049804d013a051e8339350813b3f245dc81f2812700f402f801b0042053a01ec03b06de0b1c1b2837500be008400d846d138e2a7c01e83a7028e1ea420e85fb13f216da01ec03b06ea0dbc02f8021000655840c2801b08d611b41b782c706ca0dd43dd880b074a1ea43d38079066a481c27d83510eee17f4353403b80be0084001801b007600f41228fc9007207ec1d583a700f207cc0248a0d08ce0d64049809d1b8907ee14486e303f6013494c83da85130d7442d4245800600ec01e805f0042006c235824507560e9c1c9807911fa1b945a983da807b02140408a0b00ee03dc01e42458036017c236803b00420ba4144804d25322d3c174824485132d4c14442e98f760ba402683a304920a9434986a105810ba6161869b057100ee02f802100063574180803b07560e9c94d839300f207cc21988fd048900ee001802100be3574180803b1f9207ec94d804d05d10c060088081010e0ba694c81f283f7006c0a7c3a50f52053a01dc05f0042000c00d87bb08da28d40fd8289253601341d181850496090c988803a85130e9403c82458dca0f6a0fdc0210f760d841b3956103f60e941aa82b307b507ee00d88c10006017c01087bb0f521e9c03c920703e617ec0af86972121065e3f08977239906161d1910681630cfc51a408da53605cc0f9405f8042017c3dd80110046030c0689413141601dca3d80050dca27a202fc01b004202341d383a5009a0f4402f408d86e2006a02fc3230bf614b2010c0030036183479a802100be00f40588fc903f602341d38079281d023600d80b11f92183479a87bb027e04dc0c28471275a092c04641858c1a113c8338467032e061404e800483f7183401e801b07560e9409f80790432119c5a7819789f207cc38d871307f502c623580b0807b282c01e8076816319c410c947080bf0084001860d1e6a006c2b287bb28262fcc6229411026e00c402f87ef07463ec202fc3a507221b74436836103f500c623583008043000c0108031099a1c94010800300621334001860d1e6a008401886cf026e1b8c02f883902a229e4371812280bf242c62288048063183479a801b0aca1eec01882250dca1aa41d39471027e19c412c803d8e364b62018c2e907490086001860d1e6a006ca098bf3188a504409b80210062092436e886d06e6201441c919f02a24162018d41317e6311400d8565074a1e9c1c882190dba10f44368e8110090086001941317e63114a088137027e16fc3068f35003615943dd839b118230ec180867107220e8c21e84c1097a190c01e82e519d200840188a35055a2012018cb530816106c95a90590c2a318c210819703e22f0c5238bbb16de0f8c1c54021a82602c42134003800600843e4805f00621b7c00d91a30b561f240c8c6970fc500c6001802100be091400d91a30b56) (ReplayFast.packedGroup 6 0x1cec5a587850abe262c5d2401b9bbe33f45e283e1243500668ec91a900820eaa002c31306361c540ed4003800a000c8cd802d0841001600183ab24ba108400190390755000e001801b000a388c4a5927101164d1c3dd8639065e05dc00c80211f0203ac1b6808f0dca119c03e831c80431eec9a39271065e252c19b860b04160dfc0848bea8033000c002927112960cdc00d9347227e3f34013856b01be054431284670b790016001801b004200149aa90da800b0084001801b0f76001487d91a30f9252dc2a984530072021404080870186033406780d12826282c7cc92cd171a006407b831300d656c41d1832c8033006c002800300421eeca5b855321f600e496680792826030c06680d1019e2e3404087c90d5e468c2df840b0736105c0418235061a40dc00c845d016626da00cc0870102114c19580191345020e229810280f3008401c941314163e6400d80030f760014a5b92cd0102021404190fb08a6154c3e491a3037a4d0c18c83a3065a015201cc0030036001487d80210f7652dc22987c901d601e40148027002e15ac36f8c3708d61d146c485270c390016010800300361eec01c80110046030c0689413139e00143728459077d00e60108003003603ac0148027002e02741c795c513ee41cc01c85fb01c21b3c16788391042039a04ec003004203ac03c809d016e1082075d1130496094c88840b78006080421c82070042006c3dd8029004e005c05b90d3059e2fe4002942d01ba0b9a05bc56b0d9e1b943dd855301c204f41d38275143a2c9c088409d804201e400187bb296e03847d9830d1e3501e6001801b227e09341b385a10052009c2b58fb3013900f629f8c748067009c3754021858e000c00d90db000600cc1d38139027a008400d803d0f9217ec03c8421295e210428e817880f3107c0af403d800600cc1d38139027a04cc1d28021058e006c3dd8039234610849888207036e06d408f8e09007a20043f786df1b5a169c0ec403d8ad64d143d581f30ce61c7201cc7bb0dca1b747f5913e80670e4c3d482c70006006c01e80330f92140c03c8039077d00ce3d387a90042000c3dd80330dbe108420d82071aae2572059c05f0d02365405b40338f5200841638003003644fc210841b0402081c21c80b300f200ca059c7a70f523714ae988a1087902763b782b90a061a6c36e403d871e0e4c16380030036183c09e89a501fe01e4b078c3d1e664162010c02100060b1c86d801a80430b1c01e809d2466000c00d87bb00420e9c0998139016609645dc80b1044e03ac8d187c9170e53bc36f815b2652081c02a40eb8dca0efa059c003074e04e4099801b08161eec13d913f06c20acc7f587c924662cfc2fd823d016646e431e80f109820b74a1694e12322242a059c2cd219e3a7c87c8c3d256a415c9819128804300f407582c7013a008405883a31bca0e4412c804903e648cc3d38393071e02cc833801b01c2468c3e485ab030d03ae01e83a3058e027401080b11bca000c00d80eb0f920efa075c03d24661e9c1c9838f07460b1c04e8021016237941c88259009202cc83391b92862424205bc4a1094601a4071405f8976034c02f40b38006201436f86ad2652081c52a841c80430e4c001801b227e0acc3e48020813b000c307813d134a57141d38d1301fe0e4c1c280c4807b0b1c001801b21b600f2049c44708922e1201ec003074a1ea41d5813902660b1c8898fb300361eec01087c9007a0cd436f88ad08d610b201ec00300360b1c8898373007a119c6e240719bb211246c8405f888e11246a8403d874a006c16383ab06e61ea479f80b7083900ce8e585bc80431ea459f85fb0a06357403c846b0dba03aa001c00300360084019803d0842083424540558656086a019c01b00aa0086001801b011600840198f81049a36b437286cf00be1084593820508720e34229809c80bf006c001808b004200cc12686cf0dca094c7c087bb06da0c34806805f00fa0c7418885af0245017e4ab87bb232a195418840338042000c00d87bb058e00cc20d8421040a10e402f83a70f521e9c1c9839125a6024c4508dad20ce11c4106808b1aae01c4a1940938036022c47e846b0459017e0018033058e008400d83a300be0e34883405f809a108410284390036022c1248323012608b2019c2c70066017c1d3839301660cdc20b837f018e054440d40b3858e00cc02f83a70f4e1ea40108003003648cc045841d020a08141bf843906724b4ca1981d480bf006c00183a71f9a0d84010839311fa017c20b82b3016601f43cd81eb103502ce9a780b30fd6114a059c15f100a019e2d7881a80bf1ea420e820501be10e423392d280670084163800300360e8c019805f082e441c2f4860713a1017e0019335003500ce010804d058e000c019841700be019c545845880cf000c00d82c7004200cc20b805f009a050c01383a305663f3494d80b31442019c2a28b8881671eec03e815f063a023634e94ee80fb155c290923e80670acc1b080031f9a09ec02692330036022c205841d20ea081406f86250b3a050c013811508b2513c8dc8033029616ea019c91908da0b3422d83c48043000c1d583a500663e040108421035a0c6c38a84188043000c0198f81011a006c04587bb00fa105c01086e50d9e114c0c0835320d205d4781407d80060e9420e87a90036))))) (q (q (q (ReplayFast.packedGroup 6 0x44348b08b7d0ba9080e303858d06f210f20a0c09f1016000c044800913ee049c11a841f071e1eec10e8dfd028210b407593a0813f002400180890f760274101860b00721f7c114809f0b7e24d45744229827a139c4e783a7231e012a04fc7bb013e10b42118a388407000c004833d04060e341db85d318b1080e001808900120cf42df809d085a10443d7820327422ba4313923f06761c7c4a08228867b000c0448009013a10b4208833d071a108c2ea433d80060224004809d085a1044101833d1baa487a19ec0090006022404e8203085a104490f87972bc5080e0018422813b1d0c33687e30fca10dc91f862d0d5a10243f8833d12fd002600180890f86001c1ac8009064e080c04e8bb3085a10ac51c409d80061d0c33693ab086e44fc356802908660274863851a864f000c3088d63064d00261ac800301121f0c003841108621d0c33684370d4e1abc21c8b3f0f5e24dc4638089243e1e3422180090952115c3cb8c5f14c6328c49d8cb088af31ec6218a5d03061812221c44318de298c65181a318fd110e90f878b0f5e24f4472875b0eea19ea21cc00301121f0c0038422886f1d0c9b183cb0fc910b62168cb10d6e32b2216c6bf0d6632da215c7d3085a28da1acc00301121f0c003842b0c1e04f47d984e7139e0e9c68983588857000c04487c3000e10ac2188743275610140e6942d043110c600180890f86001c21184110f5e4e843fc8929076e31842f394b2885b33cc67d442b800602243e180070bce10443d793a1221a0edc62f842b0fa61d6c426442b998e33243e88a4a88471f443e983b7198d07f66778a7503fa332a20fc00301121f0c3dd8039000d1016389874300121fc447943bb8e66136c3f1409f81122db42088b5d088200e4305809f12b616fc49a897a84070eec40f8b5d0882175c04f41418e8619b491f949a80731c4c8b8400780061eec00387330e22099c7eb8407101627dc0e880211d42162c0ea94250426058a010c267080e282c20287330e22202c0e889f70f763f5c8408613036e07540d58184800f0e3c50580030f760504ae2880b13ee44fc09381b90b9a001c20593a1040600e41f38020881719cc3a18fb10d5a0aa43524203881656b410186bf0f0a290a003d5c513ee202c11a93a10f760e3c0dc8127076e001c824840a88331c4c7c24141800623241db80030281102ead68d431a4e34642af86cb0f0905064058235274231740a08c5e85d307fc0fb8aaa80c3159403090111ed107ee0fd82e9170508c64af823107f755641708ff885d307ec17441db83b62a3a1fcce9d20c6124479643e18c0e4004823929c85c303641708a2a87b3352c4118b82878b1134a5a936081fb377c6a38df1178a35d429e9636811f2e7407e8d1a810f24144be808f148101f6043807d17890efe1f3891687772db435f8b5c873730f40df43818b1a0e021cac71529310e2e6cd8dc919f22ac42a88d4480970d5402580c486a318345f642818502089c89b433386a20cca1c2c6b527c106067e48187005206021c0cdfd1579083e60e820f0cc50dfe2f78a9686f3410c81885c508e90dc6666859686db33e41648bc280f31b041098b3f0f2e2a6a038c07100f10d9636e8288815702ac06243438cb2286218ec31d119e0aea0a3c31d028e0d0c15c435d87221b740804359874609341aac393018a065caf980ab8156031c9174101851239c4080801886a30f841f38cd0868b15849998c08867f0a942f9433396de0f745c1432f8dae275a196cda116ae3392157c7a916e1008e36c866f055e114c01182a91f650b3e002828882b748bcad54023802e009c011815a855f1a942a989a50d5a0abc7a0423d8052009c218823d049a0b3c2fe822a864f44fc059c673053e02ca0c0c67303010c7619c8380862b12c450143118e2a266210fc3190376255a04fc21f013d0b760e482b505b90ba61f48a4685bb0ba424382dd22721204898430198d231fc4ec8c8085d30ba464d411182221a02174c47d226e120c89742dd891a11ec8a34111822251ac2268bfa858f1f7418c422da9560c52113c227045a366a15fc815182509d649e94d504e90a8e3338d1a85130b0c4c182be84eb36846bb8d7b1b6d0916113824396ea448c6f7423d8e26414c33c8706845b11142248d70844f111c2248d5a83a326d43bc40e5874e1e9c3d487bb0b2607443ee80e51b850876482897d0f7e256c4a78a70843720640aa41fb87de0f9c54741db83f207dc69e41d981b2031c0a341d5903205420e3c0d902e21b746dc41ad889e2ed2080c0c904f100163dd8019246e04040648004835753ec2fd4197871e283414f80e683231ec493c418788e24cfc7e480dd137d0616a12816283031c44414870682f3350c29d8d0a82e30364063838082bf30f495a83d4829b4434534413182620ae20a3c38128b9047eaa1870082231a04811844d1ae5040e38e8f06803703dc3d8801b124223bc8118db51bbe185c6e640ff8e922eda07bc7d10fa633b200dc9212436006c47780f1a8d6376a075d1f520921f442c38d8081cf1e9c0598a0c81c31f443e98ce681a31f443e98cea816f1ea40f78e7a81671304829409d8ce61c3a047c8eb28d5021e6ce85d91bbd020e3e886fe80fb2acc6ce8dcd07de3cc203cc3f71b2101ae55b8da31ba6340c4e08de280731adc35f8cac8043) (q (ReplayFast.packedGroup 6 0x41e4303816707823d1c26481210b22196413941218c0e476c2c6828904f20ae43bb8377041d043600180070c0e015c70181a718ce0434a7f83a70f520484a238b6905aa206c15891d90192031c20481a114d1043600180070c0e015c70181a718ce0ea476687a90722048481d944716d20bfc16a8e2b103608b415b94050c5a29a406484090341015e0d38057049a442420680ef827e0d7202bc00f0f761c74806401b8c0e0ea4766839105fe1b74715400f88560b7c1d183930036050c020804700ae04341b4835b0e2a0c6413480111bfa1eec3d38ac902aa000c077800f01b611dc2ab8054811303dc65f807f011207a474d827280af10ac16f800307460e441c9801b0286010442f81d90f761e9c564812702aa001c21691a316d617cc19d82d50c56015c02a42df881a006c22683ab0fda0b7a0a3d1a9028d1136215840d00360e4c0aa800307560b7c3e491a3056a110e16a881a803710ac1c880030f76006ca7d91a30bde0bfc22183a3027e162c3ef8715089646a40a382b90e4e1f92225c0c701963dda221c0030036468c2f7821308561f241c9815501cb0eac15a881a803710ac00d83a3027e03944d6835c81cb006c21583a3027e217c1ae401b800e03dc21583910f52000c206841110be0eac11a80e50b7e110c0e18cb3197e248415f88ef003603c40ed4443882203dc30382cd0b2e3cac65942bd8dba0af221cca9d03b61184553442b874e10ac6fe84550f7644241dd8127000e000c83c842d0f92468c5b585f305aa0e9415a80550863194c3268f48883f1e5c7a98d04878b107c55740e18fa21f4c3c980e119aa0f1466c442d882203dc03f8371190e31dc4919543089a529a215c3a7027e04dc88487bb0856468c2c085ef0f560f1c0668ebb22d110ae88487bb074a08d41dd8003000e03dc20882cd196649b463b442395462a645499659155d107e67b8d990aa2371a1b8cdb30716171c6cd42dfa9fe001c53482df190d0a9e0038cb3054e064421f866714360dc21f4c11b18190f86226844a87b708c49c083d987a20fea1e7c2e102d647a41b28192872b159446643658ada247a078c1ff1bbe03c46f143598d6a377a0f6c2cd050504960f6812506ab02ec19d419d833a2cac000434f9b3635c46d98deb1bce3724257932f0cd622e445988ff118e1bc4a9d95f0867b31dc8268c86864f34ac9978d2086230dac38c94f301ae099446142a799660a9c8e142bd8bee0af217fc27909fa28ea15ec2cd08a62044113913a8333257c7a3819907aa27d41a782bc831331dc1098a6905d206220b3c44714d207dc0488f4d1c623d9c0b3858d1ed90b7e095800116b6024463b42d58c9e24ca044c0891a990afe65986b119710ab610987b107fa3872057d4ff079e499c05680af057a032400a8278852b18b420442838f6224844778c7728ae27643348dee84831f4c3e78d00847b118446542379a9a35141ec8d46845b536c32f4229a2f6097c3f2421d88123daa10cc7330efa265438341e987d20f7453d400f8812003c19d41c38f6232ca0c2c2df218e1d2c3f24181ab620d52087d1ed07ca1f92073c7d710ae3dbc5ad40a3987248bc0f487e88113351417f8d471a22085c6904023832a079c0f487e6800f000c3dd8007049a022438a86cd01ce1d0c336935f12e625d433a82d3074a103401182ab22e250b425f821901be28345a180a3009e043408787c30ab20f6a087c66d0e860ab47f4948e8047001c001808901ce08dc29280070006022438a80e712e619b43a18023055a465c3564023800e093400180890e2a039c36683a5081a1d0c9af82d3046e0c6c0238a0d0482001c00180890e2a039c4b984330d9a25d43a187bb0c72008a073c007049a0e941c887a7081a060400180890e2a1b343dd81c30452061414480411686039c87f84c1089e0c140874185830208740c24229800e0934001831101110876003800301121c5412687bb0e660dac328877d052a0c6a0e1c7bb000e000c044871522e2093415586cd014a08ac4478283031f0d6c16a818f02720074a1684c1047a12aa0c7c6110386507a0c0c007049a26b40038181049a0e942068139072206140804181800e06041b5818e835737ec0208364831f001c126818106d20e941c8818500320a220c2c7c30db90606003800301121c54126831b057e0e520afc4c30e921c1a0a0c715045a1c343848017212d03be7a38a0114d500269359414800f000c0048007031e1cc438893ab12e903ae09f8f9f2021001e00487c300061eec04487330e2205040e880eb071e27dc003815f232a505c0c240eb8006022400487bb01d64c4c1dd40eb8012000c04481410e661c440e88251205e08747a1942d0a9603ac2a780ef042623f422c818123b206ac7f4856d0a5a06540cf910c843b1eec1dd41418012000c044880b10be0e92075c7330a96151c13394210fc5027e3dd8039064d023e4be890528d62902004c0030f76022404f8a0b071e0024ae2913f03722ba400180890f76027c1c78a0b001244fc0dc880b08161cecae289f7024e08d420f842d27421f1449480eb0faa050447590230d0231c4226808e828315844d78c088013179c04f838f1016092400180890012282c12889f712be107c3e187bb02820e3430381372022270c3ef8c91078e0b3436e86f70dfa186410183e11c52) (ReplayFast.packedGroup 6 0x128a038c8eb26e24f8466f405988a61abc02b87b10f2e1fe449b891325021d7c1e18ce280af39046374019801e02e40a0845302621f242a98059026604e402580030f76039400c824907460ad40dc913f275a030c066821500a9006602580b9001e016409980031d32039407f91a30b7e04c43e485530d5e04e409381410f760e943d487a707220bfc07e80ef0fba370c08785550e3e015c262843302ce185400c405796da2d742208e27103d006607080190f621e5c05487f900ae23740388af71ab1006600c8dd91ade36649098dc6803300647078e1502c23832077c7df01de070207ec941042a04148d582b88173001c098814102a90166007804b0262000c3dd83a707561ea43d3839301721f746e180fd0f9203fc26293a708660ad42a98167263a01620b3c7e7016e0cea07ec3ab046a05040988007000601fc19980f7124223bc64380fd197e51ac659415588a6154c59f85fb05010506007813d0c1e02e2098c00f0c161eec7eb804b0116388c00380030c7248fc31380f701fe1c543a586f302ce02e46d38af3182e04e474c834280971eec0258103877603a6884832f0621012e074804b000e00b63f6802c81d3003c30587bb0c721c5405c813302723f5c025800320f203a41d283911d460bfc07781c105aa468c1ae40ef807e40f415c40e9801e1eec31c80070006114c15e87c923462dac15a8ea305aa0d0c02a40b9874e0eac12881808097003c7d9813d134a273c307824d074e455c02540198a761362007c00f1016092450589f704a20064191838f22120fec4af87bb03721eac5c090f10df648fc7834019801e27dc405824904a20e3c88483fb003203a44af87bb234617cc8d1909321e21bec05c87e281d30e3c50587bb026e270c0744019803203bc30987dd001e202c124838f221227dc1fd895f05b6094400382bd1f4a1ccc1ea81d1080e10ea077c0190fba003c1c791091016000c12489f707f6094450581371702163c303858b078e084c0af821b08ea058ca1282dc8033001c007880b00320e3c884824913ee0fec3dd8fd7057900663dd800f071e202c1288a0b0492270c88489f707f604dc074401199fa2acc18f8dcc801f0064884839101de003c4cf94f2801f03bc00c910907221ea4206824d001e000c3dd808905fe1cfc00282b900220d6c1b48f6b023610243f180db155902262069109049a0222077c01922121e9c206824d001e000c38a814105a6080c04481030dba03ba081c08b0c26255a077c01922120e443d4824d059d02263e580ee80bf4704122401980be022400c80070f760eeca7d800302aa068435a8def1b3a37346ba95f91bbd022600c805f001e1eec1dd8089266a48fc00187bb248a1cfc1e880c704a2010417f81308113003c00c800729f6017c11384530c4e4cd40118003248a24cc53480c7015a067202fc003000e0064a7d87bb001e0eec1c6815518ee017c6a38d351a9634f425794e880bf1ec412084110342582c1ac40198112003c3e5805f00321eec081419f8082042a089c02b235210f406385ab0675042e17f81d905720cec3178aad214a1f92044c00700be0904001841103da055202fc00f04d200640038003045a1f2407f805f01ca37f423880030032084c229855301120152070c79101c1039695a81130a21022602082b51bf5017e02f80678fa21f4c623405f8006001c00c822d0f9202240078003000e0064134822d0046468c2df87c90d5e084c22985530822019c0d183ab046a53fc072819d033e16bc02f40e5950629fcb2c8a7c80cf003c0018007003209a41168023234616fc3e486af0426114c2a983ab046a53fc159810b00ce0fe40cf80e484d30064007800700061f2c116c41101ee0b3436e82ad196608b46a386611a2108b607b8cb90cc235e45868d688033003c99a8003248a031c0458019038d083e1138cb304820a0c1fb86b51b39080e399897904cd05562088d711bd633e45588dc903ee060c257878281cb108c0aa80e483472a1c68c8d370346342a0fbc36d1bd506866748411050506263f18f590fc9059e4fd8a1b13a627944f98a1307c2288a0aac53f0a762a42054c7970152347a090c7d10fa6331a054c41f0f2e0a8a02bc7b10f2e0efc7078b850a722e62016c4530b9a17c42a98280801f00b4007805701521fb40938ce9000e000c2e68cb318ce07a419e40a980ae41e4001802d0426003c09f80a929f6468c5b585530b1a112c8d4805481cb104c2078b970e4e007a054c13f0006001c072824d22120e44054835c81cb049c208936b18ce06245ad4057800600b4109800f00ae1f248d18d8d01c9015e20680030426001c6338b5b14d20ba463b8091075653fc6918f61197a0b24629402d80ae468c0168453001e53ec5b580030f76363416a843102421cfc02080548243000c02b810da3460b546c680e50f91022615a83aa80af001c016800f0006015c09383d11bfa41e42658455085a09348848dfb133e011c020826906260a241a386af0111015e0018007005a0dc464385f71022114c224870314d100b608681270006015c00381a7001e181c701841118ce2d6c6598c77088e00b411a824311e220c453481f72a6100b600180070c0e015c70181a7021a2d6c4e4800f18ce4dac09f83a50f521e9c5068121210e00b4a1284c90406198a090cc771966))) (q (ReplayFast.packedGroup 6 0x6c9898c0f071e008402fc3d913ed0086008801b001e4c4c4a48020803700441c79109001e017c308801b00220e3c3dd808902d60e9cae28139011902263dd84d480bf0044839801b0022017c044838f001e000c3dd8095013e09241e7409f871e0f644ff40958c121cf2044c00701121f4465040898f76017c003800f0072000c03f81fb127a22dc0448127190e328499e8caa80f3513c08a90b30325017e00d8011071e003c3dd85650f5610641b289390462064c4ff824905c1006e008838f2212004400d800700be003c1198cb2803700441c791090036017c008838f07b2022200dc003000e07ec02f8011071e003c04a801b00f2049c0e195a3046e0e9411a91e902fe248c49e883111ca03c40d2814c812b017c008838f012a09241fd8088812b004436e89ff001e0e3c50580030462257c1fd835705b2066404a84070f3617fc2444095871e513c7fc80db1ac23aa202fc05f0f761354007408993ee004202fc00700061eec0078011007202244fb8dfd059a11cc02f40898f760d440074079941627fc43e941d0ad223f2008c079001e022441a8010811b0c2c4fe8beb0dba4c44450925d1009004603c807f0006003c0088f430112001c1998241126e23e46298b5b197232fc1948cbc8113004400787bb0072027c00186111ac6093415580a50456063c4474079801e29940084071805205b2008c00f00221c5c038824d221253cc1b587a70722253410c831a80e3000c03c80071966321c208844900e101f680f8c5280f30044989800e80e303dc3d8892111de0e1465c401180221eec007871b22e201c404491090722103412681aa80e3000c20691090722093483c821300e237ec2fa84b880e3003c38d86cd0bf203aa035cca1030629a2030d5430af1016603580710bf601e200dc4df059a017a008c0070006004400d8059046a018403f841101ee01ac038807d1c4a24f2030d335011a491202cc01b0022001c001841100b20182049c3d100060bfc7f487e51bf6102419b8041057101c6a24838a80c30b3436e85fb167e38a41c5807900d5016691f9335248a031c0e386dd2352005418e401b8022001c001800f071a159436e801b0492024c03085bf0129006e3dd83ab027e39c491481008023001c0018411003632fc65982bf002217d42e680588023006c001841100e208d4007860d0006001c65987b1197e0afc07b8191054e199c0938d47154e004202fc2130dba17e4168805f08724522038c01b075641e40018007042632fc15f86dd0bf20b4470c401b800e000c208801b00e100b6016832680e30b3436e88110bee38a41b88797190d006e00d8249001e18240038003059a1b74633808d012601c409b901101d632fc5ad81ad053e0de41a680a9100a499c158910b220a11e458f40a98c9a0cea038cccd151201c2049c0c3019e4764590408d818e47640e3407190fa055c0ca8f5a8037006c09f835d0749017e36e85f905a241f202cc6dd1c5201e202bc5e314dd00b6547812b1a410066339816a801f015c007801913ee049c4058235071e4424505913f2b8a001c00187bb29f600b404581b902d500b68d185bf0f921abc01686390e3a19cc3d5855d00be01641f3808d00e22f02046c3e70b7e024c34088f111760262038c34517362ea45de8b8b1172111459b4059a3461f24357805880bf017c62b83f50221017e68c8d2f1a4e34fc6858179047901662df80590fa21e4464c867d11e222ec2ba8c7a80b316fc38080590f6231fa02cc92111de0c0202bc00f003227dc099880b04a209241c79109141644fc3dd867702a2015c19181b91f6205ac31385bc80af001c00c838f221227dc093800f2b8a1eec02b816b0c720d3c38e88111361015e007801913ee001c09395c500ae20446438cb318ee32e410b8cbe80af0e3c88495c50f761c4431c802080330064007800300ae0934884840d01d21ea41c88005133e0bfc15c821f061e0d6c7b58409235a079c9a1405780ae003c3dd801929f61c743ef80ed0f92468c31c855300b2017c15a8071074606dc072808d00a901c602b800f0f760064a7d871d0fbe03b4aea86392346000c1d383931d3201c44f5913e80e30abc82184670fc63e2c3a8405f80ae016400787bb003253ec38e87df01da57548d1800307560e9409c81330f521e9c1c8810b29be044a02cc057001e1eec00c94fb0e3a1f7c30786390fd9015e00180070032016411a805700fe32cc120833300bd015e02b805904a2003c09e89a50c1e0e54055960e80af016402b8235000e00641208003066632cc3d8800f000e0b442fc86ed044e09d202cc0570032003c003800307563ecc0938333167e083a02bc7bb001e18e400c800700ae094438e8059027a01c491f93350c4e51643a087671d76369a038c1271a4608d42298811044e17dc871832d03ee240412140598c160e9caf983931d45015e007860b00061eec1d583a51f6604e4099839105fe3a8c07782d5126621fc49a845324ba41040e4404b8e3a18e200cc7bb0206012c098800f000600641269109081a1c547d987a9070e1e9c09381390d9a44fc0af835d0f92468c07286af0aa6114c00289990b7e255c10f8347060a0d6c1b48f51036e0b14070811b21663fa42de83f10e3e0f9422e805900ae01c41ee8e411a12343c7138d0480e31a1403888951fc6) (q (ReplayFast.packedGroup 6 0x640038003004600b488487a9000a007c0088315006644fa008c023005a442400f80050006003c3d38011000e03dc0238058803f000c00787a700220e4412680190f7648fc99a8627007648ec92281e11f02031c0138f4905ae0b1a002c003001e00b488487a700220e4c1c887a9049a008c00380f700320e3409e8005008e084c4e48cbf1966018c17a80310f620cc4491858d115636242548c1518ee0aac25e80df0ab202dc1fc801f081e076a016c0070032003c00187bb008200b401c8315227e01ac1ce4039808200b4003804a805b000c0078019008200b40038333004603dc09f803913922d6c65f87a7141a00c41988cb30b1a1ec46c48c53126e248c25488f91156305463b80b31d1a32f2020c019001e001c001923f071a027438f8b5b066632cc03f807d0019008e0038019001e000c020802300c20c5489f83a700d717ec19840618082001c011840d0097000c0078019005a03dc19980588047103400c800f0006063491f9335248a3aec0f5817103ce008c1c980b708d61a5c35188fd0575008e00787bb0752092412880228083103400c800f000e000c1c6802d00820ccc07b8cb30f6224f44728cbf0d8232f43348b3b28ae10fca078c768083006400780030e8610dc0e693ab115a09441d540398032003c00387bb0aca04dc09f956313923242016c6d7270a48aca2c86310812032413293c70959009e99a81770c71008e25982a48033003ca2d8003000e00640078f79197e009c0118315227e00b465e8c872a86173442a8cb2805b003c0038743285a0552013c019004617e437640238006001c00c80f7008e32cc3d88937118e314c650806b1956447464a4019800e000c633800f0032008c532807f000e3e04202824100060ccc3cc8609124622ec643800d005a2d6c4e48c95059244fc9978027024e32fc0738ea32af100b60038c52804700640078f81080a001c001802300fe09041998923117600b46438c53194229a440885508047003c00c8f81080a000c003822906661e643048cb30f6232fc3608023087e2fbc09b813f13922d6c01c8387066609043eb8879001a314c164806b079100e60078c370f7632443d5824922690066001800f000e0064126840d024e00ec01c8fb318ce01041ee8c52808309046438811023d00e600c8003081a049c00380390082011e0f48a8f07c63342020c0f7190e01fc49188bb044e018201dc74326be4d8c3f282d3052900e600380190006003c3cc87bb201a32cc65f87150d8231dc22380f300472cec00640198006003c3cc87bb013a012c0038003001e02746298ca1029a2d6c63b8cb3197a0bb464a40118dae4e14915873907961a9a007c0030f76003c00880390116008c3088d63227e00ec1c796272212006201dc0110046000c00786110072022c6b1913f002e009ca7d87bb234640cc5f68df50c6216b4821821d019208548cf91a9012a056a011c7bb0046004401c838f1416202c12489f704a20c8c3d586650076049c11a910929f6022c00187c9234626a435782b3056a237c2df869d1042084c2de80790c2a0fc4020804700da18fc03d808711b901ee31f89ab11ba056468c406d8a620152023cd2d150a345c69b951712e1010610980470a62010431f88dd11ce23ac444808f0cfa26ac1fe808d082a2e6a020c213008e14c43b48041032205643e889131b7e458c5d540419932020c6c5403b80221f2c01c4023802200e43e591a3004637f41e88381024e16fc3e486af29f6022c00780030f76039401d8235049a094415982b508221cfc0a1909317da1c4c0c3856d0cca16f430a8041024201b40c8809e80db347c6678a8d1a66270469d40418e26084c8d185bf0f921abc02087e5218e1c2c27180478112104c1fc40418c2a1044109871f00aa14c402080d103220f12020c4110eba244c48d882d116a056447183fd193218fc0fe933324422a5201dc0110072468c3e5802301ca37f41c080030116084c3e4800f00761c6c4cc8093056e17f4a1880548077004401c87cb00460f44a7d80030f7600ec0cf873e8077004401c91a30f96008c1e882ff01ca37f41c080030116084ca7d800f0e26061c6fd804103b20ae419d817300a9008e00880030072022c8d182130f9253ec1d582b5004637d42d6881a80470eac12882490022103401c91a30f9653ec045800f00061eec38980b300f6008c01d88fd032e15b409287aa8073011c4fb880b04920e3c8848a0b001e1eec45189a9007247a47c9811502da01d4486806d0e56257a04fc97d1a6e346429f89aa811b36644d58dd880db1e6c03681f2808f003c02386110022000c3dd94fb23462dac07a903317da37d40468139026636342f982d50c9a3a8c8fb81c12352025627b8054811b000c008800f008e18448d180f5074e0e4c2f982d51d4606fa023c011234602342f98003002200e4a7d8df5011a468c00787bb0c9a02541bf873f1bfa011c3de409580060434008408d8022468ca7d800f00061eec30681a7274602540468137027e0e042c0809f07461fbc48681890896029cac081f2813f004400191a3012a023409f800f0c1a4e8c0d394fb074a0e440c4844b028d02560668f5d06750236392800e81132e5c146889a807300448d1800f0f7600e41a885f280431124694401b8f3646ca008c011071e442400780110f76) (ReplayFast.packedGroup 6 0x6e396841d1712108409d800f814e1f8429494890d49001e0be90af0e761f14494892f0ff652b43908a51000d003600d800100661844178800f0402081c38991f3001a3712007c001006605f45d9861105e2081c79f841b1712003c21f94bd00c610a4021400f800200cc103861105e23cfc20d8b89080205ac03c817d0cd22ecc100800f016e046c2148bb7114245dc04380af0e3e3624a7080a10fb201c42de856d0056018c3e28ba1013224a44978235073e23ec05e40998cd21f145d08929125e08d447d8099017b23d49da8aed04c21a3c61a40b780660004103861105e23cfc20d840117121f0c2fa80b719a61f8c8bb80af0a5248dc0e440b782fa1f3c000816b176602f2007c0b7000202bc05081af001e1e7c3d2811b00e23032007c17d0f9e00040b58bb302ae003c05ec73b2282487a05bc001036a02be8bb808703e500ce000841d0c221f0c03d85fb006648dc0b14099916a0b2c04c407f8c2201fc0df40a583e606d4a0e409b823622840389058810f074cab840818c22507c0e08135245d01fe6e0941c80e3054408e807080670ffc201803280f74ad41cd407188520d92019c6110066507a029c20704021c6c0528367298e434c16980df097e12ac05e864b285a5252019d3990381006e000801b0466014c315862d299a026c4ae894a80374d1c38980950c5618b401980c90136153491288250036013c26084588067257401987e480a74d1c105917505d625bc2a2805280d7082c04a862b0c5a030c949895d12ca026ca66403b965a06a45e6401180fa01fc91740018d8a00043e18031110d00060018db10001003638980332909000600691a10bca00348d080b9002200043d8803b0f7218348d2807700ce487c39790af0e2e25d4031c3b32a4900366d8800d00ce004401d838d243e010e1d995c68077019c008921f0f1a0ecc524868917a500e629f8644800f1ec43fc8159137608fc003401180da0042000c7c30062000200cc9f700720e3c4af40018d8a221c00c83b300020f8c05c80bf06ce4e3c5e64001800208d42f390448047476c832401987662922000c001007600043e1800510cd000600080230171000603580011b6201b40028011979a0f8c52440018bce0ecc002800106ce01c43e887d30f9e2f7ca018be680031b141d9800500021ebc008801900c601c43e887d30f121f3c3e28bdf126224ac3a188e300861f941ff8be480e300143ad8bd080c70014602875b0fa657242918be8803300643d795250f8a487c498892b0fa2238c0318043949e07e44c68070803330b4615883f0fa23082008c00500020dd400887392456006436b93850efe0ffc30a944d00f6010c59c8759166100460029525000a1f144948325088e0044598406b800a0bf200cc7110dae3e32000c003000202dc8c090ae8003000400180b88003000403583671f423f34210820508a200645008f7080d736c40354001800602e40028001001b02bc1c680cc8003000400280b705fa3e84857800d01020ecc3d7952517be1f14a5e8929125e23ec3fd83ff010e3dec5ee400d801a0bf2000c5e7000103361d985d317a900060008005016e0bf405f838d0e760ecc8578bd12962111c19240bf87663272057c3b30bbe2f4a000c5e7000100361d98a49215e2f445ee835f17a5000605b800508a61f0c36e82fd028a0004854913b1fa20e7c22489d4800302dc3e186dd015e17dc3139335247e25542018077017e000432f820d082e0ebc16182ff002a46aa000c0050fb63f34019800d000102fe91f830b017e53e401940c386e60d8444880de816f008c05b80b9877226e205bc375271e51ec8b540b3800a2e42055c22f133d02a600282f8814f562c8d7409f8fa21e7204eca0b105502569a3895081271b04369408f85522342046c66d0e6d01bea39806e810f29347e58be481070e2456640818f721c54806407fa0ba533203ec20b0c164db203dc25f06920b8a03cc51705c501c675b8c2680db0fb41ef8a5680231ebc5268fcb133a2f945ef83ff04cd000663a800114ce02445ac4001828a0774000400d801a00441f683eb07be0e5c5194011872e28ba006c01100da487c006878d18d20f4c52d406d8fa21e243c987cf2bca04bc550400d8f5e487c490800d0f161e340fa88ff230612bca8140118f5e57245ef921f0ff21f5c49b878f03ea244c43c88c71b622f4c5e88a49128e00445e6406b80ee3a5a031c3b31805008e001802280c300143dd880280b30614172404b810a020406180cf1d29011e4f185b4808319b4a47403b876e35f201cc005292500ce3a5874901bd00c60018026805b00143aa8298804f0014599802387720014567401f8e224aba00cc40121b100460c183c90dd23882007c7a7096500261dc8ad8800f1f443e98b62800b1eec0078005071e00241ce8a0b227e00141c78009000e4424002838f0f76003c1ce8a0b07b619b4579816c80131eec002800f071e001c505801106c61eac099813d001215bc884801f000a00640b5401f800a0e3c00787bb0816202a00cc7bb000a0e3c007890d005219dc50584dd0c722fd400f840b0031007e40580048033556438e81b10f3607ca008c007001e00141c787bb002237f41e891b50f5619b488483fa80231eec007800514160e3c003813f026e01c4648400793ee0016007945b001e)))) (q (q (ReplayFast.packedGroup 6 0x1143e48027008e27240508375192e1f2406d8027008e028401a8b5b008a0dd49c78c5301ae32f46598be319720fac35a812481431f2406d8027008e32cc5f183d7197e178c360808481232764475827c810b36c4629807f8fa60f7c3974047801a0bf2022c7c9017100f629c803c805331541d683b517a2001456840018052129400089c90052129409d8001004e02e47e680a3008e25148d4934f008a2364643807f0142381c2248cb280ff00a4252813b0002009c05c8fcd128a4d3c64385dd014648dc09f88d9235201148ec802f18ee11140488e071f7e2d6c08b8fa106ce0c4c5828659079a021413140478052129409d8001004e02e47e680a300fe02b408b8fa106ce081416082c3044213f4137824f01be1894236859d008e114c0a5407f8052129409d8001004e02e47e680a300fe045c7d083670f42081416082c3044213f413780df0f361894236859d25a62014977815080ff039c30484a5028232fc65986c102463dcc312807f0b3a32840a38cbc8247081420e81eb0245051e94b8c8682833f34210841b05820b0c1028341284e088406f879b20ca11b440240a18c122fb413585dd197a32fc0508cb2815b2d6c01780ad18ee024409f8141269e42ac0b4817b104238b20a0c13f269e17a485588211c8a05947aa413f91b243b209dc029094a00c2014c13b000600043e48be307622b8c01480e10275039e1ba88d481c3272474b40dd965a2f44a7f8d308003036c1d980a300022f6a014c0a301ba0014014800105f900a606e800501461f240178be3025203840a28811192a32e42fb846100523f0a070c0a30f9200bc06e800517c604a464a8cb90c0e038423080e71f8a1ad465940e78f9232e464a84610ba2028c30380dd000a038409d907901ce163409f915d100a32fc32c86b9024504fe06e813b1f9a2512073d01d02ca0584785925d20dd03763e480db017302e46838ae281b7000c09d402f94d20ecc1dc8a49000a289a014c4df01ce40c423a84732376037406d802902ae09e40e7802f02ca39842478e54826f2ae41d88b2c825704ac0948bd2814704ec09b860b129649c41059347066e04fc8ba81ef01be03ec0e089e70fc256a4051413f929649c49a3813702122e2209bd177026d04ee3e48026826f1f2409b413982ba395a09bc0270c5645d2013c02710cd04760a8811d06c9025e04b949480bb01742104135828a050c026880a809f013c9f78da88263169c7bf412f8f6e1caa092c389047e4d2416482fb11d20d1c940938d083504861a5823b0d860bea08fc51f205100be017811f1cd61a1c73f411f893a125c80a411b8afe116208ac015241d001e65f80071961044e38d8998822304f439240418e2a4d7c88c804081e71194079410f84c605741de4105817604143f3410d8b622912085c22304ba0014a1d40c9847e08ec5f1800515c50126024926504b1031e06480c7081104160f5835482071a5c8dd41018a82089207bc1e103c61f9a06cc0d901ed03f6852833701ef031c1c140f5861a0df2079c7e507961f8a078c0dd258103b62b980d901d902de05b8af081df1ec43d98b08816b20e405a833a81db04141c140eb81924c62074c7c720ee1f92073c47508e6032c21240e1814a11ca047c2a9160a023a012c02500260972068c0050dbd033e1a98e0a819b1edca5b40c38a624a8205fc1cb04fe0a2c1bd40bd83e2545205bc44915d501f644a88dd00f902be05b8e9302ca3f82053c0a7015d02de0b081751cd102be4f08e671d49029e148827f052e3af2052c1e5086902863608b5e8137045c32a832081330a4c1434087a9e251aa042c90d0995020611f82ee80ff1c4c06584bf0a8a13fa03ec5dd003714fc00d4043808637fa03dc5dd27b100ae224802a80f3111c3ab89d88087010c4784071a6e25062035c6670741018e3e9872e805711843e093d7240222e430a88f500561f8a029c23f0321010e45d85768067426c84e848506f5003e3d8800e80571c7c311401ba696129a006c003000f1b140008007001a49c41b380b8801b000400680330c1e1ee400380b906ce46849fc87df084242bc38a81f102fa17941d98bd1131a237447588a8801b001c05c800106ce08ac8698223010a1c6c9c78f1b1f4210840298bfc800f001c00680010172252c7e6807d03ce082cad48010801b46842f28007000200cc30787b9001a3f5c1d98bd11d4201dc05c872d0916571c223801a801b42bc00380332342000478d871d001a07c42f2802a807703fc6e2402ba342001c1d98bd1131a23746d8803a801b000405c872d000e00cc30791a126561074210807b08022e241a3802b001a1cec02185e50f89010e49787fb13020ecc5e840338766285a007c93d2ace0642006c4210cda003a003c001001a4c4c003806b0171006e3e2892911d652f4340954917bd001e00687b90002203c03b84270002001c100800d0f72203c05c872d00ee10642008b890066033400d40338f72026a00dc001001a1ee440780b90e5a01dc5c48401000e10640be801b19a600cc21f8043297900ce3f1852922ee021c05780a501421e944e1826d0d59006e0be873b297a10fc00086110f8602bc0da85f90b31001e000800d0f72203c05c872d083201dc78d8611083a108419b8b89080601ec1a3808109ee01fc00d802b019a001a015c56507d1) (q (ReplayFast.packedGroup 6 0xb42df8009000a02a429f80190036297c038896715e22b943d88c31145204f40888553039d01c629f85bf000a258c56d8acd0f621f4c61883dd144e582c0888028803714fc02280710036129c46e816f116a15ec56940718a7e225444b88e10dde2bac9b98af0808b2b4c2248ada803300b401887c9009e00140048003015214fc02f801f01661abc2df87bb00320d1c635837d01b2075c186824b04a605243b186150fc60cec348838f14be0cfa00cc009003e00c43e48003002e02cc02f802d000a02a429f80ab0d5e16fc00c8069076a05840ae8c3f18be1ec46188a59008a04f403982851c9d0116038804480e700c400f85eb005a1f2429f80030166005c00480b500e50066018804f0006017c00f87c90166029c0168005001202a429f80170b7e1eec1c78a5f13ee17cc890812700320c1c2a9872b026a04642de86150c7e237445a83b5008a4cf462d40ab8156027202fc05f006102ce00291e325160eaa055c00527a631ac0768e7702ea3f9a054cae1076a319204ec09d050a0a2c737409d9cd60a747fa40739dc60594804406186fa022418381cb15c24bc41a68ab880bf00143e480f30152202a016c02d00063172016c3b50059013e01887c900120342016c00515b1007e8d1803080331eec1ce84290d2e04343f14009816600c4904800501d200c43e491a30006013ca2c801700121db409f87e313ee202c04e85a500c1005e01891a3020a03944fb400980323d0c0188003009e005c298801f2baa468ca2c80090f9200b42299209000a017c02a8073012e261c053409788a6033a02fc0f7042a03e47208028809f006401680090fda00c2004c0191e8600c43e4802d08a6005c298920923461eec045860b16d647ec00481250fc5006601892092346000c0028019012e013c074815900621f2400c80972346000c09f805f0b1a052a02fc0170a62007c01887c90032025c21f805f0d5e000c00290250156029c5848b3b1615013e0188019012e468c00185ed0bd6114c38b804e803300c490487c9234603fc1c7801916d62284039401981fe00c44d489f700be005c29891a30006006498d80c7006200140d3804481ff005c29880312346000c0ab80fe803300c400b85312346000c2f685eb003204c20abc0312412468c0018b6b114216bc23885ed0bd6055a02fc03123464824001857100be2dac45085af08e217b40abcdfd09dd017e01891a30006017c04b8157011605665b4837f088502ae00b85310062000c3e48097027e007c22980050f7601448908e03015613d2027d2ef08a600c402791a282af15c4018805f08a61c5c97780972346000c027c04f02970414277413f8eda1f9419b89a080bf017c0189209002e14c42b880030262006404583b5000a2b6c56e814b15a904c601891a3101603fe082805505aa084a02fc0050062482400b853101d215c4001805f042600641fc80bf0535017e0458c5f18c2052c62c4019800a00c490480170a6203a43e491a30006084c2f983f928b20a6c183876d0fca3fa4852838f0032027402f40eb8eea111c2228c7e817702ec76e828b215902ee142896c802f005c01887c90ed61f8c8d1864d0fca07bc001800524fe44cc05d80ff012e26840758f430702206a07fc0170062468c3e4876b0fc602ec002913300061f940f7927f0f76206c07f8e0b089201142c592f481ff317c1da8ada802f00c490491a30006001407f8017208602ec09886270bd602cc0328055008a3bf410984451e861dd2098c0b30062468c07f9209002e410c05d8003018e04963278054818f17cc016821300a9005e01887c90fc61d949a080ff2412468c0018017071e27dc4d4895700e620840598055036e195410940738f7604c45b54017800a00c490487e701fe000c063833b01ee07ac00b87cb0249005e0188003241203fc3e487e3000a03a43f380c7067603dc0f5813f2682468c3dd80730be6015434e94310262005c0e78e0b21260e8c6c381d706a504fe0188005011604960398b6b00a903fe0188003027e1f9c04b833b01ee07ac07f81a70c6e114a04bc7bb071e202c689926b012d03fe01887c9027e1f8c3b292091126468c3dd80ff08a64bbc2f9804f27d6049209fc031234600149d780bb01fe114c9778717009e073a07fc031234600149d7858d039d00360068cab1366516c0ab8ca51952199c358946b11d24a0407f8b511f420d9c1f891a31a1a16fc62483a1181604a41628a6121a631b40b7813e81ff0034655945b194a055c654946b11e2226447488f90d62199c4d991a31a1a16fc62483290742329c0948a610e5a236c6e28c6d01fe111c0a08c8a82af0034a7d8caa80bb06ec0d887df061e0a3c02e40538cce014a0aac5c90e5d05362f185dd18f9052e2e1802a823710bc08d40798d6a01e20a3c5e315ed0196032832a82831ae459a413f8d822d92010c6c9004104ee07891e080f731f4224807a824b44841d4400b9f82002c7ca40c995ea03245e740ad815a2d6a091c529217d039e7af8bde808f1f0c023802681b7397c2cf8e4681af08e45658ab9047e2b6a064c3b5162502b60648cb2806b009c01a80ac8173009c056c0030171028e19489110c0500d60028be2801341e4b1d818a8003000401a80090f9232aa004c3b3001200145ec40a195c200145f0404598ae0ed4569403581b6) (ReplayFast.packedGroup 6 0x436d91a30d06002400b8f3f005e004c01191db08be143a009c00100620ad48d5803f002a004c8639261021e31bc5a48c6d007a0202018c099073e057401881d502a500be010800123460024357812710e214544a280e51c8231bc5a4823f0035005e3968421002e0adc02a881b0b1a114a008c94b08060042010c68300120ecc00086dd0042009c4e4916a80431a0c00086dd00120ecc65986670d5e32ac2f18033005e00840b7812d0e52321c9898c76804302e434180010dba009c1ba8cb30cce1abc0108719133208d46e883a118a500ce00483b30172009c00086dd06ea066c094802128ee240c38c81e11bba47544cc821113e2091c0838317230e0742010ccb3004e000435780ad07424e3c629400f801e1e540434009800a2b2c004802117b90026a2d800880430014565800100422f6400486db2346022c0508bdb0bde2f540498bd2804300240108a49000a2b2c00086af0db602845ed801d0a7e199c46e88e111d64dcc3fd945717a638040738bd08043001456580010042009c36c8bdd17b6468c2df803317b217b42f78bd500562f4a019c021004e00043578bcf000a2b2c36d80a10db22f745ed91a30b7e07fc29f803317a2033406a8b2c8067051c0d989d88043001456580010d5e002436d86d901422f745ed872d234616fc3db8021296e2cf45e8809117b100864c48427080634345e68dc5234616fc596802117a22764475827d00222f62010c8db17be028c5ec80198c560252004c0470069001613d80c9000a50bc02d8420800b0ec413d80c9000a00241058bd90172468c2df80010d5e01a400c85f30c1e00cc0108bd117b61c1422386691b3e2f7c1908136804309ec06480050012082c05c87b707621cac5e68bdb076209ec05c88db17be1edc6c394b717c2048409b401980d20ec413d80c9000a00241058bd90172468c2df85eb17a62f6c01980208013032400280b923460ec44c487b70842107400c881b20e217ac004401981721edc0648005084200640008039179604240648421083a0cdc1d88989023e1f8a01cc069083a4ad41d891a3277e00cc5ec85ed0bde45d44f394c1261e36a402a40338a7e14e45f08d8717a1006607d805c80130cdc40d8c3d03d616a42d781bf037a054419a87dd0c2201bc07d91eb017e45dc06f4005876202e406491a314920014004881b00d200cc2f585ed00322f640fc8e4a806741c420e4009800a00041d880b9234601a402491d517b200242f58019006652bc5f0853f1cb500ce05c80c9234600141d8800100d201248ea80090bd600646ee86d504ee0114727836f050a394a004c06900020ec405c80c903be2f5401c80330daa0dbc0048bdd08ea027423081388093292435785bf0bda17bc32781df17aa2f4c00c89a701b622e444b8dcf0945011603483b1149204dc1f780050172468c02285ed0bde193c32c81df17aa2f4c00c89a71c9e036c45e827f1cae20cc72687f1017a037402881f2808b01a400280b92346475401c85eb0032393c13f82571c9900e60348001076202e40ef8bd500661b545ee80d704ae118423a8eac80670ec45ec94af01a62f82002c0010172468c08a81450b1a162c02287cb0bde00cc6ee91d504aa09c400280a7017e1ddc0584033828a162c05c85ef1bba475408a827104b6530c4b585530bd600142c69257017e02e40a285eb0b1617bc8ea80050b1a495c83a896b2986038c2a9825b0062019477e803900650116022928b0bd641e42f7858b0b1a07944b594c30aa60154987957b0fc501162f590792516045412a80d7015d00e607b92c480672c4c11a85eb2516162c2c681e50bde00cc190841b084207846ee91d5042227c4002810710ba25ac50380e315a2131c1794033962617ac2f7858b0b1a4a2c20d842103c247544388211000a041c0448a0705ee04da018c03306f61244231402d87d6014a00fc7c115b900762f1803880372f44637806b188100660958a5d025a292200bcc3d1042054482e81bc80131f1ca2a841a800b029423740038062005c8d1801b003e01341d18045000600644af865502160c244ab4003808a282c451802d0036007c1d180310f76005c04581a702020014945800300be2da43e480090266007403a90670dbe3e042288209012e03ac05d40458036007c01887bb002e022c0d381010006468c00282d50032182c0998ea30092070200cc01b003e013400b8031000a4a2c0458b69034e1f248d180090f7637f4849814325de1b7c00c869100aa19343f1402d8036007c1d18031002e000c8d18009000a1eec1be80d901ea0c0c58387df12be191c19d401f802e00c4002801b2516000c04581a70f920024405801f1f02012c016813b01e2036407e87e502060ce44e58453026100b600b8031003e3e0400191a310160b54002801b2516017c0458b69034e029c04b401f8006202c002801b2516017c004837d014e4d6400b8009000a00c43e486df08a2069c0778ae10006468c16a801b2516017c0458b690d5e16fc3dd8af31d46007c1e88dfd1592016400c808d2916382c0308ce9144a1c7c06180b6803f005c002803100364a2c0d3808b16d2000c8d182d5012e182458381c109ee0114705401b875600c400b8003234627dc16a808b16d21f248f1881a80331a5c98787e2802f007c01887c9009e02cc00180170d5e))) (q (ReplayFast.packedGroup 5 0x323463f87c108c2269c2af88b3117e168c0b0882f1931002e1d68013234616fc04581290d0600043578667003a31e462183a1046a08fc5a58fa106ce045c8388b6b13321964327800b0e3614ec634401d889218eca85401980420044007800900021abc00c86db003a31f46518667089218ec03d401d829a0fb43da81f900ce52946288c851382327a00cc00f0022066c002814e801f00241d68021001e36c4009c1a70116000457a8c5918ae1b6c632809318bd003e004801107da04a40cd8021075a1ed400086af1b622bd4acd82130db607e46328c5f0bc614fc00e800f11ba486411f93731c2e2d1c62b90b90aa5004600480210022004c00c80050192258c68640199b62006200dcca9192601e463a401980021b6c1d686af2b3629646328c5f0032316409787cb18aa258462b401980f204bc0144013802200843db8009075a000404580130db6006452c8c6518be316440785d118aa111c4ec8d95028100666d88010802700843db86830002001400c401180421edc34180090002001400980110033032451392710c161f7c3b986de80230eb400d89b718be298c59e872d002200646e2401b80020eb436d80150116006c62c81a70126315a00dc0010db6005404591a30b7e17bc5b4801b025a112460c80428037000452e8b3d24e2082c5a582b7056608fc05740158116468c6588c930b7e17bc0158c84802700843db80090f6a00043578005234616fc00980c912c6289c5668ad90fa60f7c2138015296e187456880cb00362b843fc827c8037100c1b787190b81005600487d300021abc0028137005a2b6a009c021234616fc00487b500021abc36d801314ae01b4530806314cd004e01080010db6468c2df8009075a1ed435780132b3630fc03f8c648027008400086db234616fc3db800900263e841b38117296e10040f885530046006c15a91ab246e0c4c00a8b0505cd008e3da899b252a26cc4d189931846271200dc68300421edc8d194b7002e3e8420181170e5a1874091801b013205740a981df0076047200dc0210002045c34187b7234652dc00b812300460d9c04495d30d5e049c07281b51c82023c503801b006e072a011c16f00ca41d404c4017822e0d9c8ab845f0732005c49f890680270084396800123461edc341800900ee109c6e284032ba6048c8bb80130c221f7c0118421056e00941cc80c109ee0712012c055104200c2011c0770e5a37148bb802310e20fcc0f9402380ee109c3968dc522ee048c201802303e648dc018402380ee3cfc30887df08be13dc00b80250189005e15c850f002a046c9144013804201dc213872d1b8a45dc09195d30806) (q (ReplayFast.packedGroup 4 0x112403e400d8016001c00483ad001e468c00086af000a022c2f7800d00221b6c36c8c8f196e32b433f8aa9196a08fc04d8b548023001400580070002468c2f7800d01161abc56e8ad52412157c5708adb243a2aa456f80d70e860102007c00115ea1b64630400d95a61b646404007801600241d98cb9001a00241d980b90002002c65c80270dae001c3da86af1956178c042400d804e038405c400b80120eb4010800b034e003c00887b50002005436d800d2b3630fc02b8c64801b000401080150db6002400581a7001e00441f687b5234616fc0068c4918a207e429f80672431003601080010012468c2df800b0f96005436d8013034e003c00883ed02521edc34187b50d5e1f4c1c4800d0aa6006c043872f16d60a845c98c6d002e14ec223912c801b005400980090042002c0d386830032003411a82a106ce044a00cc00b0c1a008400491a30b7e000400a86db002600441f681290f6e1abc0fc91a50cce1f4c3da94a5114a0e8200ac0130cce0024010800b034e003c3da800501062b643e58ad5013e2b5a009c0090042002c0d3800f00221ed4000800515b61b6c6588ca300ae312a005c00f0022066c0108683001200140a280190116002c5668ad315aa007c4d3855f11661fd43338ada8017000436d8015234616fc045800b1896) (ReplayFast.packedGroup 2 0x1800700120eb4005800f000a004c0008db1159900060028013000e002400580010d5e2b749048ae1001a2b6456d801115a61f2c56a87b50029004e00380090016003400087b50d5e1b6c36c8cb7195a32940088c810f96323c0098c4d002b1f4c1ef81548027001c0058009075a36c40074011a6e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41649 : (runProg 6 (evenMask 217) (s41649,get4 s41649 0) p41649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h36 h46 h54 h64 h76 h91 h94 h100 h109 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41649 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7232,(R u1 Z5 1)⟩,⟨Z787,(R Z4642 u109 109),Z787,Z787⟩,⟨(R u127 Z1588 127),Z5363,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2318 u46 46),Z6031,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3611,Z7495,(R u71 (R u65 Z221 65) 71)⟩,⟨Z973,Z4982,Z973,Z973⟩,⟨(R u36 Z1823 36),(R (R Z5468 u27 27) u91 91),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2586 u54 54),Z6764,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z366 71),Z3808,Z7707,(R u71 Z366 71)⟩,⟨(R Z1102 u54 54),Z5144,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1975,Z5582,Z1975,Z1975⟩,⟨Z2758,Z6860,Z2758,Z2758⟩⟩,⟨⟨Z602,Z4201,Z602,Z602⟩,⟨Z1232,Z5244,Z1232,Z1232⟩,⟨Z2166,(R (R Z5762 u109 109) u114 114),Z2166,Z2166⟩,⟨(R Z2930 u128 128),Z6988,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,Z7278,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4722,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5390 u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2426 u63 63),Z6426,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z291,Z3670,Z7544,Z291⟩,⟨Z989,(R Z5032 u109 109),Z989,Z989⟩,⟨(R u36 Z1839 36),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2655,Z6790,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z430 65),Z3839,Z7782,(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),(R Z5180 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z5615,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,Z6876,Z2826,Z2826⟩⟩,⟨⟨Z657,(R (R Z4326 u27 27) u91 91),Z657,Z657⟩,⟨Z1313,Z5274,Z1313,Z1313⟩,⟨Z2210,Z5784,Z2210,Z2210⟩,⟨(R u121 Z2952 121),Z7062,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z7367,(R u65 Z63 65)⟩,⟨Z885,Z4932,Z885,Z885⟩,⟨(R u36 Z1715 36),(R (R Z5420 u27 27) u91 91),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6725,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3718,Z7613,(R u7 Z317 7)⟩,⟨(R Z1021 u92 92),(R Z5065 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1903,Z5510,Z1903,Z1903⟩,⟨(R u36 Z2678 36),Z6811,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R Z487 u76 76),Z3878,Z7821,(R Z487 u76 76)⟩,⟨(R u71 Z1172 71),Z5205,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2049 36),(R Z5639 u114 114),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2860 127),Z6896,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4356 u27 27) u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1461,(R Z5300 u114 114),Z1461,Z1461⟩,⟨Z2243,(R Z5821 u109 109),Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z7153,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,Z7455,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R (R Z4959 u27 27) u91 91),Z917,Z917⟩,⟨(R u36 Z1773 36),(R (R Z5438 u27 27) u91 91),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2505 u128 128),Z6746,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z334,Z3761,Z7662,Z334⟩,⟨Z1072,(R (R Z5099 u27 27) u91 91),Z1072,Z1072⟩,⟨Z1951,Z5547,Z1951,Z1951⟩,⟨(R (R Z2716 u100 100) u114 114),Z6833,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z4130 u27 27) u91 91),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1213,Z5225,Z1213,Z1213⟩,⟨(R u57 Z2089 57),(R (R Z5726 u109 109) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6934,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4460,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1509 62),(R (R Z5324 u27 27) u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u36 Z2259 36),Z5848,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3257 127),Z7188,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7243,(R u1 Z15 1)⟩,⟨Z799,(R Z4674 u114 114),Z799,Z799⟩,⟨(R Z1600 u91 91),Z5369,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2388 126),Z6146,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z247,Z3619,Z7506,Z247⟩,⟨Z977,Z4986,Z977,Z977⟩,⟨(R u36 Z1827 36),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2623,Z6768,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z370 71),Z3822,Z7713,(R u71 Z370 71)⟩,⟨Z1109,(R Z5151 u114 114),Z1109,Z1109⟩,⟨(R u7 Z1984 7),Z5601,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2767 u125 125),Z6864,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z625,(R (R Z4256 u27 27) u91 91),Z625,Z625⟩,⟨(R u57 Z1242 57),Z5261,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2173,(R Z5766 u109 109),Z2173,Z2173⟩,⟨(R u57 Z2938 57),Z7029,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3449,Z7286,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4908,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R Z5395 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6695,Z2434,Z2434⟩⟩,⟨⟨Z295,Z3675,Z7562,Z295⟩,⟨Z1000,Z5038,Z1000,Z1000⟩,⟨Z1871,(R (R Z5491 u27 27) u91 91),Z1871,Z1871⟩,⟨(R Z2663 u123 123),Z6795,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u12 Z452 12),Z3859,Z7792,(R u12 Z452 12)⟩,⟨(R u7 Z1143 7),Z5188,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z5621,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z6883,Z2848,Z2848⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4334 u27 27) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1339 u94 94),(R Z5279 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2219,(R Z5794 u109 109),Z2219,Z2219⟩,⟨(R u121 Z2963 121),Z7074,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,Z7381,(R u65 Z67 65)⟩,⟨Z892,(R (R Z4937 u27 27) u91 91),Z892,Z892⟩,⟨(R u36 Z1726 36),(R (R Z5424 u27 27) u91 91),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2482,Z6732,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z321 71),Z3735,Z7621,(R u71 Z321 71)⟩,⟨Z1032,Z5069,Z1032,Z1032⟩,⟨(R Z1921 u109 109),Z5514,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u36 Z2682 36),Z6815,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z3915 u27 27) u91 91),Z7828,(R Z492 u76 76)⟩,⟨Z1194,(R (R Z5211 u27 27) u91 91),Z1194,Z1194⟩,⟨Z2064,Z5647,Z2064,Z2064⟩,⟨(R u127 Z2865 127),Z6900,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4364 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1472,Z5308,Z1472,Z1472⟩,⟨(R u36 Z2247 36),(R (R Z5826 u109 109) u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z7159,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3568,Z7466,(R u36 (R u12 Z161 12) 36)⟩,⟨(R Z942 u27 27),(R (R Z4964 u27 27) u91 91),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1803,(R (R Z5454 u27 27) u91 91),Z1803,Z1803⟩,⟨(R u57 Z2512 57),Z6750,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3775,Z7668,(R u7 Z338 7)⟩,⟨Z1076,Z5116,Z1076,Z1076⟩,⟨Z1960,(R Z5562 u109 109),Z1960,Z1960⟩,⟨Z2735,Z6837,Z2735,Z2735⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4148,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1220,Z5230,Z1220,Z1220⟩,⟨(R u121 Z2119 121),Z5736,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2908,Z6939,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z746 71),Z4516,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1516 62),Z5333,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2269,(R Z5857 u114 114),Z2269,Z2269⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7198,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7265,(R u65 Z20 65)⟩,⟨(R Z806 u76 76),(R Z4686 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1614,(R Z5376 u114 114),Z1614,Z1614⟩,⟨(R u126 Z2394 126),Z6270,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z267,Z3649,Z7516,Z267⟩,⟨(R u28 Z981 28),Z5005,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1831 36),(R (R Z5477 u27 27) u91 91),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2640,Z6777,Z2640,Z2640⟩⟩,⟨⟨(R u1 Z398 1),Z3826,Z7720,(R u1 Z398 1)⟩,⟨Z1121,Z5163,Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2800 126),Z6868,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z646,(R Z4282 u109 109),Z646,Z646⟩,⟨(R u121 Z1270 121),Z5265,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2183,Z5771,Z2183,Z2183⟩,⟨(R u57 Z2942 57),Z7046,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,Z7299,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R Z4922 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5405 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2446 127),Z6716,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3696,Z7584,(R u7 Z304 7)⟩,⟨Z1008,(R Z5045 u114 114),Z1008,Z1008⟩,⟨Z1885,(R (R (R Z5496 u27 27) u91 91) u114 114),Z1885,Z1885⟩,⟨Z2667,Z6801,Z2667,Z2667⟩⟩,⟨⟨Z465,Z3863,Z7801,Z465⟩,⟨(R u7 Z1149 7),Z5197,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5628 u109 109),Z2030,Z2030⟩,⟨Z2852,Z6887,Z2852,Z2852⟩⟩,⟨⟨Z683,(R (R Z4342 u27 27) u91 91),Z683,Z683⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5289 u109 109),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2226,(R Z5803 u114 114),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7101,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7386,(R u65 Z71 65)⟩,⟨Z904,Z4947,Z904,Z904⟩,⟨Z1756,(R (R Z5428 u27 27) u91 91),Z1756,Z1756⟩,⟨Z2489,Z6736,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z326 71),Z3741,Z7635,(R u71 Z326 71)⟩,⟨Z1049,(R (R Z5091 u27 27) u91 91),Z1049,Z1049⟩,⟨Z1925,Z5519,Z1925,Z1925⟩,⟨(R u36 Z2686 36),Z6821,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4064 u27 27) u91 91),Z7844,(R (R Z540 u76 76) u91 91)⟩,⟨Z1201,(R (R Z5215 u27 27) u91 91),Z1201,Z1201⟩,⟨Z2076,Z5710,Z2076,Z2076⟩,⟨Z2874,Z6911,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z716 7),Z4414,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R (R Z5316 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z5833 u109 109),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7168,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3589,Z7472,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z964 u91 91),Z4970,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1814 u100 100),(R (R Z5459 u27 27) u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2548 121),Z6756,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3782,Z7675,(R u7 Z342 7)⟩,⟨Z1081,(R Z5121 u114 114),Z1081,Z1081⟩,⟨Z1965,Z5568,Z1965,Z1965⟩,⟨(R Z2744 u54 54),Z6850,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4168 u114 114),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1224,Z5236,Z1224,Z1224⟩,⟨Z2136,(R Z5741 u114 114),Z2136,Z2136⟩,⟨Z2916,Z6954,Z2916,Z2916⟩⟩,⟨⟨Z758,Z4546,Z758,Z758⟩,⟨Z1553,Z5342,Z1553,Z1553⟩,⟨(R Z2289 u100 100),Z5866,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3325,Z7209,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,Z7270,(R u65 Z25 65)⟩,⟨Z811,Z4699,Z811,Z811⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5382 u109 109),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2405,Z6333,Z2405,Z2405⟩⟩,⟨⟨Z287,Z3658,Z7533,Z287⟩,⟨(R u28 Z985 28),Z5018,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1835 36),(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2646,Z6786,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3830,Z7770,(R u65 Z422 65)⟩,⟨(R Z1127 u94 94),Z5175,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5611 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2813 126),Z6872,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z651 u109 109),Z4306,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1282 u91 91),Z5270,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2188,(R Z5776 u114 114),Z2188,Z2188⟩,⟨(R u57 Z2946 57),Z7053,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7326,(R u1 Z42 1)⟩,⟨Z875,Z4927,Z875,Z875⟩,⟨(R u65 Z1703 65),Z5412,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6720,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z312 7),Z3712,Z7606,(R u7 Z312 7)⟩,⟨(R Z1017 u92 92),(R (R Z5058 u27 27) u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1895,(R (R Z5501 u27 27) u91 91),Z1895,Z1895⟩,⟨(R u36 Z2672 36),Z6805,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z483,Z3874,Z7810,Z483⟩,⟨(R u71 Z1165 71),Z5201,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2041 36),Z5634,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2856 127),Z6892,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z693,(R (R Z4350 u27 27) u91 91),Z693,Z693⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5295,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R Z2239 u123 123),(R (R Z5817 u109 109) u114 114),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7145,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3545,Z7405,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u114 114),(R (R Z4953 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5434 u27 27) u91 91),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2498,Z6742,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z330 71),Z3757,Z7654,(R u71 Z330 71)⟩,⟨Z1060,(R (R Z5095 u27 27) u91 91),Z1060,Z1060⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5543 u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2701,Z6827,Z2701,Z2701⟩⟩,⟨⟨(R u12 Z547 12),Z4112,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1207,(R (R Z5219 u27 27) u91 91),Z1207,Z1207⟩,⟨(R Z2081 u100 100),Z5714,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2888,Z6923,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z723 7),Z4441,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5320 u27 27) u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2255 12),(R Z5840 u114 114),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 Z3204 126),Z7180,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3596,Z7479,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),Z4976,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u36 Z1819 36),(R (R Z5464 u27 27) u91 91),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2576,Z6760,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z362 71),Z3801,Z7683,(R u71 Z362 71)⟩,⟨Z1093,Z5139,Z1093,Z1093⟩,⟨Z1971,(R Z5575 u114 114),Z1971,Z1971⟩,⟨Z2751,Z6856,Z2751,Z2751⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4182,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1228,Z5240,Z1228,Z1228⟩,⟨(R Z2161 u46 46),Z5750,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2925 u128 128),Z6976,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u12 Z771 12),Z4582,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5347,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6001,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3331,Z7221,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7233,(R u1 Z6 1)⟩,⟨Z788,(R Z4644 u109 109),Z788,Z788⟩,⟨(R u127 Z1589 127),(R Z5365 u109 109),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2319 u46 46),Z6041,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3613,Z7496,(R u71 (R u65 Z231 65) 71)⟩,⟨Z974,(R Z4983 u109 109),Z974,Z974⟩,⟨(R u36 Z1824 36),(R (R Z5469 u27 27) u91 91),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2613,Z6765,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z367 71),Z3809,Z7708,(R u71 Z367 71)⟩,⟨Z1103,Z5145,Z1103,Z1103⟩,⟨Z1976,Z5584,Z1976,Z1976⟩,⟨Z2761,Z6861,Z2761,Z2761⟩⟩,⟨⟨Z609,Z4235,Z609,Z609⟩,⟨Z1233,Z5245,Z1233,Z1233⟩,⟨Z2167,(R Z5763 u109 109),Z2167,Z2167⟩,⟨(R u57 Z2935 57),Z6990,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,Z7279,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4724,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R Z5391 u109 109) u114 114),Z1659,Z1659⟩,⟨(R Z2427 u63 63),Z6470,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z292,Z3671,Z7547,Z292⟩,⟨(R u28 Z990 28),(R Z5033 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1842 36),(R (R (R Z5488 u27 27) u91 91) u114 114),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2658,Z6791,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z3840,Z7783,(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),(R Z5181 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5617 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2829,Z6877,Z2829,Z2829⟩⟩,⟨⟨Z663,(R (R Z4328 u27 27) u91 91),Z663,Z663⟩,⟨Z1322,Z5275,Z1322,Z1322⟩,⟨Z2213,Z5786,Z2213,Z2213⟩,⟨(R u121 Z2953 121),Z7063,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z7371,(R u65 Z64 65)⟩,⟨Z887,Z4933,Z887,Z887⟩,⟨Z1720,(R (R Z5421 u27 27) u91 91),Z1720,Z1720⟩,⟨(R (R Z2478 u46 46) u64 64),Z6726,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3721,Z7618,(R u71 Z318 71)⟩,⟨(R Z1022 u92 92),Z5066,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1909,Z5511,Z1909,Z1909⟩,⟨Z2679,Z6812,Z2679,Z2679⟩⟩,⟨⟨(R Z488 u76 76),Z3879,Z7822,(R Z488 u76 76)⟩,⟨(R u71 Z1174 71),Z5206,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,(R Z5640 u114 114),Z2054,Z2054⟩,⟨(R u127 Z2862 127),Z6897,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4358 u27 27) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1469,(R Z5301 u114 114),Z1469,Z1469⟩,⟨(R u36 Z2244 36),(R (R Z5823 u109 109) u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3071,Z7154,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3551,Z7461,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u27 27),(R (R (R Z4960 u27 27) u91 91) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1776,(R (R Z5439 u27 27) u91 91),Z1776,Z1776⟩,⟨(R Z2506 u128 128),Z6747,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z3762,Z7663,(R u7 Z335 7)⟩,⟨Z1073,(R (R Z5100 u27 27) u91 91),Z1073,Z1073⟩,⟨Z1952,Z5548,Z1952,Z1952⟩,⟨(R Z2717 u100 100),Z6834,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4132 u27 27) u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1215,(R Z5227 u109 109),Z1215,Z1215⟩,⟨(R u57 Z2095 57),(R Z5728 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6935,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4462,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 Z1510 62),(R (R Z5325 u27 27) u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z5850,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7194,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,Z7247,(R u1 Z17 1)⟩,⟨Z800,(R Z4675 u114 114),Z800,Z800⟩,⟨Z1606,Z5371,Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6210,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z261,Z3620,Z7507,Z261⟩,⟨(R u28 Z978 28),Z4987,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1828 36),(R (R Z5474 u27 27) u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2632,Z6771,Z2632,Z2632⟩⟩,⟨⟨Z386,Z3823,Z7716,Z386⟩,⟨Z1114,Z5153,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5602 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2769 u125 125),Z6865,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z626,Z4262,Z626,Z626⟩,⟨(R u57 Z1253 57),(R Z5262 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2175,(R Z5768 u114 114),Z2175,Z2175⟩,⟨(R u57 Z2939 57),Z7037,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,Z7288,(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4914,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z5398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2435 127),Z6713,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z296,Z3677,Z7572,Z296⟩,⟨Z1002,Z5040,Z1002,Z1002⟩,⟨Z1873,(R (R Z5492 u27 27) u91 91),Z1873,Z1873⟩,⟨(R Z2664 u123 123),Z6798,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u12 Z453 12),Z3860,Z7796,(R u12 Z453 12)⟩,⟨(R u7 Z1145 7),Z5190,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z5623,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2849 u63 63),Z6884,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4336 u27 27) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5285 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2220,Z5798,Z2220,Z2220⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7075,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7383,(R u65 Z68 65)⟩,⟨Z895,Z4938,Z895,Z895⟩,⟨(R u36 Z1728 36),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2484,Z6733,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z322 71),Z3737,Z7623,(R u71 Z322 71)⟩,⟨Z1044,(R (R Z5073 u27 27) u91 91),Z1044,Z1044⟩,⟨(R Z1922 u109 109),(R Z5515 u114 114),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u36 Z2683 36),Z6816,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u12 Z497 12),Z3955,Z7830,(R u12 Z497 12)⟩,⟨Z1195,(R (R Z5212 u27 27) u91 91),Z1195,Z1195⟩,⟨Z2070,Z5648,Z2070,Z2070⟩,⟨(R u127 Z2866 127),Z6901,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4403,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1473,Z5310,Z1473,Z1473⟩,⟨Z2248,(R Z5828 u109 109),Z2248,Z2248⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7160,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3581,Z7468,(R Z188 u76 76)⟩,⟨(R Z943 u27 27),Z4966,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1805,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1805,Z1805⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3776,Z7672,(R u7 Z339 7)⟩,⟨Z1077,Z5117,Z1077,Z1077⟩,⟨Z1961,(R Z5563 u109 109),Z1961,Z1961⟩,⟨(R Z2740 u54 54),Z6838,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u12 Z557 12),Z4150,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1221,Z5231,Z1221,Z1221⟩,⟨(R u121 Z2123 121),(R Z5738 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z6940,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z748 71),(R Z4530 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1518 62),Z5335,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2271,(R Z5858 u114 114),Z2271,Z2271⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7199,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7266,(R u65 Z21 65)⟩,⟨(R Z807 u76 76),(R Z4688 u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u28 Z1623 28),Z5378,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2396 u109 109),Z6281,(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨Z268,Z3651,Z7517,Z268⟩,⟨Z982,Z5009,Z982,Z982⟩,⟨(R u36 Z1832 36),(R (R Z5478 u27 27) u91 91),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2642,Z6779,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z415 65),Z3827,Z7721,(R u65 Z415 65)⟩,⟨(R Z1123 u94 94),(R (R Z5166 u109 109) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z5608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2806 126),Z6869,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4292 u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u121 Z1271 121),Z5266,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2185,Z5772,Z2185,Z2185⟩,⟨(R u57 Z2943 57),Z7047,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z7300,(R u1 Z38 1)⟩,⟨Z859,Z4923,Z859,Z859⟩,⟨(R u65 Z1698 65),(R Z5406 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u109 109),Z6717,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u7 Z305 7),Z3707,Z7586,(R u7 Z305 7)⟩,⟨Z1009,Z5049,Z1009,Z1009⟩,⟨Z1888,(R (R (R Z5497 u27 27) u91 91) u114 114),Z1888,Z1888⟩,⟨Z2668,Z6802,Z2668,Z2668⟩⟩,⟨⟨Z472,Z3866,Z7803,Z472⟩,⟨(R u71 Z1158 71),Z5198,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2031 36),(R Z5629 u109 109),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2853 127),Z6888,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z685,(R (R Z4344 u27 27) u91 91),Z685,Z685⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5290 u109 109),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2233,(R Z5805 u114 114),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7112,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7387,Z88⟩,⟨Z907,Z4949,Z907,Z907⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5429 u27 27) u91 91),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2491,Z6737,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z327 71),Z3753,Z7637,(R u71 Z327 71)⟩,⟨Z1053,(R (R Z5092 u27 27) u91 91),Z1053,Z1053⟩,⟨Z1928,Z5532,Z1928,Z1928⟩,⟨Z2688,Z6823,Z2688,Z2688⟩⟩,⟨⟨(R Z541 u76 76),Z4080,Z7845,(R Z541 u76 76)⟩,⟨Z1203,(R (R (R Z5216 u27 27) u91 91) u114 114),Z1203,Z1203⟩,⟨(R Z2077 u100 100),(R Z5711 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2878,Z6912,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z719 7),Z4416,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5317 u27 27) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2252 12),(R Z5835 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7173,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3593,Z7474,(R (R Z192 u76 76) u100 100)⟩,⟨Z966,Z4972,Z966,Z966⟩,⟨(R Z1815 u100 100),(R (R Z5460 u27 27) u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2550 121),Z6757,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3783,Z7676,(R u7 Z343 7)⟩,⟨Z1082,Z5123,Z1082,Z1082⟩,⟨Z1966,(R Z5572 u114 114),Z1966,Z1966⟩,⟨Z2746,Z6851,Z2746,Z2746⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4177,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1225,Z5237,Z1225,Z1225⟩,⟨(R Z2157 u46 46),Z5744,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2917,Z6955,Z2917,Z2917⟩⟩,⟨⟨(R u12 Z759 12),Z4548,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1574 u27 27),(R Z5344 u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5869,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3326,Z7214,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z7273,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4704,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5384 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2412,Z6335,Z2412,Z2412⟩⟩,⟨⟨Z288,Z3663,Z7539,Z288⟩,⟨Z986,Z5019,Z986,Z986⟩,⟨(R u36 Z1836 36),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2649,Z6787,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z424 65),Z3831,Z7771,(R u65 Z424 65)⟩,⟨(R Z1128 u94 94),Z5176,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z5612,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),Z6873,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z652,(R (R Z4316 u27 27) u91 91),Z652,Z652⟩,⟨Z1288,(R Z5271 u114 114),Z1288,Z1288⟩,⟨Z2189,(R Z5777 u114 114),Z2189,Z2189⟩,⟨(R u57 Z2947 57),Z7059,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7337,(R u1 Z43 1)⟩,⟨Z877,Z4928,Z877,Z877⟩,⟨(R u65 Z1704 65),Z5413,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6722,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3713,Z7607,(R u7 Z314 7)⟩,⟨(R Z1018 u92 92),Z5062,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1897,(R (R Z5503 u27 27) u91 91),Z1897,Z1897⟩,⟨(R u36 Z2674 36),Z6806,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z484,Z3875,Z7813,Z484⟩,⟨(R u71 Z1167 71),(R Z5202 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2042 36),Z5635,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2857,Z6893,Z2857,Z2857⟩⟩,⟨⟨Z696,(R (R Z4353 u27 27) u91 91),Z696,Z696⟩,⟨(R u28 (R Z1416 u27 27) 28),Z5296,(R u28 (R Z1416 u27 27) 28),(R u28 (R Z1416 u27 27) 28)⟩,⟨(R Z2240 u123 123),(R Z5818 u109 109),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7146,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3546,Z7417,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z914 u114 114),(R (R Z4955 u27 27) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5435 u27 27) u91 91) u109 109),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2501 u128 128),Z6743,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3758,Z7658,(R u71 Z331 71)⟩,⟨Z1064,(R (R (R Z5096 u27 27) u91 91) u114 114),Z1064,Z1064⟩,⟨(R (R Z1948 u46 46) u54 54),Z5544,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2710,Z6828,Z2710,Z2710⟩⟩,⟨⟨(R u12 Z548 12),Z4114,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1209,(R (R Z5220 u27 27) u91 91),Z1209,Z1209⟩,⟨(R Z2082 u100 100),Z5715,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2897,Z6924,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z725 7),(R Z4448 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R (R (R Z5321 u27 27) u91 91) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u36 Z2256 36),(R Z5841 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3205 126),Z7181,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3608,Z7480,(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,Z4977,Z970,Z970⟩,⟨(R u36 Z1820 36),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2581 u54 54),Z6761,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3803,Z7699,(R u71 Z363 71)⟩,⟨(R Z1098 u54 54),(R Z5140 u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1972,Z5578,Z1972,Z1972⟩,⟨Z2752,Z6857,Z2752,Z2752⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4190,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1229,(R Z5241 u114 114),Z1229,Z1229⟩,⟨(R Z2162 u46 46),Z5754,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2926 u128 128),Z6978,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z773,Z4584,Z773,Z773⟩,⟨Z1581,Z5348,Z1581,Z1581⟩,⟨(R (R Z2294 u76 76) u100 100),Z6006,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3335,Z7222,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z7240,(R u1 Z12 1)⟩,⟨Z794,Z4655,Z794,Z794⟩,⟨(R u127 Z1594 127),Z5366,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2320 u46 46),Z6043,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3615,Z7497,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z975 28),Z4984,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1825 36),(R (R Z5470 u27 27) u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2619,Z6766,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z368 71),Z3818,Z7710,(R u71 Z368 71)⟩,⟨Z1105,Z5146,Z1105,Z1105⟩,⟨Z1977,Z5598,Z1977,Z1977⟩,⟨Z2764,Z6862,Z2764,Z2764⟩⟩,⟨⟨Z620,Z4246,Z620,Z620⟩,⟨Z1234,Z5258,Z1234,Z1234⟩,⟨Z2169,(R Z5764 u109 109),Z2169,Z2169⟩,⟨(R u57 Z2936 57),Z7003,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,Z7280,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4904,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5393 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6529,Z2432,Z2432⟩⟩,⟨⟨Z293,Z3672,Z7552,Z293⟩,⟨Z997,(R Z5036 u114 114),Z997,Z997⟩,⟨(R u36 Z1843 36),(R (R Z5489 u27 27) u91 91),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2660 u123 123),Z6793,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z436,Z3854,Z7784,Z436⟩,⟨(R u7 Z1139 7),Z5185,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z5618,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,Z6879,Z2837,Z2837⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4330 u27 27) u91 91),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5277 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2216,(R Z5791 u109 109),Z2216,Z2216⟩,⟨(R u121 Z2961 121),Z7071,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z7372,(R u65 Z65 65)⟩,⟨Z888,Z4934,Z888,Z888⟩,⟨(R u36 Z1723 36),(R (R Z5422 u27 27) u91 91),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6727,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3722,Z7619,(R u71 Z319 71)⟩,⟨Z1023,(R Z5067 u114 114),Z1023,Z1023⟩,⟨(R Z1919 u109 109),Z5512,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u36 Z2680 36),Z6813,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R Z489 u76 76),Z3881,Z7823,(R Z489 u76 76)⟩,⟨(R u71 Z1175 71),(R (R Z5208 u27 27) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z5641 u114 114),Z2058,Z2058⟩,⟨Z2863,Z6898,Z2863,Z2863⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4360 u27 27) u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1470,Z5305,Z1470,Z1470⟩,⟨Z2245,(R (R Z5824 u109 109) u114 114),Z2245,Z2245⟩,⟨(R Z3092 u64 64),Z7156,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z7462,Z141⟩,⟨Z940,(R (R Z4962 u27 27) u91 91),Z940,Z940⟩,⟨Z1791,(R (R Z5440 u27 27) u91 91),Z1791,Z1791⟩,⟨Z2507,Z6748,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z336 7),Z3763,Z7665,(R u7 Z336 7)⟩,⟨Z1074,Z5102,Z1074,Z1074⟩,⟨Z1953,Z5549,Z1953,Z1953⟩,⟨(R (R Z2718 u100 100) u114 114),Z6835,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4138,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1217,Z5228,Z1217,Z1217⟩,⟨(R u121 Z2112 121),(R Z5730 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2905,Z6937,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z742 71),Z4464,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1513 62),Z5329,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u12 Z2261 12),(R Z5854 u114 114),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7196,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7259,(R u1 Z18 1)⟩,⟨Z804,(R Z4682 u114 114),Z804,Z804⟩,⟨(R u28 Z1611 28),(R Z5374 u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2391 126),Z6213,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z264,Z3645,Z7508,Z264⟩,⟨(R u28 Z979 28),Z4988,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1829 36),(R (R (R Z5475 u27 27) u91 91) u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2634,Z6773,Z2634,Z2634⟩⟩,⟨⟨Z387,Z3824,Z7718,Z387⟩,⟨Z1115,Z5154,Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z5604,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2770 u125 125),Z6866,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z628,Z4264,Z628,Z628⟩,⟨(R u57 Z1254 57),Z5263,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2177,Z5769,Z2177,Z2177⟩,⟨(R u57 Z2940 57),Z7038,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z7296,Z35⟩,⟨(R u65 Z853 65),Z4919,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5400,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2437 127),Z6714,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z297,Z3679,Z7580,Z297⟩,⟨Z1003,(R Z5043 u114 114),Z1003,Z1003⟩,⟨Z1876,(R (R (R Z5494 u27 27) u91 91) u114 114),Z1876,Z1876⟩,⟨(R Z2665 u123 123),Z6799,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u12 Z456 12),Z3861,Z7798,(R u12 Z456 12)⟩,⟨(R u7 Z1146 7),(R (R Z5193 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5625 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2850 u63 63),Z6885,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z679,(R (R (R Z4338 u27 27) u91 91) u109 109),Z679,Z679⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z5286 u109 109) u114 114),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2222,Z5799,Z2222,Z2222⟩,⟨Z2965,Z7076,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,Z7384,(R u65 Z69 65)⟩,⟨Z901,Z4941,Z901,Z901⟩,⟨Z1729,(R (R Z5426 u27 27) u91 91),Z1729,Z1729⟩,⟨Z2485,Z6734,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z324 71),Z3738,Z7625,(R u71 Z324 71)⟩,⟨Z1046,(R (R Z5088 u27 27) u91 91),Z1046,Z1046⟩,⟨(R Z1923 u109 109),Z5517,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2684,Z6817,Z2684,Z2684⟩⟩,⟨⟨(R u12 Z500 12),Z4058,Z7833,(R u12 Z500 12)⟩,⟨Z1197,(R (R Z5213 u27 27) u91 91),Z1197,Z1197⟩,⟨Z2071,Z5650,Z2071,Z2071⟩,⟨(R u127 Z2868 127),Z6902,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4406,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,(R (R Z5313 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u12 Z2249 12),(R Z5830 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7164,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3583,Z7469,(R (R Z189 u76 76) u100 100)⟩,⟨Z947,Z4968,Z947,Z947⟩,⟨Z1808,(R (R Z5457 u27 27) u91 91),Z1808,Z1808⟩,⟨(R u121 Z2544 121),Z6752,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3778,Z7673,(R u7 Z340 7)⟩,⟨Z1078,(R Z5119 u109 109),Z1078,Z1078⟩,⟨Z1962,(R Z5564 u109 109),Z1962,Z1962⟩,⟨(R Z2741 u54 54),Z6848,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z4158 u109 109),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1222,Z5232,Z1222,Z1222⟩,⟨(R u121 Z2125 121),(R Z5739 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z6942,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z749 71),(R Z4532 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1519 62),Z5336,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2274,(R Z5860 u114 114),Z2274,Z2274⟩,⟨Z3319,Z7200,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,Z7267,(R u65 Z22 65)⟩,⟨(R Z809 u76 76),Z4695,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1630 u64 64),Z5379,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2401,Z6329,Z2401,Z2401⟩⟩,⟨⟨Z269,Z3653,Z7518,Z269⟩,⟨Z983,Z5014,Z983,Z983⟩,⟨(R u36 Z1833 36),(R (R Z5479 u27 27) u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2643,Z6780,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z418 65),Z3828,Z7725,(R u65 Z418 65)⟩,⟨(R Z1124 u94 94),(R Z5169 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5609 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),Z6870,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z649 u109 109),Z4295,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u121 Z1279 121),Z5268,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,(R Z5774 u114 114),Z2186,Z2186⟩,⟨(R u57 Z2944 57),Z7048,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7301,(R u1 Z40 1)⟩,⟨Z864,Z4924,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5408,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6718,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z306 7),Z3708,Z7599,(R u7 Z306 7)⟩,⟨Z1012,Z5052,Z1012,Z1012⟩,⟨Z1893,(R (R Z5499 u27 27) u91 91),Z1893,Z1893⟩,⟨(R u36 Z2669 36),Z6803,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z473,Z3868,Z7806,Z473⟩,⟨(R u71 Z1161 71),Z5199,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,(R Z5630 u109 109),Z2033,Z2033⟩,⟨Z2854,Z6889,Z2854,Z2854⟩⟩,⟨⟨Z689,(R (R (R Z4346 u27 27) u91 91) u114 114),Z689,Z689⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5292 u114 114),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2236 u123 123),Z5809,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7122,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3531,Z7390,(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z4950,Z911,Z911⟩,⟨(R Z1760 u100 100),(R (R Z5432 u27 27) u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2493,Z6740,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z328 71),Z3754,Z7639,(R u71 Z328 71)⟩,⟨Z1056,(R (R Z5093 u27 27) u91 91),Z1056,Z1056⟩,⟨Z1931,(R Z5534 u109 109),Z1931,Z1931⟩,⟨Z2697,Z6824,Z2697,Z2697⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4082,Z7851,(R (R Z543 u76 76) u91 91)⟩,⟨Z1204,(R (R Z5217 u27 27) u91 91),Z1204,Z1204⟩,⟨(R Z2078 u100 100),Z5712,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2884,Z6913,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z720 7),Z4430,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5318 u27 27) u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u36 Z2253 36),(R Z5838 u114 114),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u62 Z3183 62),Z7176,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3594,Z7475,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z967 u91 91),(R Z4973 u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1816 u100 100),(R (R Z5461 u27 27) u91 91),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2551 121),Z6758,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3789,Z7678,(R u7 Z344 7)⟩,⟨Z1087,Z5124,Z1087,Z1087⟩,⟨Z1968,(R Z5573 u114 114),Z1968,Z1968⟩,⟨Z2748,Z6852,Z2748,Z2748⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4179,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1226,Z5238,Z1226,Z1226⟩,⟨(R Z2159 u46 46),Z5745,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2920,Z6957,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z769 12),Z4570,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1577 u63 63),Z5345,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2291 u76 76),Z5963,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3327,Z7216,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3428,Z7274,(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4714,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5387,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2423,Z6341,Z2423,Z2423⟩⟩,⟨⟨Z289,Z3666,Z7541,Z289⟩,⟨(R u28 Z987 28),Z5027,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1837 36),(R (R (R Z5484 u27 27) u91 91) u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2651,Z6788,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z427 65),Z3833,Z7776,(R u65 Z427 65)⟩,⟨Z1129,(R Z5178 u114 114),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z5613,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2821 u114 114),Z6874,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z653,(R (R Z4318 u27 27) u91 91),Z653,Z653⟩,⟨(R u28 Z1291 28),Z5272,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5781,Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7060,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7347,(R u1 Z45 1)⟩,⟨Z879,Z4930,Z879,Z879⟩,⟨Z1706,Z5415,Z1706,Z1706⟩,⟨Z2472,Z6723,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z315 7),Z3715,Z7608,(R u7 Z315 7)⟩,⟨Z1019,Z5063,Z1019,Z1019⟩,⟨Z1898,(R (R Z5504 u27 27) u91 91),Z1898,Z1898⟩,⟨(R u36 Z2676 36),Z6807,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z485,Z3876,Z7814,Z485⟩,⟨(R u71 Z1169 71),Z5203,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z5636,Z2044,Z2044⟩,⟨Z2858,Z6894,Z2858,Z2858⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4354 u27 27) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,(R Z5298 u114 114),Z1447,Z1447⟩,⟨(R Z2241 u123 123),(R Z5819 u109 109),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3020 57),Z7147,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3547,Z7428,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u114 114),(R (R Z4956 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1765,(R (R Z5436 u27 27) u91 91),Z1765,Z1765⟩,⟨(R Z2503 u128 128),Z6744,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3759,Z7660,(R u71 Z332 71)⟩,⟨Z1067,(R (R Z5097 u27 27) u91 91),Z1067,Z1067⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5545 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6831,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4126,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1210,Z5222,Z1210,Z1210⟩,⟨Z2083,(R Z5717 u109 109),Z2083,Z2083⟩,⟨(R (R Z2899 u54 54) u64 64),Z6925,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4451,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1504 62),(R (R Z5322 u27 27) u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z5843,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨(R u126 Z3207 126),Z7182,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3609,Z7484,(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,Z4980,Z971,Z971⟩,⟨(R u36 Z1821 36),(R (R Z5466 u27 27) u91 91),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2582 u54 54),Z6762,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z364 71),Z3805,Z7705,(R u71 Z364 71)⟩,⟨(R Z1100 u54 54),Z5141,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1973,Z5579,Z1973,Z1973⟩,⟨Z2755,Z6858,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4194 u27 27) u91 91),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1230,Z5242,Z1230,Z1230⟩,⟨Z2163,Z5757,Z2163,Z2163⟩,⟨(R Z2928 u128 128),Z6980,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z774,Z4603,Z774,Z774⟩,⟨Z1582,Z5349,Z1582,Z1582⟩,⟨Z2310,Z6029,Z2310,Z2310⟩,⟨Z3337,Z7227,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3378,Z7242,(R u1 Z13 1)⟩,⟨Z798,Z4668,Z798,Z798⟩,⟨(R u127 Z1595 127),(R Z5367 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2386 126),Z6138,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3617,Z7499,(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,(R Z4985 u114 114),Z976,Z976⟩,⟨(R u36 Z1826 36),(R (R Z5471 u27 27) u91 91),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2620,Z6767,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z369 71),Z3821,Z7712,(R u71 Z369 71)⟩,⟨Z1106,(R Z5149 u109 109),Z1106,Z1106⟩,⟨(R u7 Z1981 7),(R Z5600 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2766 u125 125),Z6863,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z621,(R (R Z4254 u27 27) u91 91),Z621,Z621⟩,⟨Z1235,(R Z5260 u109 109),Z1235,Z1235⟩,⟨Z2171,(R Z5765 u109 109),Z2171,Z2171⟩,⟨(R u57 Z2937 57),Z7022,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,Z7285,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R (R Z4906 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5394 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2433 127),Z6657,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z294,Z3674,Z7559,Z294⟩,⟨Z999,Z5037,Z999,Z999⟩,⟨(R u36 Z1844 36),(R (R Z5490 u27 27) u91 91),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2661 u123 123),Z6794,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z440,Z3858,Z7785,Z440⟩,⟨(R u7 Z1141 7),Z5187,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5619 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2847 u63 63),Z6880,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4332 u27 27) u91 91),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5278,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2217,(R Z5792 u109 109),Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z7073,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7377,(R u65 Z66 65)⟩,⟨Z891,Z4935,Z891,Z891⟩,⟨(R u36 Z1724 36),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2481,Z6731,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z320 71),Z3733,Z7620,(R u71 Z320 71)⟩,⟨Z1027,Z5068,Z1027,Z1027⟩,⟨Z1920,(R Z5513 u109 109),Z1920,Z1920⟩,⟨Z2681,Z6814,Z2681,Z2681⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z3914 u27 27) u91 91),Z7825,(R Z490 u76 76)⟩,⟨Z1182,(R (R Z5209 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2059,Z5645,Z2059,Z2059⟩,⟨Z2864,Z6899,Z2864,Z2864⟩⟩,⟨⟨Z705,(R (R Z4362 u27 27) u91 91),Z705,Z705⟩,⟨Z1471,Z5307,Z1471,Z1471⟩,⟨(R u12 Z2246 12),(R (R Z5825 u109 109) u114 114),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3118 u123 123) u128 128),Z7158,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3566,Z7463,(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z941 u27 27),(R (R Z4963 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1802,(R (R Z5441 u27 27) u91 91),Z1802,Z1802⟩,⟨(R u57 Z2509 57),Z6749,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3764,Z7667,(R u7 Z337 7)⟩,⟨Z1075,Z5113,Z1075,Z1075⟩,⟨Z1954,(R (R Z5560 u109 109) u114 114),Z1954,Z1954⟩,⟨Z2719,Z6836,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z555 12),Z4140,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1219,(R Z5229 u114 114),Z1219,Z1219⟩,⟨(R u121 Z2117 121),(R Z5732 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2907,Z6938,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z745 71),Z4514,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1515 62),(R Z5332 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u36 (R u12 Z2262 12) 36),(R Z5855 u114 114),(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7197,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,Z7262,(R u65 Z19 65)⟩,⟨(R Z805 u76 76),(R Z4684 u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u28 Z1612 28),Z5375,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u126 Z2393 126),Z6245,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z265,Z3647,Z7510,Z265⟩,⟨Z980,Z4989,Z980,Z980⟩,⟨(R u36 Z1830 36),(R (R Z5476 u27 27) u91 91),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2635,Z6774,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z392 1),Z3825,Z7719,(R u1 Z392 1)⟩,⟨Z1118,(R Z5159 u114 114),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z5605,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2771 u125 125),Z6867,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z631,Z4274,Z631,Z631⟩,⟨(R u121 Z1268 121),Z5264,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,Z5770,Z2180,Z2180⟩,⟨(R u57 Z2941 57),Z7045,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3454,Z7298,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4921,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5404 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2444 127),Z6715,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z298,Z3691,Z7582,Z298⟩,⟨Z1006,(R Z5044 u114 114),Z1006,Z1006⟩,⟨Z1879,(R (R (R Z5495 u27 27) u91 91) u114 114),Z1879,Z1879⟩,⟨Z2666,Z6800,Z2666,Z2666⟩⟩,⟨⟨Z459,Z3862,Z7799,Z459⟩,⟨(R u7 Z1148 7),Z5194,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R (R Z5626 u109 109) u114 114),Z2024,Z2024⟩,⟨(R Z2851 u63 63),Z6886,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z680,(R (R (R Z4340 u27 27) u91 91) u109 109),Z680,Z680⟩,⟨(R u28 Z1407 28),(R Z5288 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2224,Z5800,Z2224,Z2224⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7089,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,Z7385,(R u65 Z70 65)⟩,⟨Z902,(R Z4944 u109 109),Z902,Z902⟩,⟨Z1743,(R (R Z5427 u27 27) u91 91),Z1743,Z1743⟩,⟨Z2487,Z6735,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z325 71),Z3739,Z7628,(R u71 Z325 71)⟩,⟨Z1047,(R (R Z5089 u27 27) u91 91),Z1047,Z1047⟩,⟨Z1924,Z5518,Z1924,Z1924⟩,⟨(R u36 Z2685 36),Z6818,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4062 u27 27) u91 91),Z7838,(R Z519 u27 27)⟩,⟨Z1198,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1198,Z1198⟩,⟨Z2072,Z5708,Z2072,Z2072⟩,⟨(R u127 Z2869 127),Z6909,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4408,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,(R (R Z5314 u27 27) u91 91),Z1485,Z1485⟩,⟨(R u36 Z2250 36),(R Z5832 u109 109),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7165,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3585,Z7470,(R Z190 u100 100)⟩,⟨Z950,Z4969,Z950,Z950⟩,⟨(R Z1813 u100 100),(R (R (R Z5458 u27 27) u91 91) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2547 121),Z6753,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3780,Z7674,(R u7 Z341 7)⟩,⟨Z1079,Z5120,Z1079,Z1079⟩,⟨Z1963,(R Z5566 u114 114),Z1963,Z1963⟩,⟨(R Z2743 u54 54),Z6849,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4166 u114 114),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1223,Z5233,Z1223,Z1223⟩,⟨(R Z2131 u109 109),(R Z5740 u114 114),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2914,Z6953,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z751 71),Z4535,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 Z1520 62),Z5341,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2280,Z5864,Z2280,Z2280⟩,⟨Z3321,Z7203,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,Z7269,(R u65 Z23 65)⟩,⟨(R Z810 u76 76),Z4698,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1640,Z5380,Z1640,Z1640⟩,⟨Z2402,Z6331,Z2402,Z2402⟩⟩,⟨⟨Z270,Z3656,Z7520,Z270⟩,⟨(R u28 Z984 28),Z5017,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1834 36),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2645,Z6785,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3829,Z7769,(R u65 Z421 65)⟩,⟨(R Z1126 u94 94),(R Z5170 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z5610,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2812 126),Z6871,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z650 u109 109),Z4304,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u121 Z1280 121),(R Z5269 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R Z5775 u114 114),Z2187,Z2187⟩,⟨(R u57 Z2945 57),Z7049,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7314,(R u1 Z41 1)⟩,⟨Z871,Z4926,Z871,Z871⟩,⟨(R u65 Z1701 65),Z5410,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z309 7),Z3710,Z7605,(R u7 Z309 7)⟩,⟨Z1015,Z5054,Z1015,Z1015⟩,⟨Z1894,(R (R Z5500 u27 27) u91 91),Z1894,Z1894⟩,⟨Z2671,Z6804,Z2671,Z2671⟩⟩,⟨⟨Z476,Z3873,Z7808,Z476⟩,⟨(R u71 Z1163 71),(R Z5200 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2036 36),(R Z5632 u114 114),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2855,Z6890,Z2855,Z2855⟩⟩,⟨⟨Z691,(R (R (R Z4348 u27 27) u91 91) u114 114),Z691,Z691⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5294,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R Z2238 u123 123),Z5812,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7139,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3534,Z7393,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z912 u114 114),(R (R Z4952 u27 27) u91 91),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5433 u27 27) u91 91),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2495,Z6741,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z329 71),Z3756,Z7641,(R u71 Z329 71)⟩,⟨Z1058,(R (R (R Z5094 u27 27) u91 91) u109 109),Z1058,Z1058⟩,⟨Z1937,Z5542,Z1937,Z1937⟩,⟨Z2699,Z6825,Z2699,Z2699⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4103,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1205,(R (R Z5218 u27 27) u91 91),Z1205,Z1205⟩,⟨(R Z2079 u100 100),Z5713,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2885,Z6920,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z722 7),Z4432,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5319 u27 27) u91 91) u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2254,(R Z5839 u114 114),Z2254,Z2254⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7179,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z194,Z3595,Z7476,Z194⟩,⟨(R Z968 u91 91),Z4975,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1817,(R (R Z5462 u27 27) u91 91),Z1817,Z1817⟩,⟨(R Z2556 u114 114),Z6759,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u71 Z361 71),Z3800,Z7680,(R u71 Z361 71)⟩,⟨Z1088,Z5138,Z1088,Z1088⟩,⟨Z1969,(R Z5574 u114 114),Z1969,Z1969⟩,⟨Z2749,Z6854,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z564 12),Z4180,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1227,(R Z5239 u109 109),Z1227,Z1227⟩,⟨Z2160,Z5748,Z2160,Z2160⟩,⟨Z2923,Z6965,Z2923,Z2923⟩⟩,⟨⟨(R u12 Z770 12),Z4571,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5346 u114 114),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5971,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3328,Z7219,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,Z7276,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5388,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2425 u63 63),Z6343,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z290,Z3668,Z7542,Z290⟩,⟨(R u28 Z988 28),(R Z5031 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1838 36),(R (R (R Z5485 u27 27) u91 91) u109 109),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2652,Z6789,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z428 65),Z3835,Z7777,(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),(R Z5179 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z5614,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z6875,Z2825,Z2825⟩⟩,⟨⟨Z654,(R (R Z4320 u27 27) u91 91),Z654,Z654⟩,⟨(R u28 Z1302 28),Z5273,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,Z5783,Z2207,Z2207⟩,⟨(R u121 Z2951 121),Z7061,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z7364,(R u65 Z62 65)⟩,⟨Z882,(R Z4931 u114 114),Z882,Z882⟩,⟨Z1712,(R (R Z5418 u27 27) u91 91),Z1712,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),Z6724,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3716,Z7612,(R u7 Z316 7)⟩,⟨(R Z1020 u92 92),Z5064,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1900,(R (R Z5506 u27 27) u91 91),Z1900,Z1900⟩,⟨Z2677,Z6810,Z2677,Z2677⟩⟩,⟨⟨Z486,Z3877,Z7817,Z486⟩,⟨(R u71 Z1171 71),Z5204,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2047 36),(R Z5638 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2859 127),Z6895,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4355 u27 27) u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1449,(R Z5299 u114 114),Z1449,Z1449⟩,⟨Z2242,(R Z5820 u109 109),Z2242,Z2242⟩,⟨(R u57 Z3021 57),Z7148,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3548,Z7438,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z916 u114 114),(R (R (R Z4958 u27 27) u91 91) u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1768 36),(R (R (R Z5437 u27 27) u91 91) u114 114),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2504 u128 128),Z6745,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z3760,Z7661,(R u71 Z333 71)⟩,⟨Z1070,(R (R Z5098 u27 27) u91 91),Z1070,Z1070⟩,⟨(R (R Z1950 u46 46) u54 54),Z5546,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6832,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u12 Z551 12),Z4128,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1212,Z5224,Z1212,Z1212⟩,⟨(R u57 Z2086 57),(R Z5725 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6926,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4457,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1507 62),(R (R Z5323 u27 27) u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u12 Z2258 12),Z5845,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7185,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3610,Z7490,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z972 28),Z4981,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1822 36),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2585 u54 54),Z6763,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z365 71),Z3806,Z7706,(R u71 Z365 71)⟩,⟨(R Z1101 u54 54),(R Z5142 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1974,Z5581,Z1974,Z1974⟩,⟨Z2757,Z6859,Z2757,Z2757⟩⟩,⟨⟨Z599,(R (R Z4196 u27 27) u91 91),Z599,Z599⟩,⟨Z1231,Z5243,Z1231,Z1231⟩,⟨Z2164,Z5759,Z2164,Z2164⟩,⟨(R Z2929 u128 128),Z6986,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4631 u109 109),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u127 Z1583 127),Z5350,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2316 u46 46),Z6030,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3341,Z7230,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41649 ok41649)
