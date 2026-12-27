import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s28975 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 94567328858156) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 6862999537914772619308) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 1117004865827717196) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 8781505937789120135176) (lf 7315742765) (lf 7315742765))) (node (node (lf 1155211) (lf 126452897726536) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486509076) (lf 136355548954736) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164312) (lf 7305586274501646270484) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136316053) (lf 15704612970) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705077) (lf 136351522422836) (lf 8120705077) (lf 8120705077)) (node (lf 136904298930391) (lf 1130496975964553252) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309867) (lf 8191102050933888303130) (lf 3309867) (lf 3309867))) (node (node (lf 837756402512576650) (lf 8265096191712208519192) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235375299) (lf 9150639005135377612858) (lf 15235375299) (lf 15235375299)) (node (lf 15235326117) (lf 7231754255613330292744) (lf 15235326117) (lf 15235326117)) (node (lf 3375473) (lf 8781695105466144456742) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335435) (lf 1053941277911760948) (lf 1335435) (lf 1335435)) (node (lf 7046750245) (lf 100067101294636) (lf 7046750245) (lf 7046750245)) (node (lf 936861435992506508) (lf 8855401042256591503444) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957436235950) (lf 8560199052099731406856) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828891447050372) (lf 13691314252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 9150422829054728552500) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 1130522262853320712) (lf 52232775720983) (lf 52232775720983)) (node (lf 2048220) (lf 7969903248337021779988) (lf 2048220) (lf 2048220))) (node (node (lf 84023517546404981246148614) (lf 9150359763266782461976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998078634) (lf 1080963973643829302) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765696388194831515674) (lf 1130534359494672422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162439) (lf 7453340379872779288612) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 126454038577176) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 963875879414054976) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608643239) (lf 6051207670890045292552) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375485) (lf 8781560015069509140550) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 100064886997046) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 1008900880974020652) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395977) (lf 1053959967663145046) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 1053959969877868630) (lf 5435957257) (lf 5435957257)) (node (lf 12148162724) (lf 1008905279020531764) (lf 12148162724) (lf 12148162724)) (node (lf 118211661586583) (lf 1130485979774369812) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 1677910037) (lf 8633895965198249279512) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244535) (lf 1053942375477100598) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340830) (lf 1130531062570352702) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473749) (lf 7305766428382346068006) (lf 3473749) (lf 3473749))) (node (node (lf 10671595673) (lf 6862999529118679597084) (lf 10671595673) (lf 10671595673)) (node (lf 48933703852103) (lf 1117004865827602504) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243913) (lf 6125057697579801018376) (lf 62129454243913) (lf 62129454243913)) (lf 954846692946640920))) (node (node (node (lf 1630343) (lf 1116994971229945914) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1117021358502264922) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7453178237092054122508) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 15033171975) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 9150548929844295155764) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882121) (lf 1130525562327777302) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326231) (lf 7969885235038023893014) (lf 3326231) (lf 3326231))) (node (node (lf 14563877001) (lf 918817891968155672) (lf 14563877001) (lf 14563877001)) (node (lf 860289795624386718) (lf 1053944574500208698) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305049) (lf 1130525565817438282) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 8560181054193896308774) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 963856087936204828) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 15033172040) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61030211084331) (lf 7969741112153366380552) (lf 61030211084331) (lf 61030211084331)) (lf 85771235688476)))) (node (node (node (node (lf 548899) (lf 1116987274648551468) (lf 548899) (lf 548899)) (node (lf 6912663591) (lf 8264952087519248678956) (lf 6912663591) (lf 6912663591)) (node (lf 12249124497688531386436) (lf 123158993305676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 131950724382792) (lf 1155085) (lf 1155085)) (node (lf 12953444525) (lf 7822239241346715402292) (lf 12953444525) (lf 12953444525)) (node (lf 121510330785941) (lf 1130480481410842632) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905708339416) (lf 7453178241490100633620) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 117110136283269) (lf 6715317487938654404632) (lf 117110136283269) (lf 117110136283269)) (node (lf 532505) (lf 8633913996089433210934) (lf 532505) (lf 532505)) (node (lf 136903762026649) (lf 1130525563267301412) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178809) (lf 8191210137324945391642) (lf 3178809) (lf 3178809))) (node (node (lf 1279055281468424212) (lf 8265105198911463276568) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 46734412161093) (lf 954868679756546112) (lf 46734412161093) (lf 46734412161093)) (node (lf 127558517031076) (lf 7969624018563054534664) (lf 127558517031076) (lf 127558517031076)) (node (lf 3506545) (lf 8191327239711350259754) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597603) (lf 1116991672695062580) (lf 1597603) (lf 1597603)) (node (lf 303113) (lf 8264979109117012951084) (lf 303113) (lf 303113)) (node (lf 5436465227) (lf 14227816532) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792662171752) (lf 8560226073697495678984) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 647185) (lf 116557561413716) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 7822284277342989189172) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 1130485979237498892) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 6272586621870053474326) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 7822230218754297856024) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227823600260169882) (lf 8265060179407863906358) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 7674755351953225105444) (lf 3342663) (lf 3342663))) (node (node (lf 4228112407) (lf 9150666008041444212760) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 9150593972437638709312) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 7453160220494521352200) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473789) (lf 8191327255104513048646) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 1053942377691824182) (lf 11074117765) (lf 11074117765)) (node (lf 129205167055019) (lf 11543314476) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192777) (lf 8855446079352376918102) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 14362435670) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 918833286070501428) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1130525562193559572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 7453250300183650320406) (lf 3244303) (lf 3244303))) (node (node (lf 1677893641) (lf 837753098406936600) (lf 1677893641) (lf 1677893641)) (node (lf 106115691405495) (lf 8486511180285328752694) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1130517868833275972) (lf 1843297) (lf 1843297)) (node (lf 3408215) (lf 8191210143922015158310) (lf 3408215) (lf 3408215))) (node (node (lf 12953297049) (lf 9150395794262824747036) (lf 12953297049) (lf 12953297049)) (node (lf 48933166964745) (lf 1053958868151468104) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274569) (lf 7453223270889304653832) (lf 7047274569) (lf 7047274569)) (lf 1008889888743620632))) (node (node (node (lf 4899086345) (lf 105562444988480) (lf 4899086345) (lf 4899086345)) (node (lf 3154468903) (lf 1053936877918961708) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 126458870415456) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 7231871351402665394188) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 1053968765970890854) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 1116991671688183860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 765696606900404250) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 7969930271034297679894) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 1035911484024619032) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 8633995063081749282874) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1130525566220091472) (lf 1859683) (lf 1859683)) (node (lf 3473761) (lf 8191264187117543702566) (lf 3473761) (lf 3473761))) (node (node (lf 11476983971) (lf 9150503880653881835548) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 1080992560946430024) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609034) (lf 7305676339897124077576) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204357) (lf 819754097556504628) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 9150395803058917769260) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082829) (lf 8855491109851092566092) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090855) (lf 7674737322161552801800) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81000833945388945089052676) (lf 1138760) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12886327468) (lf 8486322028001467220020) (lf 12886327468) (lf 12886327468)) (node (lf 119311307415701) (lf 1130493675550572552) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 8560036929110215540756) (lf 1007707) (lf 1007707))) (node (node (lf 7822230218758660702340) (lf 85772107743256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511308769138041061400) (lf 9150449851752004452406) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 9150593986187843240088) (lf 1130512369261789222) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162431) (lf 7305658340891777351716) (lf 3162431) (lf 3162431))) (node (node (lf 86322065875085) (lf 1008889885857890328) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 12885491776) (lf 13758931139) (lf 13758931139)) (node (lf 61029942616135) (lf 6124985639985762959368) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506547) (lf 8781695118660283990078) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 837769590141796359) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 9150422824656682041388) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 123159530176596) (lf 5302214727) (lf 5302214727)) (node (lf 16175194345) (lf 8781623031379431981064) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302667) (lf 1117009264881107028) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 8486367063997741006900) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1130507969470382092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3482023) (lf 8191048005539336503318) (lf 3482023) (lf 3482023))) (node (node (lf 118209782210711) (lf 8633886957998994522136) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 112162400469046) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 1130531061228175402) (lf 1826911) (lf 1826911)) (node (lf 3440973) (lf 8560262117887677497380) (lf 3440973) (lf 3440973))) (node (node (lf 1302679) (lf 6862963500321660567580) (lf 1302679) (lf 1302679)) (node (lf 117661100425350) (lf 9150639008433912496192) (lf 117661100425350) (lf 117661100425350)) (node (lf 135805189808295) (lf 8559964864919107715080) (lf 135805189808295) (lf 135805189808295)) (node (lf 810731504870522904) (lf 8560262138778398425162) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 13221798021) (lf 1116992772475125814) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 8486421102795223040044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901350691461298487312) (lf 9150639020528540401750) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056371) (lf 8559955859918876213260) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 136348502523994) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680279) (lf 9150503893848021368884) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777753) (lf 1130494776001740822) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 7453340372176197894166) (lf 3178773) (lf 3178773))) (node (node (lf 84122774184073) (lf 102264782405656) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 131953610063926) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818512) (lf 1130514570432561222) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359067) (lf 7453367402570055188518) (lf 3359067) (lf 3359067))) (node (node (lf 105563720745112) (lf 8633895967397272535068) (lf 105563720745112) (lf 105563720745112)) (node (lf 44535120437257) (lf 1053959967663112264) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 8560027915313891016712) (lf 8121032777) (lf 8121032777)) (lf 1080947482513244184))) (node (node (node (lf 83572078723204) (lf 12886007872) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 136354475212896) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 8781397853597086302220) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108257235091) (lf 1117019160754192486) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120623157) (lf 123157382692916) (lf 8120623157) (lf 8120623157)) (node (lf 66526426865689) (lf 1130512368456482842) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490077) (lf 8781623039076013375510) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 10201137176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 8634031091878768312378) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 1130525566756962392) (lf 1859779) (lf 1859779)) (node (lf 3424615) (lf 8191291208715307974694) (lf 3424615) (lf 3424615))) (node (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 16107044936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 8560054936911655288840) (lf 129207851638955) (lf 129207851638955)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 954862086109429812) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 7527091331768779194412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 131955086458956) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268774) (lf 8781541966586139164680) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112711552835717) (lf 1008918476045942860) (lf 112711552835717) (lf 112711552835717)) (node (lf 16107700396) (lf 837768492777685044) (lf 16107700396) (lf 16107700396)) (node (lf 972894631594852500) (lf 1130511267736879112) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1007677) (lf 7674728321559367811092) (lf 1007677) (lf 1007677))) (node (node (lf 47830433718291) (lf 7822194189957278826520) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638576050203) (lf 963870381587365942) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 1130522264866586662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935))) (node (node (lf 14832345237) (lf 8855446045267516456984) (lf 14832345237) (lf 14832345237)) (node (lf 13758931077) (lf 7896161332227578953792) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118798918) (lf 7674512142180183867400) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3449251) (lf 7969930296323065118788) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 918834388602028086) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 9150449846254446313516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 9150639019429028773972) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 5534689831825006821388) (lf 974965) (lf 974965))) (node (node (lf 1433759) (lf 117657073041494) (lf 1433759) (lf 1433759)) (node (lf 4094074901) (lf 918833285130944564) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881943) (lf 1130514566540247052) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260681) (lf 7010510428015306260502) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551489900678) (lf 819738699897421848) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 8265105215404137693238) (lf 4094074925) (lf 4094074925)) (node (lf 12913153249393756454942) (lf 1130514569895690302) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342673) (lf 7453250308979743342630) (lf 3342673) (lf 3342673))) (node (node (lf 12819095707) (lf 8633850931400998748188) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 136352327729216) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076843046387410583718) (lf 7453178234893030866952) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 864774700667502616) (lf 8781650092559614853200) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 581639) (lf 102263910105146) (lf 581639) (lf 581639)) (node (lf 11068532865973856059428) (lf 112161729380396) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15034097868) (lf 1053965465221333082) (lf 15034097868) (lf 15034097868)) (node (lf 1126035161941164210) (lf 7453160222693544607756) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013756563) (lf 1053965467436007520) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 9150539922645040398388) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 1130512368188047382) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 8781505945485701529622) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507017) (lf 8486367048604578218008) (lf 119307280507017) (lf 119307280507017)) (node (lf 864796144299327662) (lf 954865381221662778) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025179345) (lf 1130531063107223622) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490139) (lf 7453376409769309945894) (lf 3490139) (lf 3490139))) (node (node (lf 123158188490904) (lf 8855274910680699322396) (lf 123158188490904) (lf 123158188490904)) (node (lf 57730333810761) (lf 136347495645256) (lf 57730333810761) (lf 57730333810761)) (node (lf 16712081641) (lf 7231871349203642138632) (lf 16712081641) (lf 16712081641)) (lf 774704907143184412))) (node (node (node (lf 106507) (lf 117656804573256) (lf 106507) (lf 106507)) (node (lf 1564847) (lf 9150638997438796218412) (lf 1564847) (lf 1564847)) (node (lf 12544308436063486623812) (lf 136354877866086) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577650871) (lf 8191264172823892541452) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 1080992562758418538) (lf 99516339658901) (lf 99516339658901)) (node (lf 991287) (lf 9150639001836842729524) (lf 991287) (lf 991287)) (node (lf 66526426767385) (lf 999883787524096026) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162411) (lf 7305658335394219212826) (lf 3162411) (lf 3162411))) (node (node (lf 6862900449933387776138) (lf 8855355973274968883224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 12482986042) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 8560262118987189125158) (lf 3457387) (lf 3457387))) (node (node (lf 99517413499043) (lf 9150638988642703196188) (lf 99517413499043) (lf 99517413499043)) (node (lf 128656552321162) (lf 116561923440716) (lf 128656552321162) (lf 128656552321162)) (node (lf 1126029114627145898) (lf 7453340364479616499720) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 94567328710700))))) (node (node (node (node (node (lf 548875) (lf 1008900883859898412) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 810742495758942252) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 13690945612) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194637) (lf 7305793433487435923464) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269899) (lf 126453166161992) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 6863008549512073887796) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237843) (lf 137997837049864) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905775456473) (lf 7453160227091591118868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 99516339626117) (lf 1117024658043895920) (lf 99516339626117) (lf 99516339626117)) (node (lf 434201) (lf 7527109351664846848054) (lf 434201) (lf 434201)) (node (lf 136903762043033) (lf 1130511269615927332) (lf 136903762043033) (lf 136903762043033)) (node (lf 3375405) (lf 8560036932408750424090) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 8634031073187070640152) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 128655343566906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15637979301) (lf 7305541231908302716936) (lf 15637979301) (lf 15637979301)) (node (lf 3408241) (lf 7453340383171314171946) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597579) (lf 1053941278180196404) (lf 1597579) (lf 1597579)) (node (lf 319497) (lf 7084387488397454164012) (lf 319497) (lf 319497)) (node (lf 990906280989769868) (lf 9150548947436481200212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407344877742) (lf 8781559980984648679432) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828892453707914) (lf 13691347020) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 102266661453876) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1130525561388253192) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 8191327227616722354196) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 6862999526919656341528) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1126004372998078618) (lf 1116992771199664182) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 1130507971483648042) (lf 15101305045) (lf 15101305045)) (node (lf 3227975) (lf 8560145024297365651492) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 8855491081263790243864) (lf 2080595991) (lf 2080595991)) (node (lf 56630151012419) (lf 9150548936441364922432) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777095) (lf 6124994647185017716744) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391869) (lf 7969930297422576746566) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 1008906381149601846) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 1053936877918814252) (lf 129204227498147) (lf 129204227498147)) (node (lf 62127843418185) (lf 1117010363385856086) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 7010429357724455305228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1080981567373705302) (lf 1204243) (lf 1204243)) (node (lf 12148162708) (lf 1080962874132201524) (lf 12148162708) (lf 12148162708)) (node (lf 122609976533143) (lf 1130488178797658132) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 8191102048734865047574) (lf 3293453) (lf 3293453))) (node (node (lf 1677910025) (lf 8855256894083166552088) (lf 1677910025) (lf 1677910025)) (node (lf 96111964126363120197550110) (lf 1080963973643976758) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15034212510) (lf 1130534361105285182) (lf 15034212510) (lf 15034212510)) (node (lf 3490133) (lf 7453340380972290916390) (lf 3490133) (lf 3490133))) (node (node (lf 12953313437) (lf 810733699665920028) (lf 12953313437) (lf 12953313437)) (node (lf 57729796874311) (lf 13690830920) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161895) (lf 6272631650169745866760) (lf 7584161895) (lf 7584161895)) (lf 963853892201398296))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 116559775957036) (lf 11611185293) (lf 11611185293)) (node (lf 5839167571) (lf 15704342618) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 6272631652368769122316) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 117659824472116) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106505241) (lf 1130534358420930582) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395))) (node (node (lf 972861642219094152) (lf 954846689523990552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 1116994970222919738) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1130531063375659082) (lf 15101305041) (lf 15101305041)) (node (lf 3375457) (lf 8781541983078813581350) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 1053928081825792028) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527523827993837576) (lf 1080990361923141704) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030076801099) (lf 8191102041038283653128) (lf 61030076801099) (lf 61030076801099)) (lf 954848891969896476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274916986924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 8486313016404165951532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124497688531386380) (lf 8634112166567665778764) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129856929895) (lf 8191237149027105013768) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 24740152582149) (lf 136348502523976) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174669997) (lf 7896026217641687826484) (lf 16174669997) (lf 16174669997)) (node (lf 117112149942421) (lf 1130484879457419272) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712007896) (lf 7453223277486374420500) (lf 16712007896) (lf 16712007896))) (node (node (lf 6641530511650192507012) (lf 702645109585575960) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 991297) (lf 102266795671606) (lf 991297) (lf 991297)) (node (lf 136904298930329) (lf 1130534359360454692) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309881) (lf 7453376403172240179226) (lf 3309881) (lf 3309881))) (node (node (lf 10537361557) (lf 8634040080386325397528) (lf 10537361557) (lf 10537361557)) (node (lf 42336097181701) (lf 963875879145504832) (lf 42336097181701) (lf 42336097181701)) (node (lf 15168209060) (lf 8559919828922833928200) (lf 15168209060) (lf 15168209060)) (node (lf 3359091) (lf 8560262121186212380714) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 1116991672963498036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 860197) (lf 8486340038001930223660) (lf 860197) (lf 860197)) (node (lf 5436465223) (lf 8634085149367948017748) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792662171728) (lf 8781587002582412951560) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 385055) (lf 1008922873824018516) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 7896071253637961613364) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907479) (lf 1130488178260787212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293443) (lf 7010456384819777716246) (lf 3293443) (lf 3293443))) (node (node (lf 100615985504407) (lf 7896017195049270280216) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575931) (lf 8633995060882726027318) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 1130517867088445482) (lf 14832803997) (lf 14832803997)) (node (lf 3408201) (lf 7969903257133114802212) (lf 3408201) (lf 3408201))) (node (node (lf 6375596055) (lf 136349643374616) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 123158187999296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 7674521149379438624776) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506557) (lf 8560262136579375169606) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 1080963975187660854) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 7822338316140471222316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298487368) (lf 9150593984532266614870) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 123154631229530) (lf 10134659219) (lf 10134659219)) (node (lf 4228309031) (lf 8265060178308352278580) (lf 4228309031) (lf 4228309031)) (node (lf 9076770979996205891734) (lf 1130534358286712852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 7674611229068567592982) (lf 3260687) (lf 3260687))) (node (node (lf 5972893717) (lf 8264979098121896673304) (lf 5972893717) (lf 5972893717)) (node (lf 106115691405487) (lf 123157516910646) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690018385) (lf 1130522266879852612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424599) (lf 8560145025396877279270) (lf 3424599) (lf 3424599))) (node (node (lf 15100780697) (lf 98966515908636) (lf 15100780697) (lf 15100780697)) (node (lf 57729259986953) (lf 1117009263874179144) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 7674584199774221926408) (lf 66528037642313) (lf 66528037642313)) (lf 1035911486239457304))) (node (node (node (lf 4899151881) (lf 1008911878707740736) (lf 4899151881) (lf 4899151881)) (node (lf 4228243499) (lf 1116987273641672748) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 128657893703776) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7453232280287582666764) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840614172431630340) (lf 1080990363466727526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362526773) (lf 12080332852) (lf 4362526773) (lf 4362526773)) (node (lf 53332287332377) (lf 1130496975293464602) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 8191291199919214952470) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 1053925882802536472) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 9150503897146556252218) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1044949470611832912) (lf 7181492323) (lf 7181492323)) (node (lf 3490145) (lf 8560199068592405823526) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 112160655638556) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1117021358502264904) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609002) (lf 7453250292487068925960) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1053928084040663068)))) (node (node (node (node (lf 1335429) (lf 837768496066019380) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 98967589650476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 9150639015030982262860) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192090799) (lf 7969885227341442498568) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000834017446539126980612) (lf 954875280517398604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16107552940) (lf 100067638165556) (lf 16107552940) (lf 16107552940)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007675) (lf 7453340371076686266388) (lf 1007675) (lf 1007675))) (node (node (lf 7822230220957683957892) (lf 6641602569237720039448) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 105565330604086) (lf 1531963) (lf 1531963)) (node (lf 1117012018962530456) (lf 1130514568285077542) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3211583) (lf 7453232293481722200100) (lf 3211583) (lf 3211583))) (node (node (lf 121506572230805) (lf 1116976278525394968) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295802051) (lf 8633995066380284166208) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616103) (lf 7231790284410349322248) (lf 61029942616103) (lf 61029942616103)) (node (lf 3252619) (lf 7674737355146901635140) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 837769595577647158) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 102266124582956) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 8560289124092278980616) (lf 16175194321) (lf 16175194321))) (node (node (lf 1433739) (lf 1117009265149542484) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 8855301945472603127860) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1130511268005314572) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 7453223278585886048278) (lf 3514795) (lf 3514795))) (node (node (lf 6715326495144419672198) (lf 8855247886883911794712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575925) (lf 7896161326730020814902) (lf 4362575925) (lf 4362575925)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457357) (lf 8781623046772594769956) (lf 3457357) (lf 3457357))) (node (node (lf 1564831) (lf 7084324429206577840156) (lf 1564831) (lf 1564831)) (node (lf 126457193447558) (lf 128655746220096) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266394310) (lf 8781325793804024987656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 810731505138958360) (lf 8191327260602071187536) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 8633995055385167888428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298454544) (lf 128657222615126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1106010) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 112162266251316) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1130496975025029142) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 7969849206241004863510) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507029) (lf 864774696171208728) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911309487) (lf 136351656640566) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457315920) (lf 1130517868967493702) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391835) (lf 7674728331454972461094) (lf 3391835) (lf 3391835))) (node (node (lf 123155906789528) (lf 100066027552796) (lf 123155906789528) (lf 123155906789528)) (node (lf 57730333745221) (lf 1117010363385823304) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 8781388844198808289288) (lf 16175145191) (lf 16175145191)) (lf 1116976279800709144))) (node (node (node (lf 9195012228) (lf 112159514787912) (lf 9195012228) (lf 9195012228)) (node (lf 7449600047) (lf 123156845821996) (lf 7449600047) (lf 7449600047)) (node (lf 963886882651390098) (lf 9150639029324633423974) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130743) (lf 7453250294686092181516) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (node (lf 532535) (lf 8855473082258443518004) (lf 532535) (lf 532535)) (node (lf 66526963769417) (lf 1130514567479771162) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227943) (lf 8560289131788860375062) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 7896125281440327368728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 116560715481146) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1044953869060997208) (lf 1859747) (lf 1859747)) (node (lf 3457383) (lf 8560226090190170095654) (lf 3457383) (lf 3457383))) (node (node (lf 8338730055520019054755) (lf 117658213859356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206375243971) (lf 16643981384) (lf 129206375243971) (lf 129206375243971)) (node (lf 1126030764498763978) (lf 8781415865796572561416) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 10470121500)))) (node (node (node (node (lf 1335431) (lf 963869285632622644) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 819749696221659180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 136353133035596) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080995317913796782) (lf 7674755336560062316552) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552966797) (lf 1053954472319729740) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 8264979113515059462196) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 1130512367248523272) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 892989) (lf 7674737328758622568468) (lf 892989) (lf 892989))) (node (node (lf 47832447000599) (lf 7895981166252251250712) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 1008906378532159542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 1130525563401519142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567))) (node (node (lf 14832345229) (lf 9150593950447406153752) (lf 14832345229) (lf 14832345229)) (node (lf 14295801989) (lf 8265096213702441074752) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 7969660047360073564168) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506553) (lf 8560226106682844512324) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 918834388870463542) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 128657088397396) (lf 7449862223) (lf 7449862223)) (node (lf 1007735) (lf 5682263784414951669772) (lf 1007735) (lf 1007735))) (node (node (lf 95668115947654) (lf 1008923973335646294) (lf 95668115947654) (lf 95668115947654)) (node (lf 3557072917) (lf 954862082686779444) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 1130517865075179532) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326217) (lf 7231871356900223533078) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551422750854) (lf 7527091320773662916632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 9150548930943806783542) (lf 4094074909) (lf 4094074909)) (node (lf 12913148743045081579550) (lf 1130517868430622782) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375445) (lf 7674611237864660615206) (lf 3375445) (lf 3375445))) (node (node (lf 12819095703) (lf 8855211860285916020764) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 963882476215304264) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 7674539163777948139528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 83571943997464) (lf 8560289168072744091736) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 1122439) (lf 918836587893719098) (lf 1122439) (lf 1122439)) (node (lf 11068532865973856010252) (lf 8265096202707324796972) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16107839692) (lf 15033172058) (lf 16107839692) (lf 16107839692)) (node (lf 991349) (lf 7674521151578461880332) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 1080987064931844192) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1130514567211335702) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 7305793441184017317910) (lf 3227927) (lf 3227927))) (node (node (lf 10268876937) (lf 8855301930079440338968) (lf 10268876937) (lf 10268876937)) (node (lf 864796144299327646) (lf 963872580610621498) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321433) (lf 1130534361642156102) (lf 15101321433) (lf 15101321433)) (node (lf 3539291) (lf 7674737338654227218470) (lf 3539291) (lf 3539291))) (node (node (lf 1335331) (lf 9150422815860589019164) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 737352) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355549880550) (lf 7305658325498614562824) (lf 136355549880550) (lf 136355549880550)) (lf 810733703893778460))) (node (node (node (lf 221195) (lf 9328869448) (lf 221195) (lf 221195)) (node (lf 1958063) (lf 128654404042796) (lf 1958063) (lf 1958063)) (node (lf 12544308436063486623764) (lf 9150666053121420951658) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1117028512710705334) (lf 8781559983183671934988) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 117108525703317) (lf 1117021359509012586) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120623129) (lf 128654940913716) (lf 8120623129) (lf 8120623129)) (node (lf 123709622509781) (lf 1130525562596212762) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195179) (lf 7453232287984164061210) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 9150503878454858579992) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14161600707) (lf 123157785346106) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 5460866824533992112136) (lf 15772442819) (lf 15772442819)) (node (lf 3244399) (lf 8781623047872106397734) (lf 3244399) (lf 3244399))) (node (node (lf 11611185315) (lf 128653330300956) (lf 11611185315) (lf 11611185315)) (node (lf 1053954476615417994) (lf 9150548943038434689100) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444022773874507946) (lf 7674701293364533772296) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 918828891312324652))))) (node (node (node (node (node (lf 286739) (lf 1053936880133685292) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 7527082324569524437036) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 8634085144969901506636) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 7453367386077380771848) (lf 7584194605) (lf 7584194605))) (node (node (lf 1400971) (lf 128652189450312) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 819754093060210740) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 138000118751274) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712122600) (lf 7674521155976508391444) (lf 16712122600) (lf 16712122600))) (node (node (lf 117108525670533) (lf 16644104312) (lf 117108525670533) (lf 117108525670533)) (node (lf 991285) (lf 7822257256844736544822) (lf 991285) (lf 991285)) (node (lf 136904298930389) (lf 1130512369127571492) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457325) (lf 7010528444612839030810) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 9150539907251877609496) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 131953878499386) (lf 1613893) (lf 1613893)) (node (lf 15571108036) (lf 7453115184498247565320) (lf 15571108036) (lf 15571108036)) (node (lf 3457393) (lf 7674728333653995716650) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 1080962875676033076) (lf 1335443) (lf 1335443)) (node (lf 860199) (lf 837764093523214380) (lf 860199) (lf 860199)) (node (lf 990904631520952460) (lf 117661971955796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7969930263337716285448) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 963886877550231636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550840499) (lf 864790089333997620) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470487) (lf 1130531058946473992) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 8560262109091584475156) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 7084360455804573614104) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998013082) (lf 12214403126) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 1130511270018580522) (lf 15101305037) (lf 15101305037)) (node (lf 3260743) (lf 7674737337554715590692) (lf 3260743) (lf 3260743))) (node (node (lf 4228112411) (lf 9150638986443679940632) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 117660629778496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 7231799291609604079624) (lf 131407277777063) (lf 131407277777063)) (node (lf 3416479) (lf 8191291226307494019142) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 1035927978913873974) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 1080958476085690412) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388905489) (lf 14362034262) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056439) (lf 7231790286609372577804) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1117010364661170262) (lf 1543675923) (lf 1543675923)) (node (lf 99517749035156) (lf 1116991671688036404) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571270) (lf 1130496974890811412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 8560036930209727168534) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 9150404799263056248856) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732417495893935505438) (lf 1116992771199811638) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123160269340830) (lf 1130512371275055172) (lf 123160269340830) (lf 123160269340830)) (node (lf 3539285) (lf 7674701309857208188966) (lf 3539285) (lf 3539285))) (node (node (lf 12953313433) (lf 7527082315773431414812) (lf 12953313433) (lf 12953313433)) (node (lf 44535120453641) (lf 963886874261880904) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 7231862342004387381256) (lf 66527500755017) (lf 66527500755017)) (lf 963853892469833752))) (node (node (node (lf 1677860873) (lf 12483387450) (lf 1677860873) (lf 1677860873)) (node (lf 95119165653132) (lf 8634040091381441675308) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107603027) (lf 16107044954) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 7453223273088327909388) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 15033171979) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 1008905279020679220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882073) (lf 1130493676758532122) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195163) (lf 7674755344256643710998) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 963853888912949272) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 12482838586) (lf 1581247) (lf 1581247)) (node (lf 15101272273) (lf 1130534361910591562) (lf 15101272273) (lf 15101272273)) (node (lf 3408225) (lf 7674755353052736733222) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 1116978477548503068) (lf 12013838499) (lf 12013838499)) (node (lf 99135754527527676485877768) (lf 1117019159478976584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 61030076801067) (lf 8560036922513145774088) (lf 61030076801067) (lf 61030076801067)) (lf 954848892238331932)))) (node (node (node (node (lf 1106053) (lf 11543863340) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 8633886968994110799916) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082885) (lf 9150621000632472748108) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143398363182) (lf 8560172030501967134728) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 42334217805837) (lf 136348770959432) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817455) (lf 819754094268170292) (lf 16174817455) (lf 16174817455)) (node (lf 121510599237829) (lf 1130485978969063432) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056315) (lf 7305658332095684329492) (lf 2056315) (lf 2056315))) (node (node (lf 7822122132367603810436) (lf 7895909108658213191704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705049) (lf 864791188845625398) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454570708) (lf 1130496976098770982) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3359035) (lf 7969903251635556663322) (lf 3359035) (lf 3359035))) (node (node (lf 10537361549) (lf 9150548914451132366872) (lf 10537361549) (lf 10537361549)) (node (lf 11953832472922519257092) (lf 1008911876090298432) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15570862244) (lf 8781280757807751200776) (lf 15570862244) (lf 15570862244)) (node (lf 3391859) (lf 7674755366246876266558) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 12080701492) (lf 1089541) (lf 1089541)) (node (lf 860169) (lf 8633913990591875072044) (lf 860169) (lf 860169)) (node (lf 6376005711) (lf 8855446078252865290324) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792527921232) (lf 8191327221019652587528) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 647215) (lf 1008922874092453972) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 864790090541957172) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 1130494775330652172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 7453178242589612261398) (lf 3318163) (lf 3318163))) (node (node (lf 118209782161559) (lf 8264952076524132401176) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124085) (lf 8855355989767643299894) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 1130522265135022122) (lf 14832738461) (lf 14832738461)) (node (lf 3424585) (lf 7969930278730879074340) (lf 3424585) (lf 3424585))) (node (node (lf 6375858207) (lf 6641602571436743295004) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 9150620994035402981440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 7969669054559328321544) (lf 135805726941383) (lf 135805726941383)) (node (lf 3383707) (lf 8560289158177139441734) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 1080963975456096310) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 918828888023990316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553310987325458780586000) (lf 123159664394326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 7969660049559096819724) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 128652189450330) (lf 10403094675) (lf 10403094675)) (node (lf 4228309015) (lf 8633995059783214399540) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061472918) (lf 1130488178931875862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 8191120063133374562326) (lf 3293455) (lf 3293455))) (node (node (lf 5972893705) (lf 8633913979596758794264) (lf 5972893705) (lf 5972893705)) (node (lf 106115691405471) (lf 126456051843126) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 1130525565414785092) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473751) (lf 8781505954281794551846) (lf 3473751) (lf 3473751))) (node (node (lf 15101075613) (lf 6863008536317934354460) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852101) (lf 14227767368) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098345) (lf 7969732104954111623176) (lf 8121098345) (lf 8121098345)) (lf 1053925884748972056))) (node (node (node (lf 79791760533807327459983364) (lf 1080969472745799744) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 11543461932) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 9150666047623862812768) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7969741114352389636108) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 1080990363735162982) (lf 86321931657363) (lf 86321931657363)) (node (lf 450613) (lf 8855446060660679245876) (lf 450613) (lf 450613)) (node (lf 66526426865737) (lf 1130507970409906202) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 8191327228716233981974) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 1080947480969412632) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 112162668904506) (lf 5570617411) (lf 5570617411)) (node (lf 1892579) (lf 1130531063778312272) (lf 1892579) (lf 1892579)) (node (lf 3514795) (lf 8781559997477323096102) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 15704342600) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288167125515646877738) (lf 7674611221371986198536) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1080949681804935196)))) (node (node (node (node (lf 1597573) (lf 864790093830291508) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 6863008545114027376684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 128656551526476) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 8191246156226359771144) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 963882479772155980) (lf 95118293049477) (lf 95118293049477)) (node (lf 131954281660588) (lf 837768491569725492) (lf 131954281660588) (lf 131954281660588)) (node (lf 990910679573217476) (lf 1130496974085505032) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056427) (lf 7305793440084505690132) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309060) (lf 6715389545532692463640) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638710399003) (lf 918834384642572342) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867454570648) (lf 936839989810561062) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3277119) (lf 7674593222366639472676) (lf 3277119) (lf 3277119))) (node (node (lf 121506572230797) (lf 10201284632) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867589) (lf 9150503900445091135552) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 7305577260705321746440) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408249) (lf 7969885260326791331908) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 864791193073483830) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8265006130714777223212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 126458065109076) (lf 7449731147) (lf 7449731147)) (node (lf 16175145169) (lf 8781650052977196253192) (lf 16175145169) (lf 16175145169))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 6863008549520194945170) (lf 9150449850652492824628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748119) (lf 891789699885613068) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 8560027923010472411158) (lf 3178761) (lf 3178761))) (node (node (lf 7895918115861830975622) (lf 9150395792063801491480) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575917) (lf 8265096208204882935862) (lf 4362575917) (lf 4362575917)) (node (lf 52232909938767) (lf 1130511271360757822) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178833) (lf 8560289139485441769508) (lf 3178833) (lf 3178833))) (node (node (lf 1826975) (lf 774704902646890524) (lf 1826975) (lf 1826975)) (node (lf 126458200121478) (lf 9150666030031676768320) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870068535266394278) (lf 6125012661583527231496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 819738704125280280) (lf 8560262142076933308496) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 188423) (lf 12214951990) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 131955757547606) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859763) (lf 5682272791614206427148) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1138778) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161687) (lf 7896161325630509187124) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106603593) (lf 1130507970141470742) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 8191210135125922136086) (lf 3227925) (lf 3227925))) (node (node (lf 10268893321) (lf 7896071238244798824472) (lf 10268893321) (lf 10268893321)) (node (lf 105015911309471) (lf 8633941019886220738618) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556769360) (lf 1130522267014070342) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440987) (lf 7969876236634862157862) (lf 3440987) (lf 3440987))) (node (node (lf 123158188507292) (lf 7084387479601361141788) (lf 123158188507292) (lf 123158188507292)) (node (lf 48933166948361) (lf 14362001480) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 6272640657369000624136) (lf 16712016103) (lf 16712016103)) (lf 10201653272))) (node (node (node (lf 83572078723204) (lf 116557292929096) (lf 83572078723204) (lf 83572078723204)) (node (lf 1433771) (lf 126455380754476) (lf 1433771) (lf 1433771)) (node (lf 1744981) (lf 128658296356966) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 7453340366678639755276) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 15435874315) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705079) (lf 9150620987438333214772) (lf 8120705079) (lf 8120705079)) (node (lf 53332287234073) (lf 1130517866014703642) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260711) (lf 7453223280784909303834) (lf 3260711) (lf 3260711))) (node (node (lf 102815008792731) (lf 8265060162915189489688) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 117660227125306) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 1130534362850115672) (lf 15772475619) (lf 15772475619)) (node (lf 3359083) (lf 8781587019075087368230) (lf 3359083) (lf 3359083))) (node (node (lf 1351717) (lf 10469720092) (lf 1351717) (lf 1351717)) (node (lf 128656552321218) (lf 8634031101774372962380) (lf 128656552321218) (lf 128656552321218)) (node (lf 1126030764498763946) (lf 7231979435594699227144) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 837764098019508268)))) (node (node (node (node (lf 1597575) (lf 1008905281637974068) (lf 1597575) (lf 1597575)) (node (lf 319525) (lf 8264961094718503436332) (lf 319525) (lf 319525)) (node (lf 121509793800333) (lf 8265105231896812109908) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080995317913796782) (lf 7969903241739952013320) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907278172292) (lf 1117004866834595916) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 8486340042399976734772) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573102740) (lf 1130514566271811592) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1711434936395595836) (lf 7969885233938512265236) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 84022336846697872777953286) (lf 8264916047727113371672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178115550791936065562) (lf 1035927976699035702) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002698) (lf 1130531060959739942) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178821) (lf 7453250307880231714852) (lf 3178821) (lf 3178821))) (node (node (lf 121506572181645) (lf 123155503644696) (lf 121506572181645) (lf 121506572181645)) (node (lf 954875284410613892) (lf 9150539929242110165056) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214755541699262988326) (lf 8191020976244990836744) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3187075) (lf 8560262135479863541828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 954863185621057590) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664867) (lf 954857684640268332) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 131955623329876) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 1008923973604081750) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 963869282075738164) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1130525561656688652) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178765) (lf 7453232285785140805654) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 819738701105381400) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 117659958689846) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162911) (lf 1130522266477199422) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391829) (lf 8560054953404329705510) (lf 3391829) (lf 3391829))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1035940071326974024) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 7969687068957837836296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 83572212432920) (lf 8781695132953935151192) (lf 83572212432920) (lf 83572212432920)))) (node (node (node (lf 1237127) (lf 102263910252602) (lf 1237127) (lf 1237127)) (node (lf 11611234469) (lf 8634031084182186917932) (lf 11611234469) (lf 11611234469)) (node (lf 131956429430988) (lf 1053968763756265562) (lf 131956429430988) (lf 131956429430988)) (node (lf 958549) (lf 6125012663782550487052) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 963869282344288308) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 936831193717538838) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7453367393773962166294) (lf 3277079) (lf 3277079))) (node (node (lf 14563877013) (lf 9150449835259330035736) (lf 14563877013) (lf 14563877013)) (node (lf 864796144299262110) (lf 102260621770810) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321425) (lf 1130517869235929162) (lf 15101321425) (lf 15101321425)) (node (lf 3244383) (lf 7969885243834116915238) (lf 3244383) (lf 3244383))) (node (node (lf 2885984291) (lf 102265050841116) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 1053965465221333064) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 7453232278088559411208) (lf 1925227) (lf 1925227)) (lf 837755301926486044))) (node (node (node (lf 352267) (lf 123154362794056) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 9150666019036560490540) (lf 11745452199) (lf 11745452199)) (node (lf 102762974708232082422267924) (lf 131957099724906) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2039929) (lf 8560262104693537964044) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 1117021359777448042) (lf 99516071190661) (lf 99516071190661)) (node (lf 532533) (lf 9150666023434607001652) (lf 532533) (lf 532533)) (node (lf 136903762043093) (lf 1130531060154433562) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244331) (lf 7674593216869081333786) (lf 3244331) (lf 3244331))) (node (node (lf 837756402579759242) (lf 112160387203096) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 15235342531) (lf 8634112156672061128762) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 6051162634893771505672) (lf 15772442787) (lf 15772442787)) (node (lf 3285391) (lf 8560289140584953397286) (lf 3285391) (lf 3285391))) (node (node (lf 12148056227) (lf 136349911810076) (lf 12148056227) (lf 12148056227)) (node (lf 128656485138570) (lf 117661435084876) (lf 128656485138570) (lf 128656485138570)) (node (lf 7584194667) (lf 7969849198544423469064) (lf 7584194667) (lf 7584194667)) (lf 954857688331354156))))) (node (node (node (node (node (lf 548883) (lf 1080958477897957420) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 810742496966901804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 9150593979034708475980) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 7674728314962298044424) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 131950455947336) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 7527091336166825705524) (lf 16040583343) (lf 16040583343)) (node (lf 121510330785989) (lf 138002266234954) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712122584) (lf 7969669061156398088212) (lf 16712122584) (lf 16712122584))) (node (node (lf 117110136348821) (lf 16644137080) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606745) (lf 837769592289312822) (lf 8120606745) (lf 8120606745)) (node (lf 123709622493337) (lf 1130514568150859812) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522869) (lf 7453340374375221149722) (lf 3522869) (lf 3522869))) (node (node (lf 33537051025421) (lf 116558433779736) (lf 33537051025421) (lf 33537051025421)) (node (lf 42336097181763) (lf 136351925076026) (lf 42336097181763) (lf 42336097181763)) (node (lf 15571108004) (lf 7674476113383164837896) (lf 15571108004) (lf 15571108004)) (node (lf 3482023) (lf 7674737340853250474026) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 1080962875944468532) (lf 1597587) (lf 1597587)) (node (lf 7046750217) (lf 7527109346167288709164) (lf 7046750217) (lf 7046750217)) (node (lf 990906280989720716) (lf 1117009263874228308) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13577312605488510992464) (lf 8191291192222633558024) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 385041) (lf 963886877818667092) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 7527136372163099492404) (lf 12148170915) (lf 12148170915)) (node (lf 65427317907527) (lf 1130534357481406472) (lf 65427317907527) (lf 65427317907527)) (node (lf 3252619) (lf 6125012669280108625942) (lf 3252619) (lf 3252619))) (node (node (lf 100615582834835) (lf 810731500642664472) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126002723126591642) (lf 918834385582129206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304989) (lf 1130512369530224682) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 7969885242734605287460) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 128653061865496) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 12885639232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 7305586267904576503816) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441021) (lf 8560226107782356140102) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 1035927979182309430) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 1116987273641525292) (lf 102816082649251) (lf 102816082649251)) (node (lf 62128917192781) (lf 8634085150467459645526) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (node (lf 12148048020) (lf 12080185396) (lf 12148048020) (lf 12148048020)) (node (lf 8191327264458147414166) (lf 1130514567077117972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 8781397859094644441110) (lf 3211535) (lf 3211535))) (node (node (lf 5972893719) (lf 100065759117336) (lf 5972893719) (lf 5972893719)) (node (lf 11732412989545260630046) (lf 12214550582) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967029918) (lf 1130514570298343492) (lf 14967029918) (lf 14967029918)) (node (lf 3359063) (lf 7969849215037097885734) (lf 3359063) (lf 3359063))) (node (node (lf 15101075615) (lf 8486313007608072929308) (lf 15101075615) (lf 15101075615)) (node (lf 57730333745223) (lf 1008922871206674504) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032807) (lf 7305649318299359805448) (lf 8121032807) (lf 8121032807)) (lf 1008889888475185176))) (node (node (node (lf 40133852274697) (lf 105562176553024) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 9150548925446248644652) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 16643981402) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 6272640659568023879692) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 15033524320) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 1035926877187555380) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332425) (lf 1130494776270176282) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 7969903249436533407766) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 1008889885857742872) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 918836584605384762) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764496) (lf 1130522267685158992) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440993) (lf 7969903258232626429990) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 10469572636) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 15435874376) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 8781397851398063046664) (lf 61030076604459) (lf 61030076604459)) (lf 963856091493089308)))) (node (node (node (node (lf 1138821) (lf 819754097288069172) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 8855247897879028072492) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301387) (lf 126457528238156) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 7453376393276635529224) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 1105992) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174817453) (lf 8264961099116549947444) (lf 16174817453) (lf 16174817453)) (node (lf 121510599237781) (lf 1130488177992351752) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007723) (lf 7453232284685629177876) (lf 1007723) (lf 1007723))) (node (node (lf 7822230220957885309074) (lf 9150287705672744402968) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 991257) (lf 8855301946572114755638) (lf 991257) (lf 991257)) (node (lf 1008925627905638552) (lf 1130507971215212582) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522875) (lf 6272640672762163413028) (lf 3522875) (lf 3522875))) (node (node (lf 14832345243) (lf 117657945423896) (lf 14832345243) (lf 14832345243)) (node (lf 117111747289283) (lf 1116998268757803072) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 5534689829625983565832) (lf 1892455) (lf 1892455)) (node (lf 3473779) (lf 7969903271426765963326) (lf 3473779) (lf 3473779)))) (node (node (node (lf 872488965) (lf 12080734260) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8855274919476792344620) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 9150593983432754987092) (lf 7449747535) (lf 7449747535)) (node (lf 132507192074449) (lf 8560262102494514708488) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370723245044590002182) (lf 1080980467862077524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8265006135112823734324) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1130496974353940492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 7674539171474529533974) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 8486313005409049673752) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 9150503894947532996662) (lf 4094124077) (lf 4094124077)) (node (lf 1008927826794610844) (lf 1130525563669954602) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195211) (lf 8191327236412815376420) (lf 3195211) (lf 3195211))) (node (node (lf 1302683) (lf 6715389547731715719196) (lf 1302683) (lf 1302683)) (node (lf 127008023044291) (lf 126456722931776) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 8191029983444245594120) (lf 131407143297191) (lf 131407143297191)) (node (lf 702645113813434392) (lf 8781650087062056714310) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 13221666949) (lf 1116992772206690358) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 8265060173910305767468) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901283135817486237712) (lf 126458199326806) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 8191020978444014092300) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 131950724382810) (lf 12013707411) (lf 12013707411)) (node (lf 3691307031) (lf 8855355988668131672116) (lf 3691307031) (lf 3691307031)) (node (lf 9076798001593970114710) (lf 1130493676490096662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 7305766419586253045782) (lf 3326223) (lf 3326223))) (node (node (lf 10268893333) (lf 9150422813661565763608) (lf 10268893333) (lf 10268893333)) (node (lf 106115691372719) (lf 128655075131446) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556818520) (lf 1130534361507938372) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490135) (lf 7305793449980110340134) (lf 3490135) (lf 3490135))) (node (node (lf 15101075609) (lf 819740898920677404) (lf 15101075609) (lf 15101075609)) (node (lf 57729796874309) (lf 1008923970718318664) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 8191093033839028895752) (lf 7584161865) (lf 7584161865)) (lf 1053925885017407512))) (node (node (node (lf 83572078723204) (lf 1116998270033264704) (lf 83572078723204) (lf 83572078723204)) (node (lf 4228243495) (lf 8634085127377715462188) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 131956428636256) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 8560036924712169029644) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516071190675) (lf 1117019160485757030) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421721) (lf 9150593965840568942644) (lf 3691421721) (lf 3691421721)) (node (lf 48933972287513) (lf 1130511268944838682) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 8560262110191096102934) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 1116976278525247512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644359235) (lf 8265096210403906191418) (lf 6644359235) (lf 6644359235)) (node (lf 1925347) (lf 1130534362313244752) (lf 1925347) (lf 1925347)) (node (lf 3359079) (lf 7969930279830390702118) (lf 3359079) (lf 3359079))) (node (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 1117024657037197384) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411765419) (lf 7969759126551875895304) (lf 131407411765419) (lf 131407411765419)) (lf 1116978478555529244)))) (node (node (node (node (lf 1138823) (lf 98965106786356) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 819749695013699628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301381) (lf 9150666036628746534988) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411994799) (lf 8560181037701221892104) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112710479093893) (lf 112159514902604) (lf 112710479093893) (lf 112710479093893)) (node (lf 16107700398) (lf 7527109350565335220276) (lf 16107700398) (lf 16107700398)) (node (lf 990910679573217428) (lf 1130507969201946632) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056379) (lf 7453367392674450538516) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 774702703623634968) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 954863182198407222) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454554264) (lf 1130517866820010022) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309887) (lf 8191102056431446442020) (lf 3309887) (lf 3309887))) (node (node (lf 10537312397) (lf 8634085116382599184408) (lf 10537312397) (lf 10537312397)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 7453151213295266594824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 8560181070686570725444) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 100064618414134) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8633941012189639344172) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8855491114249139077204) (lf 6375989319) (lf 6375989319)) (node (lf 132507124957392) (lf 8781695088973470040072) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1433735) (lf 14228217940) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 1130512367516958732) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 6272640665065582018582) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 98966247473176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 116560447045686) (lf 4362575901) (lf 4362575901)) (node (lf 52232909938719) (lf 1130512370872401982) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244369) (lf 7010528451209908797478) (lf 3244369) (lf 3244369))) (node (node (lf 10671579287) (lf 8486276978811053899804) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575395639430) (lf 131954281152576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 7305604282303086018568) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 837753102903230488) (lf 8560289163674697580624) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 319495) (lf 102263641669690) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430988) (lf 136353804124246) (lf 131956429430988) (lf 131956429430988)) (node (lf 1728691) (lf 7231799293808627335180) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1035951068658057312) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8265096207105371308084) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882133) (lf 1130511268676403222) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 8560145016600784257046) (lf 3162391) (lf 3162391))) (node (node (lf 14563877015) (lf 8265006119719660945432) (lf 14563877015) (lf 14563877015)) (node (lf 7084410014100092207262) (lf 105565599039546) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321437) (lf 1130525565549002822) (lf 15101321437) (lf 15101321437)) (node (lf 3473755) (lf 8781532975879558823974) (lf 3473755) (lf 3473755))) (node (node (lf 123158188507288) (lf 8633913981795782049820) (lf 123158188507288) (lf 123158188507288)) (node (lf 57729259970569) (lf 128649974726728) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 7010510420318724866056) (lf 136905372803303) (lf 136905372803303)) (lf 10201686040))) (node (node (node (lf 10201669766) (lf 116557561364552) (lf 10201669766) (lf 10201669766)) (node (lf 1433767) (lf 8855491092258906521644) (lf 1433767) (lf 1433767)) (node (lf 48933972254741) (lf 131956831289446) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7969885229540465754124) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283283) (lf 15436177510) (lf 117110136283283) (lf 117110136283283)) (node (lf 450585) (lf 126455917625396) (lf 450585) (lf 450585)) (node (lf 66526963769369) (lf 1130522264061280282) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309863) (lf 6272640667264605274138) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 8486421091800106762264) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 1053944574500356154) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1130531064717836382) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 8191327237512327004198) (lf 3391851) (lf 3391851))) (node (node (lf 3557138469) (lf 123155772080156) (lf 3557138469) (lf 3557138469)) (node (lf 112163810721930) (lf 9150539935839179931724) (lf 112163810721930) (lf 112163810721930)) (node (lf 1126030764498567338) (lf 7305766411889671651336) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 94567060275244)))) (node (node (node (node (lf 1204363) (lf 1035926879670681652) (lf 1204363) (lf 1204363)) (node (lf 2617548809) (lf 8633895976193365557292) (lf 2617548809) (lf 2617548809)) (node (lf 990906280989769924) (lf 8634040113371674230868) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 131957436268718) (lf 8191264170624869285896) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 918820095354028164) (lf 1117004867103031372) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3959857203) (lf 8855274923874838855732) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1130517864806744072) (lf 1761367) (lf 1761367)) (node (lf 2056413) (lf 7674755343157132083220) (lf 2056413) (lf 2056413))) (node (node (lf 84023517438318590189256710) (lf 8633850929201975492632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1053942375476953142) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 1071947978631921702) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195205) (lf 7969759141945038684196) (lf 3195205) (lf 3195205))) (node (node (lf 990878240020267148) (lf 9150620972045170425880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 8781316786604770230280) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3219847) (lf 8560289157077627813956) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 963870384875814966) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 963864884029227052) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523156041) (lf 136353669906516) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007699) (lf 6124985642184786214924) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 1035945571099918422) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 98962086887476) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1130534357749841932) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 7674593214670058078230) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 8264961083723387158552) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1008906378532306998) (lf 1564735) (lf 1564735)) (node (lf 15034212566) (lf 1130525565012131902) (lf 15034212566) (lf 15034212566)) (node (lf 3424597) (lf 8781415882289246978086) (lf 3424597) (lf 3424597))) (node (node (lf 14966841503) (lf 94568469331996) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 1053954470104891464) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 8781343808202534502408) (lf 1908841) (lf 1908841)) (node (lf 918817896196046872) (lf 8781695136252470034526) (lf 918817896196046872) (lf 918817896196046872)))) (node (node (node (lf 1368199) (lf 1053944576715079738) (lf 1368199) (lf 1368199)) (node (lf 11611234445) (lf 8855392013067104190508) (lf 11611234445) (lf 11611234445)) (node (lf 16107962577) (lf 15435874394) (lf 16107962577) (lf 16107962577)) (node (lf 958517) (lf 6272586616372495335436) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 8265105214304626065460) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348761) (lf 1130517865746268182) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293463) (lf 7674728322658879438870) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 105563317338136) (lf 119307280490633) (lf 119307280490633)) (node (lf 864796144030826654) (lf 1035930175722291258) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890961617) (lf 1130522267282505802) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277151) (lf 8191246172719034187814) (lf 3277151) (lf 3277151))) (node (node (lf 2886000675) (lf 9150449837458353291292) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1117015860944044104) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084363) (lf 7674593206973476683784) (lf 61030211084363) (lf 61030211084363)) (lf 85770967253020))) (node (node (node (lf 614411) (lf 123154631229512) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 131952938975276) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 136355146301546) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121032793) (lf 6124994653782087483412) (lf 8121032793) (lf 8121032793))) (node (node (lf 117108257235077) (lf 15704580202) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362510361) (lf 131953475846196) (lf 4362510361) (lf 4362510361)) (node (lf 119311441764505) (lf 1130534358689366042) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260715) (lf 7969741122048971030554) (lf 3260715) (lf 3260715))) (node (node (lf 837755303000948874) (lf 7896161310237346398232) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161633475) (lf 126456320278586) (lf 14161633475) (lf 14161633475)) (node (lf 15638225061) (lf 6124949611188743929864) (lf 15638225061) (lf 15638225061)) (node (lf 3309935) (lf 8781650069469870669862) (lf 3309935) (lf 3309935))) (node (node (lf 99517413499013) (lf 6715425585324827770924) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 1053954470105006156) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 8560145008904202862600) (lf 7315742797) (lf 7315742797)) (lf 963864887586111532))))))
set_option maxRecDepth 524288 in
private def p28975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97412850f5809a078410350f381920472878c4670a66147a877c05f20d143b613c835ca1d7183c83990d50ca219148754cc384ea094a410c6950d2e20823e6c77d0dfd1dee2ea86848c1f1f346619015191e421c86a86510c8a0b8c86a86510c8a43b43e68cc3029e1a544d390d50ca21914170806b0f9a330c0a780cb00ba33b40298229045a05340d88ce519fa33dc09a81e1093e12e425e821519f633c42c785a5086e0eac67f872304e61e4c3bd860ea1db09dc1704bb18e021d84361493184c60a423e6c7cd21aa24c417e830521da2ec285cc08104c642e2876c6510c8a055c875d08705c52ec606f869f0c8a1a5432784970d0e30e45d880e7039227e2498c0df0ca20b0c34a8afa904307a413e82528f9b037c87486450d2a2084181830505761f344d28ce50d0a4334647822319ce09dc0f085d50429208634a88211262052403b8c8ea1d3194416146ab8e02002c3b086aaa1cf09dc10950e58d3a1e543d287a2a1c7133c0ab84c4a13b02d484e50e18c66187a359c6b30e8541a613b9068a1ab438486a47538f4a1d4a870c69521c20be463f50e18d2a240463186510c8a1a5c17b82ed0d0e269c57d85030a160b0c629853f18d603bc07c853302fe33ea86fd0990df91e5e3cc8796a1bb1b34057473d8f4a1cf286dc0f90585436617190d786c63fac34a90d506822eca86ac695169d01c601f805b00e141ce0db90728f431e8434e50d399d6179c67950d182aa01d27f1cfe3191d41c60589070a19f02bc84486fa8df31e7437c50cd808601d2865c6951a52407469350c98d2a0fe420883ff005e0242863c13f0239431634a8c9d203a326a861c695086a10e4689901d1a2132de02a80af212a0492386c7ad0e19104634a8087203a0fe465b84111aa543062508c40a17f1a5c328864503660b941b050bd9a26165c6a846bf8f3e1afa656cd1720f232b27e7c69519ce33cc2cb901d19e11e2e321869d1f9e1e2a85dcd53098635a23d3c7a70d3942e6024809ca16f1e7c37d50b5810200fc04e50b38d2e2dfa858c69f007e01040cf50af886a10e46a846af8e5202bc35786cea15b1b2405750ab9a6219fc69650a98a86131283cc0810d2a41e2038c13d00e1429e1b584a90759429601282528987130c2a350a38bce0dac28d83f0a0e7020c839501580824052850d01d1aad427e0218fdea13b0104037509b808201d2849d093015d42663c986daa12f017c03950958db61e4c36450938d96404408e50918346069c670508f80f601f4675508d8586081a845c081032e41c27f4c79d0dad340e6818c91077e34126a7c1a3023906360c690808d4f0ffc34a901d082a10446ad8d4f1ade0164215836907721a8c6bc85430a8e152424f8fe88d4710ac02c81a7015e1b1436486a30d4e1cd4391844d0a660e92844c79f0d8d421e0d9869704f20d941ae508582a201c2841c03f00e5420634b817d810605f283fc0cb02651b4e3cf86d2a0fb00fc83dc15500e141e620883f8a0ef3f746b746f7810e0ff2356c6ad0ded41d614182e48eef1e943bb50738d2e034c0c05071808e0272837c695086e10cc836cd5b203a3592835d06300e541a60f08212a0cf017c14181e104291e1631486b18d621e12832c2790525418e3268043008a162a830c0150052081a82fc0451fbd417634b835b810606021acc35b01720d6282dc4f30892172c81550598a52125282bc4fd0d0d07ae0f581ed0cb11ace359879aa0ab04b417250538cc61714340418982d20622828c0f92081413e33483a10959410615182c28aa31a742a890410f4541363398686a017402c015504b8a9e197423187670e7e11ea824c6710a061a1a823c0f9208b0a9416150438a9a1cf4820c7a50ec940fe152903d82020b0a377c6ef0e7f1e6439f503b80d6138c6d650398bae40de3378684a06b1cec3a8c7ad0ea140ce39d87478f5a1d1a818c28d017540be33684df023612ba816c27d049940ae340854d20531e5c3cc8766a04f197426a846308f1409600880270739408e0f281e3064d40861918327010a078c13f824c80eb016c03a501f86f20fda80ec08706f20ff280dc14f0196042a1e3c3c71c4a0f0c70943c7a03238a41e38e10864f1a5c19347118f3a1c4280cc3d90782385a80bc061076619d41d8501580b6056c03850138e4a40463be86dca01f0a94160500d836a150a805c1e503ce1962804c0610765401e03083b0a00b021c34a83fca00706c40aa81d0a00303442394fff8a4a108a7fec66f0d11114621484509ff7009c1ba837702260afc32c4ff9836205540e94ff780b605840384ff582ba145a7f9c14f1fe3032c0864fef8a4a109a7f6c0b903a93fae34a869717053fa61d2844d1fcf1c843ce8734899b09ec31043f7810e0fda263c4cd0c92131a7f2c5630d413f8e64e851b1945155e0da81d30aae1a827edc08706e63f6a7f0c06106e20eca7efc05b00e53f760da855d0a853f6e20683f69fb311bc238865705823f5e10281fd00553f5629686a09fa71a441f585ff1fa3147434e87511f9f1eb43d04fcd83d2092a7e5c2590e0b1a7438287870f513f2629286a09893195c32481b703720b8a616c69107d6148206dc0db02f530866108c2d09ae3122610c4dd09d230827e3c46b08da00aa7e2c6050c593f0e348853308ce1472340c65b0d013f062218449180d) (ReplayFast.packedGroup 6 0xff488f83731a690b568938737035e44bc87c908f034202d4029833f19ae02bc36386c90d961e7c3c9877d0dca1bec391875f05aa458c0d881b5199232cc681816d22ce001406380c9046a330412a91652116333c12b8ca89a0706d40d8912f21f202c40298695063234146958cd31a5e34a41e284a907fa0d9c1d24cc98d2e2de418c8cd31a5e12a429d4cb3830606bc89790f9211e449c0d080530e6e335c0579163036a06c416a86cb0efa1c5436487930e461b1c3cf86fb0dca02d40b49167196641c488e8cc9226e095411a8d0303ba333a89bc0b10d3e1a5404e80a3002a012c1fe841e9993193c322839f099e1a5c66491251951447687c8cd720d2444e1648346a0e3193c322839f099e1a5c0448185199244946604cb3816a02e40d0912f035e43e484791270e6e335c02980af22c606c40da916722260b5436487930e461b1c3cf86fb067e02c434f869522ca45a48ae913722be340c12a9071196644742114d03835e44bc87c908f046a08e40ee8d0b1a12179c6815169816a02e4897833f21f206c48b2808904ca45a40e38290a2d302d405c912f073e1cdc0d790f9211e449c0d08cd7036200bc0da91672226193c32284cf05aa45a41e483c51ace35240ae84910a1d45a60d7912f21f2423c89381a100a61cdc66b80af0d961df438a86c50f3a1ad4036813d03b20d8c1a251678c9e19141cf84cf0d2e334c8928d2ea2cb194432282e320d1458e8938737225e06bc05c80b501621a548ac83fd223e0dcc677516187fe0fe289bccd31952333c83881dd226d457e058869507f2027c65c851b1979457689790f90e6e335c89381af211e068405c80b5009e011c6579113196544761b983fc85ab06bc89790f9211e449c0d080530e6e335c05786cb0efa1d7c16a9159223a341469444a7894e1e2a88ec73705aa45640d7912f21f2423c89381a100a6335c05786c70f3e1bec18c911d046a09548ae511d8e6e0b548ac8319035e44bc87c908f224e06840298cd7015e1b2c3be8715073e02e405a81db21f2335c3268645042a084c2d982c90c6a44741a1515d8e6e0b548ac8319035e44bc87c908f224e06840298cd7015e1b2c3be8715073e02e405a864d0c8a0a4c8ae86350b65457610c829105920d8c1a1511380a602bc365877d0e2a1b243c987230d8e1e7c37d83bf06d20e9c2c782150432076c164823522260d0a664cce1199232f4064818502d9456e32785310c8a0e7c267869716f22dd428d84a919b5456689790f9035e455e87590d319fd0fc62f383f09a0b06840d881b519a634bc254851b0a75335e1358d0485ab449c39b81af225e43e484781a1017202d405880530d2a0f9c1fc83fd081a0b546998d2504e6447c05742d58052449c0d7912f21f2423c0d080b9016a014c13580af05aa447c6778319036214c41cf86450d2e193c267912519ad447e36487930e460d9c0148053077e447c1d342d5835e44bc87c908f224e0684029826b015e1b243c98723017202d40da911f05a9449e39b8439086e06d46bc4737a25e02e4058864d0d2a187c88d86330e6e10c42158d5d07fa0dcc2c247378d2a02e430f86330c4a188c2c7912f223606bc87c908f034202c40299127045a34c46b6826b078a02bc39b86c9089e1e4c1ff872307f20e9c1b58d628e6f1a5439b87390f261c6439186cf074e02bc1b3836b04d60ff46945127a25e446c11681b31a8144860da81b31a7d178e2f38b828bbf1a5489344ab84d60c64003800902e60fbc11d42d58162014c34a8d61203a0ff46ab836706e64482168c2d505a21e2a252c0c90a36178c2ef81730a760c5c25584a50f15455680e8d60a15f42bc6ad84311ac9454e69f81bd19a9454636280aea29f41e469c512f836244ba8a6d10119f9452e1e28452a293452413882731a1d4526690826f1a8542868508d60a24344846a6514783c6087c6845145a1ee087c67251439a560ed422f86350b6945062cb9120a27f179c631513d8bce2dda89dc0c10c66337a897d12f04463342880c0b90d2a440288bd117015d44e62f38d22a25f088c897478d8f4a1e34321513784aa08d289ac635052d44ce0da8cfaa25f045c0d780b90162194432286950d2e193c67390bf036a0ba46878d1b225e44c428d8d13203a0ff468884cf005212a41298d0d06322dd2898c697168e0d045bc512f836a346c05c8117217e343c328864505d206bc67386950d2e193c8978d0d06322c2c5ab8b79038a146c4a88d13023640742678b74a25f06d468d80b9022e42fc68786510c8a0ba40d78ce701621a5434b825300520ff4689851b059a2d1a896c49f0a9214fa895cd3321ee342a894c0b90d2a10c421a8d571af2449e2d786229a0b09cc6994d038162014c03186951a0e40741fe8d0506ce0dcc2548d03074944962548b74a2470b346915121877e0e9a88fc58f042944761b18296a23702e488cc6950b4a188a837c43b20dd445e36591158efa1c52889c36322230954148510f8192068c03e831905a605b4879910da1321b9a844c00b015e422435247018ec21c02885c27b0c45441e8838cfea1ef078c87b510980ba06f425c8134a20f0c6469947298e321ca2882c631052d440e04086950d2e097c12751018c62187a130c04904c243fe0f18206a1fb1b1c05750fb84f618da87cc085104143de34a8697010a)) (q (ReplayFast.packedGroup 6 0x3104697912f034a42446598d3ea25f05bc6b0912f21814496214805306d64492897c6950c46163c21480c100f6014c13580af0d8e1b243cf87930dca1bec39184ab2252355c2ef85a31a36089c6bb512980a644961e283a698831a540b78697010a310288ec6950d2e31064108c40a1c30fe41fe83ff06ce0fc20b7c27b02dd43660d3807b00a6030421683f1015e351436283d10f3a333e39a844e8ebb1a54851416f80ce1a54851816e8de71a5c5b2416f999e351c0338695214605bc135875d0a36069c03d80530d2a449c6ae80c1085a02bc36286c90f3a1e4c39a87230de6187c31186250b1e446c6a885df1a260b4c0ef820a82df146c34a90d902de2dd6043801d07f91d7634a90e100ba019c0b7826b0eba146c0d3807b00a61a546ae80c1085a02bc36286c90f3a1e4c39a87230c3e188c312858f223635442ef85a316e9446e21680c100a60f142298533075505be28d90d90d4605bc86550d98d2a1a5c69480a9810a208405450c1a10e34fa851c08707fa007405d4d478d2a4382667c51b1973421c69c4cb386c20b6c1118d1a9883094c8a38d1a96eb358c1138d128ebb021c05d46cf8446344a351c697010a1a5414085e584a600a41fe44198c9a191434a808510420a0430f86230c5e16e20b7c51b00ce1a7c34a8697022e021c1fc83fd07fe00a41b38373084e02240b783f105aa0a0412943f180f603041e286a282df099c05d41178d2a1a5c694808510420a04054c2531a26078c10f8d0680cf1a5405c81af022e02f40608067195633d483c90e122b1019e08b80c1017a44bc05c86950d2e06cc0da816f08220fc41688067015234fc6b08d79063244f2054c3f10d2e2de403380b9225e045c060816f05a20fc405e8411036a06cc0d886450d2a193c18c8cd51a8634e42f380a90992430469e40a9836602e48978117018205bc16880670632350c05e84111a72179c6588d3b07e21a542b28bd708b2117c20c86351a6a0f5c6a04067a25e05bc1f890f9016a349c0338bdb07620ed41b885a91a4a0f5c6984067a25e045c87c81b51a5e06c466980c907e202a40d08053093e14ec3ae8bdb0f26019c36d811e87e3045c05e80c102de10440da81b3036244bc87c86450d2e193c660873707e20c642f28d610d9e13246af84a116e91b3e0b781b5225e045c05e80c10366330420885e51972357487c873706321a5c2b28b6508b2117c20c86351a8e0f5c6b145e582de06d405c912f022e02f406082d1224243e439b81b319820c640d883f10ca2191434a86970a36179c2f28d71028a25340e290d916a9179608b80c1036a35a405e8cbd0d2a1a5c2b28b6108b2117c20c86351a9a0f5c6bb42d18d2a187c2ef86331aa505be0da81b30362045c06080bd225e43e434b82d102de17943678b5b86322de2397cd790952338a367c64f0c8a0e7c26786951a7e33546a18d3b196212a483c8cb3188117963278645073e133c6698d2f095231120b7c64f036a19140d8839f099e06cc08b80c1017a44bc87c82d507e2129418c86cf02de1792367c6cf197a41e46b446cf8d2e4492355ccbf20f235ba2f2d15b1ac105be89790f9022e02f406081b505aa06cc252831903620fc406482d1014e06bc84780b906d6146c6bc8cbd0bce05bc68490b9038624c2252cd3f1a7632c428d914e87e3449c654907919bd0b566978caf1a56146c83c8d2885a344bc87c811701821a5405c861f02e206cc3198d3b063206c408b86950172187c89d912f2236193c0da8645073e133c06086971ad235b425483cb16b505c63198d2a82df014c01981dd0d5608ea08bd12f035e02e434a811702de33c480e85df22b105be08b81af225e43e484781a10172014c16881b1036606d48368ccf015e1b1c365879f0efa1b9437d872f0ebe1b3c2ef83f102de05c416a43f18d2a1b3c80e84a50bca0fc40648173063244fc69c45e599c617946a144a58d1a1a546428d232196334c6978d33019205cc631833109491b3e66c8d271a6e1796064831902e505c60b7817101920c6466a43f199aa336c25583f0868b1b3c05742d1822e06bc89790f9211e068405c80530d2a06c40d981b5198241b439b8ccf063202bc36386cb0f3e1df437287152146447480e9121224e0b44064816c85a30c6434685e31ac2321c28c8feb068a0d1c2f085e5066e0b422f1c3190d2a1a5c2f1512799c2146c66d51219af2146c664511da1f21cdc18c8cd9059a0d1a851c1af225e43e484780b9022e06cc83681a100a606d466780af0d8a1e7439a80b10d2a187c88d85df0c4a18cc6ac8d571aa60f7428d844f22c23542838cce3086a336a836d06d04d609b469b85df1a8541b687c8d231a4e177c66b4d05a19610d46994d03845a3562667c0b90d2a333c8378d5722524552667c6950c3e177c3198d57085a354a664c69520d9330634a8d371a7e407428d8d388e6f432c28d8d2e822f06bc89790f9211e06840298737224e045c67f8ceb22c609b40574cb38bce34e216ac0c919a5045e08b82d50e6e0e7c89790f90c8a1a5432781b3036a44846918d431966335426784a91a72179c28d8c40822f0b548938737035e44bc87c908f0342014c08b81bb22a6348c6a1826d015e1b1c3cf872f1966428c69c4cb3835e44bc87c908f224e068402982d50e6e350c691826d015e02e405a80b10d2a) (ReplayFast.packedGroup 6 0x1ec0d28053015e1b243c986db0d8a1e7439a803300ce151c24f868d0d9e1dfc22880a91aa2130c66d46cf80ce150c2a486ce8d1b019c2a3849f00a6356c34684b70192047c0a28d748d9f09dc34a82d10bbe187c312863108a60f746ac44518066019c2a3849f022e09ac03d81a500a602bc36487930db61b1c3cf86fb06321dfc0ef823b07d602a4228868c8d9b42ec66f445184f61142346cd5b0986338a054c1a500f602a2228c053015e1b143ce8735067e019c32886450d2e11442558d5b00c2130c05d82e919c60b4c41944ab8d2a187c3198631044e35b2228c0670a8615242a3869508a2113431283db0c3e35d425b8d5a86db045c135807b034a014c05786c90f261c8c363879f063200cc29880670d1a12ac2f18c870a8e150c24f85e106da0e922f0c3c9078a357c2ac8d5c86db1bec372807b000e00241b6816d047608d419e85e11fa112ae08b826b00f6069402980af0d8a1e7439a803300ce1a5437982770956359430f8d470a8618946ae8549229512ae08b826b00f6069402980af0d921e4c39186c70f3e1bec372803300ce12ac36786cc8de70e7c32686450d2a1bcc6b28c8584f6187c3118b858c6216e2379c11704d601ec0d28053015e1b243c987230d8e1e7c37d86e50066019c25586f30d9a151c2a1827b093e35bc1d2855916ff0f246ba46f380ce014c367c3c50de60e92366c06700a61a542a38543093e0e941d683c90b1e188c6b785591ae9106602983c5074a44b42264117834a00cc03d86950d2e045c04383fd0052106466183e7219610ac7ee8d2a8833021c34a83fd00521a5c6618067010e1a541fe836707ce014c86586cd0e461e4c36480af04ce1d7208bc03300ce045c3678419087242bc68280611043021438ac275017510663678273034a00cc03d806700a602bc36487930e461b6c20c90f91a521c5469384c319a6151c064849f096e047c0a28d2c8e2b43e41b586cd80ce014c2a38543093e0e941e483c50d99106636780330e2a10623bfc06700a634442618cd10a8e032424f84b7023e051468c471d9a32156468b4715810a019c34a8697062f09d418b441984e601ec0d28053015e1b243c9872300ce34a468687151a4e130c20c8cd28e2b019c029836b0b2e0eb4379c49f0a8d1b3e019811702e110662a380c905a6127c65b41719a6602144108d21043e44aa08bc0670d2a150c2a486cf21f20a142ef861f0c46349c20c86250b4a045c698872107961e7439a845302e11b3e033816e88331b3c6a88d27085210646a946cf873e10c42158d290832357208bc0670a8e127c2a180530d2a045c1b583ad074a163c1e483c50c460a04366cd2b0ab234b20b7c547093e069403d864d0c8a1a5413d861f0c4618c42dc8061098602ec0428d291a1a05c4669826f085202a606482d3196d00ce01980a902de430418c86cd0de505be01980a902de34ba366c695203a355c1df83c51a9a3f6c6b4416f810e09d488e40a982de00cc6bc8d61015202f465e90871a7e0fa469785e706321a5434b806916c11a9e2de84a58b2e2df21f4c275220502a60198d61218205bc0198d79015243e42f18d2e815305bc0198d79086a01ec0d2805304e602bc363879f0df6346c0548d2f0bce0c640ef823a815300cc0b78d79086a01ec0d2805304e602bc04286c70f3e1a94362879d0d7a00cc03d80530d2a1a5c13a9103049e094c65e825503b600bc049808f07d2059c005403381521294019460d84ee1d722f2c60b17d914668438d3a894b09dc28c4033806602a40b785e50c1a1a9c05e80c104f21292353c16f015200cc2f2860d010e1a541fe837306ce099c83781a700f6014c05786c90f261c8c13c816f06de014c6608d0f228234d2306c0870d2a0ff41b9836707f20ffc1338645203a19342de906f034e01ec02986970632183405780bd018210443558b7f0b2e32b2306c2670c8a19342de81a70d2a1a5c365877d0e2a18341a38b7f1706182c5c290d90412344468b85910c6a3472306c6cb0efa1c548978d208bcb02a428cc0670eb9129e2cb83f1a10e343a019c03307e243e48438d2287e30b5413a82d501521a5404386970bc90dbe8438d4285ab088c6864033806609dc16a43158f3a1c741c642d5806609d405480870d2a00cc1fe836707f20ffc133816f0e6e34cc1f88315017a0b52019c0a9010e05bc83781a700f6014c34a836f0066017c87c873719ae02bc2538fdb1a4a447c1fe44a7a1f2335c043869521c234aa1b7c08700ce1a5434b80bd01820b5418bc253003602ea019c16f067e452434a80a9010e41bc0d3807b00a61a5c05786c50f3a1af401985e50629024e0178092862b05bc837807b034e0cfc8a48053015e1b343b0877f0d921e4c39186c50f3a1af432286950152407432685bd010e146434686970e6e3214686859718ea2dfc3068169062e0c542fe836f05aa00bc8b0809086df014c1e2912907560dbc2534033810e01ec03386950d2e34cc127825304aa00a40f183fb1a160ffc3538033012632fa054c51b01521b3c05482770a3632cc69483191a260b2c19f86510c8a1a5c1708b0aa25f0b2c1a34cb384ea02a2367c2791a7102a628d8067015234a4367805f19721a5c18c8865017502a634a8697015131061658d1282df019c0b7827b0eb905be13d8d4704f605bc6b480670d2e))) (q (q (ReplayFast.packedGroup 6 0x6405d42d58066019c16a833f0bbe12e4678433f8d2a09ec30f863100660cfc041822799ce089c67e433f85a2018421842d58d2a09ec22885390c3e1894311858f05aa09ac03e803300a60e7c21583c505a20cfc25580af07e21b14364879d0f261cd4391911b089e33ec6b083ff01060fe229cc03300ce02f40608cbb031a33d216ac03300ce0b5487c8ceb0973020c20c44118066019c34a869719da348c04184b885ab09ec03382d100c2104416a44b9a14a06021f8c03321d60fac1f844ab835206b4670907319f50fc603f83c500a61a541f880af0b1e1b1430d879d0c4a333a253cd2921ee341a1f8c05300fe1abc89241179a1e0dbc32686450d2a16f469b859718b900ce08b803300d22f6a1f4d131174d0dae18c82d3160d0cfe1e2806700a6151c2a1849f0a920fc20b8c403112d045e08b827700be00cc03388d5017505be0d281a71a7d059e34b8b5a822f421c08b816f1a7600cc033869508a20dbc0b38d3700c2407469c8171017609d41f441718d2a021489c88cc82cf0dbc0b38d0e82df045c01980670ca2191434a8171067e05bc1b586e5203a130c174907120ee430c1b6c2d3168d0dae03385430066059434b839f087242bc6b7875d1fb6156413a836d220e2d7219fc695067e41bc6bc8439086a4554253433f8d2a0b4413d861f203a18cc6b484331ab905c60d28117006601ec033805302e205bc8a480af0d921e4c39186db06d60cfc3bf8171022e069403d805300ce00cc0b79149015e1b243c987230db60dac19f8547093e14c40548fdd0d990dae0338547093e150c0298d6f0d1a15645bf836a82e300cc033869702e22de446984b882e3069403d8053022e12ac8a480af0d961df43af80330d2e05c45ad806100ce14e44108d2e8a7301840d284ab0066019c32686450a76235429c849f0a9202ec13a914282e300cc033864d0c8a16f40b884a689571a5413d861f0c6612ac68b4171828a00cc34b8b5b02e1059e3268645073e059a2f0c08707f105be34a869705a209ec030901d017605bc28cc31910b9045e08b82231a1d10a634a842d0852428208bc1170066019c34b84a700c2088c5bc84b991aa0c6438a8d0c894f1a5c5bc88d3063220846934411810a02ea1f4d13f1a450dae1cf83a507560d9c1b59005217a35920b3c5bd028b165c62f4117878a2f6c019c033022e051406083e8828b0514019811707d105162088277210e045c0b38411094e0dbc217906d0289129e34a82850bbe188c2d28d028823045c208836f085e421c8a4814582ce00cc0338547093e045c03d80531a6e130c25b8cd51a7a03240d18145089b02bc84a811e8823045c21e80670d3e1a54168827b00c2407405d861f010218c48438cb10846350469c840307ba21ca1facfdd1a750fc614283f082cf00cc08b83e902ce019c30681171972014c01980670a8e127c2a1854902ce0f14215836b074a1c843ce8735089a0fac34a890108310fc621586950c3e188c312858f07e1059e08b803302ce0fa67ee8518867f10e41cf80670a8e127c2a18053067e0d9c1b59005217a17841d5433f8872019c2a3849f0a86014c1d283ad0792165c38e4167822e0e7c168836f094e014c01980670a8e127c2a18549022e0e7c168836f078a0cfc1f484390c8a19342de807b02ce42ca1f8c3ab1fce114a1f4c439073e1a5436286c90f3a1e4c39a8723089a0e941d583ff06ce0fd485e433f878a045c1cf82d106de10e401980670a8615242a3849f00f6014c1b583a50e421c8c3ce87930e6a1b2422683eb1fd6059e0b580af04e20fc208bc03300ce045c05e80c107d20c6425c808102ce10642088fdd067e14c432886450d2a1a5c6a98d5d21761b3468b806105d20b4c3678b090bce35ba0b3c033022e02f406084b901020fa418c80670c9a191434a8697073e150c20c82d102ce1aac2de907907f2345c20a855b0b2e0db45af441980be106225ccfdd1975059e1cf82d11fba35746b785e702cd0fa67ee8cbb07d234aa168c64d0c8a1a546424167873e193432286950d2e1a9c68b411785a2045c0b380870d2a00cc1fe8067003a1b3c25c438d8d6e1e7c38f838c89731a5480e83e7199210bc3724167822e0b4421c842b02ce021c34a83fd003a10c603386ce86db0f241df8d4a82cf41dc01941178066019c16885430a8e127c043869507fa0dcc1b383f907fe045c13581a500f6014c05786c50d921e743c987350e461b6c1b681670c1a1dfa20cc2770175059e16880870d2a00cc1fe8373203a019c2a183f907fe0d9c2a3849f022e09ac03d81a500a602bc362879d0e6a1b243c9872306da351401a86c70f3e1a9435e854903be02a40058cd902ce12e48648d5507b611321b6c05308320e941e483bf1a9615646a442d1822e0c64019806706da10c41688d5109861bec2ef8d65085e3f746ae45df850a177a37dccdb067e194432286971a260ba4379c2d316150b46019811706da10c418c843508520fb43799077050a0b42379c0670a86151c19f853100ce194432286950d2e1b9426184b705d2435c5aa81cf1fba253436681451acd1b967ee8d528d9f09ec05d4431873e10c421590af1aba114613d8d4686db045c13581a5006601ec0338053015e1b243c986db06da11442f18d510986336c2a380c9093e12dc08f81451abd11461b6811704d6) (ReplayFast.packedGroup 6 0x22c6948117822e094a033c02d036a019a0b5c03f1fbd059e02b910e80cf1944322816f05d2019c0a2839f005a02e405886950d2e059c12981170066324c6468fe306d9059e110831902ce05aa110cd0d19a60b4c1fa416b8d2a1a5c5848b070bce4482033c02d0ca2191488080671a26358c0d882e919b605ac11084a682d70b4c045c69706322c2a033c02d0d2a02e430f80b10ca2191434b816f05d2019c87b824f051e0fa40da851b2202342468d82211aed019e01681b50ca219140b782e908a205141cf802d016a00cc34f864f00ce05c41f48fe30e6e022c01f831902d6107c1b88ff709920ec20b8c6950172187c22881c3051e44da033c69f00ce108c0b88319059a05aa0b8cd2b1a1a32bc39b840305a62c9a0b7c1b1005905ae34a869716122c1c1f58b02828b00b40da802d05a202d483586450c9a16f40198c93194e326c7f18144805b00b434b8695010a0c5a08bc01b002601ca033c69f0846449c66f8ca90806300a016c64d0c8a1a5434b802d00ce455c0d281a302de34e46878d2306de335426185e70b7a34dc08b859702d62df2033c17119da06a42558067199905c60d281a302de3354033c4c305a100b684786510c8a0fe4174817122ae0fc4033802d1a72343c1b78cd50bce0b3c0198c9700c21a5434b8b09168205a44e890b100e500b6328864505d21a5c18c802d1a261bcc66d402d8ca2191417482d5005a0b2c208416782ce022e28d912705a6346a016c3190d2a1a5c4188833160e2c241f6851b044e179c1f780c91a4235e40ef8547093e02a409286dd0db61df43c986a90dfe1b9c005823502da00b404582550306027465f406787e205c48ab83f900ce0daa208c2cd19a10dae1b5805b20d50fc60b891570ca219141fc82e905aa348c6948d0d19a634cc169843507e20e7c1fa8547093e02a47ee8033192a016c69580bf210632ba1fac737168d0fc632686451a4e16f41f88b4c82e3194432283f905d200cc34f827b08a205c43078ced19e6323c6738ccd19ea016c16980bb010210442ac417188a209ec328864507f20ba434f869508620b44030839f0c46168c0b880bb0a8e020425b8423089e34e41fa8d41196234f420183d910e5113e34a8697063220cc42e885f10b60fac620417188a209ec328864505d21a7c05d80810846113c69c8cc11a7605c4658444f8d2a1a5c18c883310ba217c42d912707d60b4c689436b8ca2191417480330d2e324c6468c971fc60daa218c45104f6194432282e900661a7c34a8c951a4634a46868cd300b60b4c05d808110922104208c42307d620ea1fcc3f90822455c218805d20d510c6019864d0c8a1a5434b8c93192e327465383190bce2ddc7f184c30b7a129464d441187f20174019827b05a202ec261800f21a2323c01986971fc6146464b43fd8266004483d43f98066325419fc15500ba01da16ac2d504d609a468742d5889e348a019d0870065019e322864f00cd089e3068ce280cf151c29c8542806700cc87580670d2a1a5c11382d519da0dbc0418181004e0cfc2f383fd1a710cfe16a841104ea348a16ac22700ce0b5487c8277067e1aaa16ac03300ce1a5434b82d507f2021c80e83fd19e2009c0c043f985aa089c8a4803321d6019c02986510c8a1a5c346808320e6060419f82e90032009c06180cd04ea0fe42a3849f0a7610c42f38d131aa2336c66381df05a604fc3538120886341cc6948cd3035210c229dc05319c634cc6908d5b03520b4c0ef853b0d4f1b743be86f50416163c1d943f984ea1a5c0418067030203340619073006643ac02984ab07f210c48658d1319b6331c0ef82d3027e2c2c08e82330dba28843be828b0dea2d44305820a88631a5c0418067030203340619073006643ac029807f086a179c6868cc519a604fc169811d0dba1df436580af017a063465743f9806612ac34b808300ce060406680c320e6014c6998d790a7601f483786dd0efa1b2c21880ae85ab089c019806700a61a5416a8547093e1a9c1f3808707f20ff41ff802706ce0dcc82e8cef19fe3f3c01a83bf08720eb418ac3150e411a9e03382d50a8e150c1cf82270c8a193c34690730a73156c26542d58c8a089c326839f0b7a4524019806700a61a5425582d507ce021c1fe802706ce0dcc82e8cef19fe3f3c1df8439074e23d439187930d9202bc05e853920f232aa16ac645044e19341cf85bd229200cc87580670ca2193c85786af20e60cfc17484cf04ea0b5403e86c50bce42f46b086a719b51b1634b808300ce06040619073006612ac671872f1a420b4c65b8431817a10c2357c6450c9a0e7c2de803300ce33fc67386af0b2e021413a88f301750cfe34b833e8d5f00cc8ab46ab806643ac0338cff0eba434a353c4a9189d0b56322864d073e16f41f882d48d1b00cc8758cff19ce4514869453b80a6338c665853b1a41186e0c0802505c6439a306c5e719a514ee16990c68863063465f43f19a66165c68642d59a1a334c1698b4c844f00cc033869704f610c4228827b0066019c34b83f105aa114401985590a761a5413d861f0c620b5401980670ca21914168806120620fa41749073044d156634f80830102021c655842302e233ca29dc0670831113e1378d0c85ab09ec01980670d2e0b54218c33f19d90b56228827b0066019c34b82d507e333d419fc0830302)) (q (ReplayFast.packedGroup 6 0x1df60868115019e0b023bcc5750bed1dae01b82570ed51dd6189835c8ee7066c350477180a20e723b7c185007100f601e82bb01d11db6008807486df0adc1b742dd85ba0b5c32c476b85761d8604780e90daa1b023afc2cf0d1900e612b80388ebb14a424b441b833a106c04f470d8e1a1e823acc37107391d3e14386208e9715bc2fb473383ae1ccc0e84743804a004406a908c8e7315240eb43a786d20e9a39bc1b30e6b075c399c527033d1c8e1ee8722807300e40ee808f176208da397c68d05da03a2396c2c906bd0dde1bb83750cb11c8e2c18f6a8e430614173471f8d3a1b942a6471d88ca0e2423c471b847642dc3894719826a19e417042e7818e088216fc2df0c960b9a38bc6ff222a0d0a0c6c1ad03190b560d682d48e2b013c7fd422184d60882054c26f015110ce21990a6878f16fc1e3470f8d2e4082049c07901251c2e1ed901880db014c03645ed8d1e17b22f5c68f0bd517a634785e88a3b1a4428e416d80f605b211bc07d046d0ea602c83a8874f01641d3408f80f2023a1d2c05907490eb602c83ac875701641d5420b80ae082a092c0550249047e02a811e82430154090412380aa048a08ec0550239024603c8090857b197c15e447d8cba11f2240c65d090111fe32e847e88f7197423d423b80fa08ea290c6910a41147e348851e863b1a4c18e431b8d260c6a23cc65d08f108e603e82388083017402047078f321dc237dc7990e951bd63cc872c8d571e9435546ed8f4a1bb236ac7930da91bce3ce91508de31c6c38746e98e361c1a372c76d0ed51b8e3b687588dbb1db43a746db8eda1d0a36bc76d0de11b463c387788d9b1e1c3b946cb8f0e1cca364c7ad0ee91b1e3d6876e8d8b1c6439c46af8ec21c2a005c79f00151a763d5869c8d571e8c34e46a98f521a72321c7910c851a963c7864280171a9400546a78632069413583428d1b032402a8d4e8c37017c873460f8d2243c2306c67120ad17ee042902c814b020405240a181020282109c05f04250fee04383fa8beb1a542fa421b80be086a10bc05f042d085602f82148433017c10c4253810a094a125c08504950936042824c849f021412745f9810a3f32128c08504a10c8e34b83228bef1a542fc413380ba04ca09cc05d027104ee02e813a80ef016c03b409f8102027a04ec0810139028e04080a2826f017409b413580ba04d22f9c6950bed178e34a85fa8bbf1a542f943298d2e0ca2192c69706490c8634b832081b7020c06d417b810605ea0bcc08302f105fe041817e876b01841da45a387ce05ba039c08500e510a621584288ab300cc862453b86f2401a28cc033194d130e0198ca2896f00cc65044ab8066327a253c033193912960198c9a894300cc64c444f8066325221ac033192510c60198c90882300cc64643fd8066322a1fcc03319110fd60198c8e87e300cc64b43ef806632921f6c03319050fa602e907c876f365c0c28d84876706c402e814f20fd0ec62bd802a844301f40d28319044205b21cfc05d036205541fe436f84aa081a1b6c1a500ae0b4c879436b807e01d218bc019004e0eca0b9c07b02e5063616a81250dbe06341a342d58a6a445c1a342d1836a156c0e9423580c20eda0b9c173044308ec3e686e8831b1d8438b418b968e060616582cd1d7905c60198c8d059e324a0b7d08700590106020908480df1e74371402d80de017c0169073010619443228697035e186a037c02d01061a5c0d78181004a01bc039c6950d2e330a037c697005a020c0d7818100220064840816520e6194432282e921aa00cc0398c971a72343c691806f0bce07241b7827b052e18c41128d4080e71a5c04181af0302004400c9081031606340b290d520e601cc019869f192632746468c8b192a05bc16985e703920504653893d08a20fac211893a82df0fa4019869f192632746468c9505a60fac2f38b31194e1144211411780aa015c668402d822e00b487c91570066323c1108cfd02e208ac6724117822e00b40198235192d045e0168117034a05bc11a8033193a178c653416f805a43e402f80330ca2191434b8c9502e234040b7803f20f601bc669813d02b60154064912321e60b041718cc50dae00f415d879d15062a34368816901d105be01690f9195e00cc64a8d290d3e19440b88d010582425c02090b1008a33146928425030a0aec20289c4822f00b40198117046a327208bc02d022e05bc11ac27700be194432290970026003c87382e3044f06c405d417180be1944322804320d241ec171416f863205bc11082770c9a05c4498858682e302040b88418844309dc88c416f8066114464f869f0d2e3224211840310b62d9c7f18145836a106208bc02d21f200cc64a9063006643e464a85df1a4e09dc02f86510c8a193c83d806f19a605848918d2d0d0e132c17184a304322cec2d290aa815f049c06e408ba19e08ea033c6cb015d00b601986510c8a1a5434b864f005a02c405c806719da323c673808b22ae094c00991330a6206c47fb82e9199a33dc26482d309422cf2045d14d044a339a033c02d017202c401986950d2e019c64b808b022e348a045c06701160dbc0168d0f1a7205141cf86510c8a179c0d882e9036a335434a8cc1059e2d02045c067005a44046a082251a1d019e01680b9016200cc32886450d2a1a5c0338c9d1a2605bc1748cdb05a6) (ReplayFast.packedGroup 6 0x7760cc86a0801300f409e80431bba05347b381431d7a052474780cb22123da40d88135097a3d6421b8efb034e127c029800908763d0a004c07d04d601bc1a280090e520e92045c42d00dd010e01e813d2136010a037c07d04d60c640454043807a04f48668f131d1e3bec0ee80711cd61c847a1836503661cca01ec06f007a010c1108deb017a39cc694821f0dce3c72110c0430745076e1bb839c80870d0c03782390082010a0c5c4690929029e0d9835c812709e41b74043808601bc0ef803d014e40546fc855d06320b2c06581b1029e0ecc11d81350cf20b8437f82a30556445449182fd0d4d010e03781df007a029c02180a90316024c0aa90cd0112031c110821d1e41024e04981da831700fc0c581db843a076a054cdf905ce365a049c1df02ce0b52044c21d1d15010e0c181df011202a40498d851cea434410e80430625024e85c83e9012502a60ef855d06da077c85c90b504aa08dc37e909901510db673a836d1cb115760ef8df91b520db618c836d21be08ea229c279052110fe0dd843b84f20d941b7403d868600f21dbc2a3058100f601e8deb074701bc10e909f1e390d1e02e81bb017500f601e8343844601ba189ce650e423a2a16ace590e423a0a0dec1bd026500f6020803c847336e410e8238852b129c3738092844f003c7ef40678ade1612020c27906ca06cc1b7403d80de01047838db904d2089c0c1803d1cc2019c01c8ead1dea0554866403d807e00f48688eac807b0b2c0cb8e89030606a4062811d0db21b4c01e8239a13e3bd2113c2271cc2019c756815504634334047406785a606a403390151d11019e13481df00fa015c01b80c5023a1b6436f901100161ab4033836704160e8c2c790091e15089e85c808f843a3bd2020c06f008209a40ef8089011e37e418c81a50e42059c11d8d971b521bfc1d991152225023e1348039011e076e84f8f20812309ec3188292811f077c3908167011e055486690151d150226044826903be060c0c280911bf20edc18c823b0dfa1bfc84c911506da1e446d481b1029e0742048c091202a3a4a048c26903be0c640d2823b0dfa1bfc84c911506da023c80183630121023e80a8e828083023c037826903be01046fc8d85063208840b3823b018e36a437f8d970362053c88a81970f220742020c08f00de077c0b58e750442059c0638e59008239220c5c1df0442059c06390d11d0502461658342811f023c0c1806f04d2077c0488df91b0a0c64040823b0dfa42641b68da901d30174113409180de09a40ef805b012239d418c823b0dfa42641b68e590362055405d83250f6d024613481df217242d412a82370dfa42640489003015302a41b680ab843a3aca054c75f1da10246040805b06d6071405d408f830601bc13d80b904d2077c03e805701560754047855d012237e47118e1f0632069421d808a812309ec05c81d50aba09a403e805720060b7c0b58e751cf639e472c83190302062c21d82d50151023e13d807d01d202440b58df9011e388a074cf8d1c360c6480182df03020c943c340ab84d2077c1b18289015639d418c81a5059602b638b823a815742e485a8093843a3722048c07d1cea39ec047c319034a10bc045406f9df63ce40748ddd0ed639ac04881db04f202f4017836503660c4c04980ab015a09b47b682390d6a1adc35d806f0d7e1b14047825504ae08c414a8f1302da189431980c91eca3af41a3814f0e72114a049cf3901d21dac735809301210c4e1b28efb1bba076c13c80bd005e3a3c0638093015609b47b686eb047301b414b86310c663dac1ee8f6481273bec6ee836503b609e405e802f0d86076c05e81b306ca09e4017843f03ae0a4412a808f0d821af484c86f904720c4c1ab82c90d1a3af404981571ecd1bae35a86b700de1afc0b68231011d1b0e35b86bf2222023a21fcd1300da3f943508f650ac20f6c7b341db84f202f40178183030a3a3c1b281b303a205740a78f671d7a024c35a8fe90e5a1a32049c06d045a0f6c14b81db1ed502460748ddd1e723d0c135876b1cd602f404980391e2600bc77d86eb0d6a01b435e8091068e3d941ff8d130f1d0d1e1e887231ea1024e77d8f43034a3ce418c826b01d237743b58e6b017a00bc029807b1a26060c0c28e8f0e2201b41148f13068e1c4c1488255047242dc38090fd0d86024c1ff843f1eca1e3e7f284588e273bec73581851d1e3ce47a1831904d61e441928713045a42dc7b5823904aa023414985830c6a18c42f9842116d10d1e7a181a5063209ac02980b90f1e1e440e8814f03020d1a3c7cf43034a09ac03d91150f1e019a388c1851d1e3d0c0d2831904d602f4029807b0d6a1be438886f3047209543c782910f230d8c35382c9076606023c7c27b1eda10bc21d8f651fba3da23bac63508bd1dae689877301d2377485c82291e2506760ce86a08e5f14a435046eb863209ac03786f90daa001411d46e78ee642e236ac319034a05b220dce8f008e106c350436f86ba0d7c155832681d305ac77d8e6b1e72405474780c7006e06140748f4304f20d940d9829706de3c4c02190d11d7a068c36a86e70eea05b236ac0c70daa4264397436f84561dac7b580bf03b718d47b240e9830a00dc063826b06320694390816d03b6077437386eb1e261b54380804301d20dbc11c47878be62c223bfc34d0175)))) (q (q (q (ReplayFast.packedGroup 6 0x3abc1678efc84770c6c2b4823a915319ac104811c8f6f1fac35045698ce2232218dc569063512be2578e5b0802395a257c403080a3b7a18dc31b095e21523d4c52d146512be24f875b0e1a02cc05883610a8a07240428083095e1ea418c87d702363b3218dc49f10aa1c3405980b10042020c2a0831b0cde086c2b487b7095d1ea676a82cf1e910c6e0588687063614240e9431b8eb6127c058854110aa1c34041831b0fca22b445485330f1b05a4257ceb1059e3c0218dc70d10aa0c6c342875b0d0e134424f80b10a8212bc2b4c8e70a662352257c66d05421c3405980b1095e0b3c16683611e9112be231865d0d26021c0428083095e3ac4766874904661e343d485690122178a3adc0b30a3f0084109431b893e02c42a082a10106200c3ec87fd10020cc40b484650a66147c75882cd06361d6a519c087010217643cf4a218e42153a4e2d04903a5140628086a490631494418493d9caa0b3c72e47ad810e021430087ac926314b421149238c0e1eaa42ec0b103a5216e04380850e95210632a82c09077148c27d83a29063021c040845508451fae05980b1010e0d8401647a98f521faa3d5c087010a18043d5480587d614723e6c46508f51d1611983eb1f063b241698f388dd31ba43a2470d8de2007c058813302761c3428189068e1b02c400f813b0de21f3218ec693010a020c18e8ce90e191e163c286a88f9b1a9448347b78fe605a446a426b84d617aa3d6c74b0fd51eae3a5889a8f5305a446647a58f4a23e430288048f4b17f430088068f470be418288108de30be442a431b8de20c6a3cfc45f08451e76428886f0f330bac415479385da20aa3c8c6b308f50b5616a87a68f1f1a9c23c478784fa07a410a476f8ed6078430d867704ee0a4414982070ba615b42c2836505461a8432c82c305c6121c0cc8ff28ed709dc3af41ef83de07c432c475f83c20852226c0c908991ce60d980ba8e6f06d405d473584ea0974399c1e304951c6e38d80bb01060c9a396c40308023912391c04d02211c86372869c8e37021413f80ba8e2f17d480e444d80aa11320b6c1a302da443408f471380a200aa388c5770e0319dc32c46ff86920aac19046fd95460ce451946f98a4e1a82375c2cd1d811b9e23184d308f51b7e32582c28daf148c35046c58a4612520bcc673047504560668178821f0454008810e8d8703340bd46c18ca6161235fc37920111af635486b10c591aee1b9839c8d6f176434546b58caa162a353c6db0d391a9633886868b370a94193455d84020b1225ec6950d4110fe10082c688770e5424d442d825a106e33c84ce87d319e417143b18ca6161c2c2805106ea0e721d1c469092d0df61ca858a86df19e409682e286db1a5c350436b8ade177a1a2c6d70d390d0e3b2854c862719e409684ff09910b9e2b9802a83031d4c0c042d58e7e11ea168c27f06b90a56082849a807b15cc01e426b8d921e8211dc5d90d0908e62b78586846f43943404231854a0c82110c1e3049906063b2854e80e301c40c082cf1e8506b61c28584834f1194290418d810202ea0b9c011040d04762cd86cd0d4902b6025809e8153178437b83731fdd024e05481a3012502a60548eab03563c22054c1a9034a06b47584093834e069476a408f80aa12a42199013024902262ba85de80e306047684065859a0472020c0d9054a05e201ec571005500e61678ee4801300f40048f390072088c6f54039827a01da004c03d007201940048041202a36e2020c0410013002401e813d00e208c46dc4071801200f404980a9011e10fc054813d015a4334038823704720222054c13d0aca02a41b280ab8366075a054c13d00ee02b2049c093087e00e401e8009044202fc09e80ad219a02a410e8e64815300f409e800906d602b2049c0a90083002401e8041012502a601c8009007a088405f8041027a02b486680ab00e205047244093a02a02b2047c08f1d420504773408f8296051c741408b8afa0ec201cc009044600e2037d08b032e011c131809f0e5e1df202bc52b0d4100fe29680a08073002413481df007a04f40378039202a129c6dc808f007e3f940eb403f84d2077c02b807d034206cc0d881b51bf236a470f831901920b4c0c681728073077c09e80391b72365c01f818301520d940d981d70aca052c70e403f827a08ec056403984d204f4866808b1d123bd404981830072398401f8ff702963c32049c14102963ab478685651ff1022e09e90cd0126022c1b281b303ae158c1b5819e811704f4045423982963e3a049d0cd012607440d9808a812743341b2808b86d608e2037c00904d2077c02b803d00de40546dc8e1b0116023c04980ad84d2077c6fc8319034a0b2c18480ac811f0d946fc83190e361e42037c00903be015c01e813d0442023c6dc8d970116052c70e806f030602a41b282950e6901be04582d103a2387c1b281a7085a01bc6fc408f807a002409e90cd011e00f409e90cd001209ac0b5823906ca1cda135c13d219a01c411c823b86ca06cc0e8423984d2022411b8e750ede3c8211bc1df043a0c4a045c1a1036606d46fc808b1c3d088609e8e1b219a0874794404386fa0dec32c400980863774689803d0012030405e8f651cd6052420d400980863774689803d027a0524747814d02863d9c75e80cb036204d425e8f5900120f147b2856503a6) (ReplayFast.packedGroup 6 0x16c00e8019001a10d4424884d0292050c73f8ebb021a3f541ce484d87a220f2424c05f00b610d409e805d003200346d181411b220774086483d85ee20da401c7fb1005200602e805b1b5e38cc1678800900720f4401483380c2016c4198fad07ba385241ec77500b61a14409882310670f141e18e329047018402e805b1c2a050c771480380c2017c02e883710061a14337881311023b0c77185951de5204641b82ef102d200e08d88790fa319c434247c78f8e11243e847cb8f961dd4030805f00ba016c4018e2d1dda3ddc7d482cf078a413441b480788c611e23f1c6730fc51f2e3ba806100be017440184c70f96208c7af88071d851f2e02e8061098e016c1118e150f960f0443c47ed8baa17643f688110892212c10488ea904f19c440d482380c2017c02d83c107b6376a3f6c5d50fd9206e030805d08d2132a40cc83f041222fa409c0b50ce21512408c8430412235a3e5c06100ba016c7168daf094638523bac7cb00c2017c02e805b1006131c3ba8e2d1b5e378c70a82cf0946413441f4807894621e23bac7cb10061a2c02f82230eea3dc2401c0b50d4a15123e5c7cb0fb702d42a147cb9006016c26187cb0fb61cbc22c47db80ba016c3ed480380b61f2c09e805d0a1e19c434287750fb520062ca88448fff1ffc7d685931f5d1ffe2ca85971f7d1f6e77581431c4d1f2e3e585030fa91f2e3ed87cb016a15142ec858f016e018402f845f0c423dc47d285971f711f2e3ed87ff0baa1f2a3ffc7db016a017c02d85030a8a176422f8e2704463dc23edc7d50a06142426887fb206e1ffc3ed88448fff40dc05a85030a8a1ff4479888f0742231a3fec06100be017477182cf1ebd1fee33986848f1b0974148478b8f161e323f6c837041222023f4c2010fcf1ad416047e58fca0bdc17687b08fcb1ed4181880e8fc7017c02e82a305c91f6e41b8843107e1ae441e47478ada16e235cc463209e15343a387628be3219c17e881680031ae439283c5074a000403645ef8bde17c42d947c586d20eec1d247c18222042c29584948f7f011403a47b7802a007401180291f8e12623d7c5750bc51eb620a87ab86e60fda3d4c1eb042504960d180c902491e9602a81ab21b91e8e0678013054e042a0a7c14f02691e4e1cd804d0b151e363d787c101ce1ec23c5c78b0fb603943f1478b81c6038440c478580ba04d400f80ba8ef3017c10a802101751d6e48a808d12111cee33186808de311a435dc6790cb119ae2c3858500a21aea2b4c6790989147615480f705890ad6305856b0bd10a8604380850ef1047600485690e76047400488470eb614743498087010a1d2c18e8849102217f432f832d0f090476004811d063a0bb440f411d8a3a0a8400485690de21cec059802104261a4c14787eb010e020400f80850cd608243a5831d0c3a1e2c13282b50d0a15fc32c84610f1a182c2b58d1f02391e3617688228f17002414780b30c3a14742b486f10e760084109870d0162008c0428671046a0d843c586830f2624043c6860b1e7d1e4e75c8f4d1e823d1c30584a311811e3604183190dd6232475384a31df11e2e04280831e7a3c0c18c8f4a8e770a3c426831d05da209a378c73b0de11d6e04380850c12182c2f988488e771d6c00445698ad20024147873b11da1724444473b8ad2173c2e188828ad3002439d866f0eb615a239dc0090e761d6e18e87a28e7716fc34286f1801215a6428831d0f251476419845d05da204a22ec009063b0204042820104c90c6e284868680130024432423b9db20b2c763400990aa002411d880d039a1fcc3ad85010e1a02cc05888d502d20c74343831b06c21174119890088bb02140418ef705963c1218ec083010224f404680850a16159442d831d113622543df823302363aa218ec08701023ffa18dc087010a191c2fb423b8de2241a01cc66b0ad61e2a004c6f1120e215438680810046003c3ad831b001208ec18e878d0ce21a9434284d10f5211641ce845d115a21fc465889908ca0e2423c80390e761d4428e8403095e0b3c7a9445d8f1a1c3442a875b063608ec18e8023001e19c434287a9073a116422e832f0ffa1fe43d687fa88bb1e3438688550eb60c6c004823b063a008c00786a50ce21a143d4839d08b2134434987eb0f4a15a43d687fb0f5611722b4c7f90ad211723d6c44107123d4c1678ede8f4b1ff443b88930ad211042a687650d5633741678d148f1b215418d800904760c7434987eb0ffe22f4453832f0ad2117427581c90f8915a67ea892288bb1974510431d8102020c295860d033e072408387c505de206a11dc00906361d6c42a870d063a183411d87e6863b002418d8693063a1f643f487e7065e19c4352868509a21f9432e87d90f5a1c7c3f084490bb21fb218ec00906361d6c42a870d0162271411dc0b1010622e42a0878c8073395c1678e6880130c6c42a870d001200e405889c5010e02143a588c0807300e4058823b138a1ffa11dc75b010a020c119885d20921f9c0b48ef7059e3aa201cc0b1138a22e2004c75b10aa1c3404287b70a5a216c11d845d0f4a002401c88011196233c44b8233088e3b2c1678f3a80731174043831d1006201c3fd844707d600e47b2431d8542021c0428233063a3b241678f38863b08cc197851b0639002622e8087010a020c46c88cd001223e444d851b088e)) (q (ReplayFast.packedGroup 6 0x135c2768bd0992f1a9c2404c9586f20fea649c2ab06aa0c82648c66518a5323e07a802a991b153c8148680852b14a41cb8294991709d41294c89804e1bda1a1c7530685321e17e8bb4990b0c3c49b4c8386162ada62ecbb905fe26aa620c4490b9e189a61bc46f00552ec6296836c96ff19d42624b7d8c8a1a825bbc4130d4107c60f881e30b0d2da627484ed17c12d9e27484ed17b92d7e1718b5d836e034c0bd4b5b8dca15525aac73f057211ea593c5d50ada2c9a5a0c5d510252cee2ea9036964f19bc2d94b0b85fa0bb45874b07989a2f845a5899d023640ea581c0e701ca2442464c4eb119128ce26e84f31789288601582b30e1711c432c43c7878e1c2a4e2c465034e40d423c493d81960b923b1c7510ec5248e14e80388b330e842cc491583c6162a484c66515c523e663e844917d923d626a8bea91e7139c2698bd091db0e64475c2030b15236e32d865d15b123660d780ba91af134434448cf89b6307a466c1e904fa094a465c4e709d2134c5e948c989ce134c4b248bb85ea2a4a43bc4e709d22b12401c68f15f50e3654282f5158900060608000835723041c6408f8356023a21ec43d10ed062619881888f8f0f2c3e348019002200a3edc2790e7105b6064816c80cb06a4032443380b210ca0b0c16100ed1a8e41d87da889b14b4226414f8362053a15ac5fd056901fe03d869500fe33cc80e8cf100fa33ac87c8ce70d4633fc32686451175230e34b817f004e1a540be86f7037200b2460c695016e017400e86f700be42fc01648578b42215a413c4fd104d17e613e85f88fd71a5c3f548bf9f0e3e141df8dec9177165c2de88f491730aac17048af8cca1a02455c5bf0d09229613b82189137078410b48998caa16e244bc65705c92256152832287530da41d44893837e150a447c04d0225221e52e8605186d220e19d833d14212206291849690fb19a43328c788297052c6c74877878a20d22f2c5e517cd1f2e33b856d0b65170e2e685c317c90f1e3e583c68ffb0c9c12e870e8e171f2c714870b1c5d1f2e3fe87ca90eb01ac4d5486d8af200aa435c371200d0d8619383608bf707a42fd48678af60fcc2ef485d83a21be40eb48578c8e193432981eb10ab09dc10a484d80960272425cd9b02863a1a424c4d909be13946174845908a22ac26e88a4908b13a426b88ba807f003401f809c908714a424d483d88ca11e2390c7210aa920e6103858a8017002c87e483788e619623edc05d00c21f6c2634835906a0f441eb8fa6906b3e4c1ee8f96801701f40ef800a906719e417448258a560e8a3fbc01d001a148c3fb48238b0a2076329849a8f8f0f0c3e348138ada16122ebc01d001a0e740ae85d69023195c32584ce8d670e2435984789007200c7ca83df1f2d200e1ea83d71f5520061df83cb07923e723fec3c9078a0f2c7da47f78a4a0e722ebc4910bad1fb62d184a68fbf386c2028d868f971f2c1ed83dd1f551f2e7d183df1f4d1f1e1de8e068eeb15b42c345f18ca6191c26545d7803200347ea810c8b77176c2b6858a8b6f16ec32385b68a8311a4294843a889b026c21341a3834611321c6c0b500323f540bd406d8a8201b43ba85d7071a21ac41a844902f221b21c6c5d70a820e343ba82fd0be2210c22485d9109517c62a087750fc6207422481791049175e2a0838d00da1dd4179886b08921764436454180da150441b82f310cd15063f1806d0be111f6030805d00b636c41e18da6871b0e34447406d8bae1f2c3ba806d0a121eec3e385d9071b1dd43428813106501b63ba847d0ff61a143378813106620dc3fe806d00be088c1168f7c80db017c02d88011bc500d601a838d00d911f62a087cb0bae11f40ae87ba88fb17642ea854101be175c3e587750f8e140c3ef847d11561124457447d8f9613443ba87ed089211f23efc7cb0eea17642eb87c70a060f44401447d9176235c231904f206611f22a0c5410bae1f2c26887750fbe17542ec87c70a061fdc22487ed115d1fde030805f00b622ec46b83a11d1a088c6ca47ed91b623ac4618463209e40cc37347df8a82175c3e584d10f7621f443a8503209621e22a0c7cb09a21fb440885030392088c2a0887d10ea1f7c411865d102e411416388570d260cc42ec8201110e1fdc3028a208a831dd405a806100be0f142a08f5e904721d407387de9023175c3ba88230f751fb62eb87cb10221eec43a850303921f7c07388170fc61fb405a805f00b615046f147ed8fda1dd2408c5d70eea2044411c5d90f8d20463e58503100602d402f805b0a8a378c7058583043a373a401c775016a018402d83b90a8a38522ebc7cb016a018402f805d10061a0c2eb82e50cae20442a184ce9033018440c83c507a23a5240cc06100b636541dc8d92902304f4408850f0f9520463e58775016a13f42a2888f1046017402d83c5077236bc7058141092236722ebc7cb0eea018402e88490bae20f41e283d10292050c74084911db5175e3e58849027a1dd405a806100be017402d85d71bb6368c0a08d910922074c6ec8107077220422ebc7cb109213f42eb883710aa21e22ebc7cb109213f4401877500c2016c42684410892206442a884b1072175c29488450742129435048558236215240cc8c30bae206242ac7cb09fa02d402e805b0a8a36ba426c2f71085212640187750fda04f43ba805f00ba) (ReplayFast.packedGroup 6 0x1aac48a878318de2a3c1758a8d16952a3e2df8fc508862f82546cabb055629763878ce31a9e162248ac5d919563522158c0b5016e0d7c15848b985fa2eaa419c52d197e0e643cf8d448e6333b462c8bb1149e31ac6188731067229ca398c1650cbe1a743718c091aa2316a123c247064d1c762b68588834f2ec438e8a0d19da21dc0d388b910662b445628ad915d22be4232873090671c745d88ced034e22e443b8833122a0be45464915941a2974563840988ca24542044a5d85f22a1a419c71d1065287e028820691732a3c17c8aee8e3b069c5d8871c900711941f5874189ce10261c4844108111cc61c4844107d6102623c84090d961d0238ecced10061c7445c833915020ce466684e906721a6c2328a1f149229ec1c4844107d61cc250fc339194d22e645c8a79143e0bb45a24a1f98362fcc50ec4e7071233f245cc8b905e2281e50386070bfe287a503cb2b0c02286245cc2f1168e13a41788cfd16620e24592471d99da200c527871d06722874538471d98e233fc693865f0d3a1b6c1788b2916361c7459f4803987e0bc459b431f863e181c2ff8a5c863f2fd43008a4a834f33b418f8877176220cc46d8803034e22e450341a791b6200c5568755034e059441c8d28955b236c401873f107a22e45568389158d200e506880305561a5c34e86ab0dc61e545648abf15d12b2650681a719fa05941c28abb0e1e162a55fcac9157e0e24829878f1a9a2b9a506cca5159a28320d3c1a715a624561f58afa906733b456d431f97620c1445c8ced187e29e432f82ab19d231c46ab85fb063e091e67180130052091c1ce8914863f318434e86e30db60aac0b2831f1aaa30045ec8441071234248138993188604b44194d5794f2197c630869d0dc60aac193816518ce35560d38c1b07d631fa45cc6ff0bf620e40bb8175069222e416f8679039204d26a9ca5914da35462328c2c9a9f004c014839c98b31a443478c589a9b11843804d4b8c7a1e3a6a4cabb0e1e161a380c56d0e0133fe3478cfe94df2f8462d8d4709da33f2534ca690bfe18045264a4f94de17fc3008a4e94df30143038a6e9a8f30241c48be09a3b15cc2b88d1c9a8b2aec2c285870722408c68e4d438722162a6a0cce9156a0cd450844eb89d634d252fc4e909da13c44b34887910e17f43008a5e812f14b400a809707323442275c4eb09de2f7a69fc44906721af269ecc3109e62f32693c2f109d234f255dc6550ae6338a519cd3f17350ac6191832514660ac4693487790ee2b1457784e715b121de6a088771575350656084ed15ad34fe2798b889a7b2cd42768b1a9a270bb46894d35933625bc27389849a6731fc3008a808f3f0204043879e9a47118c3c74a338106005c69148cb9a6a232c5198d3285670acc19048499a6a232c68f89851092308a69acd3f1a7a34d2693cd271a3934fe60e8c2f09c22f1a69ec4d709da2f3a69dd0070b6d34e602e805b02c534de041802119c534d65ef84d5189534ce61184db179534c609a82de96eb2dd422f841e9a5f137455e4d2d88820d0a556ca05066a2a9a503ca07066a2ab2695caeb0a662b8a694cab7066a284a693c0b7049934962e685d11585172e56085cb15d92b363038acc9a470c8c19280850565348604180850649347e27b84dd09e6259268ec2b3005605dc6714d1b9a36139427c8bce9a37259c270898885670ac4159802a9a33020c040819e9a2f15cc0f94c618d221a3c6304d1587d60d0a689c2fd1621344637b8424946b09d41264333866628d2608cc110bfe180452c4c1194f6181c60a4a7f982218042fe8a7e9a1f16fc81b43438a660d0c7e14d0d860e25f2685c333067228ea53bca770bfe18042fe8a549a1313d43904d07888e1c8267bccf70c0217f453e4a7994f217fc3008a5694f329e43038c1297ff17547fe4b938baa1a22534ca690c0e2ffa51bca370c0e2e4a682c3491171340e2b69008997f161465f858c9a03401c2dc4caf855632ba67fc69118c533f63488b5499ef31ec3028a78982331f43028a7a94ef33dc608860714ed33ee1b983fa99ef180c3028a52895b12b467ac6fb0ea933ce3338b4e99e3198c11b4cdf8d2e337a677cb4b0a662cf251ac339146933b6295836c99d70ce44de4caf995e0c82674c333067228e2673c6770af21962672c04701393376329864919b9338e193832304fe093245dc8bb156d3386220854c99bf0aac3784cdd841e16f211bc65b046d336e2b685d30b0933663318c0e99af19d432c4cd58d2e0aac3398658922b24541264cd388ca33462318c4296cf2cc44918c0e922b15cc48a46b398c631fc60a8c7517da11945b386b30e75333e55b830d126d2d56232878e8e632d543988408943b0bc450e4ccd85e2286a665c4550bc133263388658998f038c49b4cb38a4a32ca651c73f19461202662c2ab0dfe0d2433985fb05c1330e009861a998319cc17042e78b1a161c1cc82e6957713cc55d4cbf8caa1c3a65ec67705c932ee28186710d1132e62ec87d0996f02e40e8478f8cba1e3a659c4550acd32c622a8636995f17ec45c4cad80920292655c64b0d0932a62e98c9b0b6e1f2c8774ca785e228621c0c029002a0e02652c6010bfe2812651c4d10d1520e6155834906450e061c08373107132861ce858a993f0c145d44c9d883615a40968516993715b42e985869933))) (q (q (ReplayFast.packedGroup 6 0x2f42534cc1f1306138c5e44a63984626142718bca94bb25bc26a898c94ab3b7c6d283c51db506f626581bd0989294e3328c5494a331745804a4f8c961a1a526cf1f1e56179c7994a4b86e208d251bc27906bd287e33b85b48b33182c2cc4a1d8a161a1a50dc46508ce308a50cc52b092d281e17d8926938b19d432c886d8aee21b24c4cce70055249656f84e11581248e1c7849a922b0c1450948bb91760bc41808b1291f3342c69448d786022b6a419cd1316011e2633c90548303137c0c08fc28f030bdc49247418a861322398c97d100625c2359c2850f511a6e50f85848cc31e045e284df12c5146e3c48bcf09b2259a14ec4f51795091e2378fd6834f18a42a6419399ea3f0a01cc19318c6146c0c98039034e0a9434c8d3719da1a5c6358c3b11fe2fb45d88d1d0ba23054359829d0a66091c629451b832600e463f41938072069c15281930a360c3c86d89948a37064c01c8c6683272ec40c9440988de19620c9c03903261024676851b18122f8461883eb071213b44e28165107218ae17c8b4a8a3730446768039034e1024152851b0c56200c18790db130d18ae18790db12f9146e152830f21b625c2204cced18e22fcc61f8d3310062ec460d42b585f22c5a123c6751fb219620c9cbb1032506b639f8246832733b40c98c310326293c01c8c7114e62eac19a8a6e832733b401c81a719fe0ad467f819318c611946088c1517da1a6c3a0851b0539064e0d685bf007233fc0c98a691806319c5d38bdb14da0e2427983351a9608da17acb5b0f35064e0d685bf0072069c15286991a6e33fc34b8c110326139c4018b971836296445083351a3a08dc33086650cb23f645fe419398220a9467f819302ca20ca0d6cced0072069c67f81ad056b0c7c5fc8c3f14c62f345cf84410cb60cd468482f5130e414459b4247881211ea0d6c65d0072069c67f81ad14d2300c6338ba717b629b4220833505ea34245a39051132906b66768039034e0a9434c862b02ca34dc67f8c110326139c34d8b9714b2228419a8d1d035a33f20c9c65d0e62091c5e14039807233b415a85d91762064c56d8af114ee2bac563833315a5064e34b82a505820b0c38781930d4122a606f904090671c3c807478989aa13bc4c4478189b613d44bf473197220cd45244247848e1e843a88d508d37119432e83ff0712139c23c89c50db630441f5869d17660cd453d469982060814162440981be0b0a15ac03919da2ec415a8af115a628345758ac715b60cce2738408856b411c04bc6850d1619c4287403980720ce404b8a7a853b0e2422084e7208620f204bc039012e33b415b83330672298c19c869b053a0ce45364039812e33b415b833300722ec461d8c631822091e50e8bec807333b415b81a7176200e41238cff19da0adc0d3809700721fec0b282b505da2cda15ac65f0bfe1e843a887a71aa21cfc5ed83891946409c0728c452092265204bcced056e069c01c8bb1182a40dc5d88096848f32ac315409799fe1fec60880970672296204bcbf91806197c2328b668073069c01c83330bb22ec42ea85bf198a33b404b869906720ad412346298dca1e2215aca7714f6298c14e82ed14350a761f584650e822922123c65f1496294c50c8a55149a2944232829d0ad6182c454409799da2ec42ec85d50b7e29dc662865f19fe1aac3c18097048e0ac6223862c848f30f45f884e7187a0e2467e82ed1685025e60a8c1917861124313860b181d00e668582470f0220cc3988cff048e0ccc32f8ced012e29dc35587a10f061b241588aad0c5229dc2328039175e0bac5a640398cbe1e843648039053a0ad201cc7a10d9200e415acb51056a2cc2315cabb14b90ac66768a8d02ca0ac2314cc0318ca317c223860b0c550ac667f8a770d561e0c1588bdb18ca317c3148a6c856333fc53b869d0dc61aac3c188f9151e35446078a590c522f0a04bc8330e62091c19988d719da025c1588a7f010633fc32f8a07070a24545ed8c6518be11242e086bc922b197c3558783122a119467e84e7164a248c5f34915986a298c61e86291799235e4198731048e069c53f82ab1a6e281c1c2809719fe197c67688d71852234c68e891491af23e446b8cfc940f025c2968b751a3a161246bc67311ad23e661a8c3d179a170447c49158ce6161466a838508c2235c3c74833848e069c81b8697034e1a84296873119da05e4608891502ca20cc5d382eb168d20ce32f8cff0d3a1b8c41984651aa22d9a419cb3705d62e7a398c2470666069c3988781a06e069a158ccbf10660e4415847318f02197c53f8cff0d561e0c63e8bed18ea170439846298b8218a23c0cced0d2e1a8429681790f0228dc1758a068f0333fc61d8c1517da318c1c484e716a9091e68581a70bb22ec453b87810d1e17542df83330cbe1aac3c18247161618a453a4aad97f230a461a8c3d056b0fac15a424799da2ec43c081a70baa17642df83330cbe2ab40b28246955b1a3c53b869d0dc61aac3c188f9151e18a46a94a8f983235446324a75949229d43058c408c533f1431484490bc923e634786ab0f0630d461e860b0c511e060d385d9176229dc2df83330cbe1e02123cced0556091a3c0ccff0d561e0c398ca7b11f23f1463e4333834e0ccc66282ed16951b1e363878086671cc432f81a719da0ccc5d88a4f175630246358a730d1e) (ReplayFast.packedGroup 6 0x3de2398c7350ade2d5c2fa86310cd5095e4d389870e6226520b9c02502e505ae0b5828f0ee60db435086950392145c03b84b707f210c448c8257089e0a341274a3386e600aa3b9c199058e07242968773051e066c1ff8a29832221de1828c848ee70a3c29681c9031e070c01c8839068e021412487e501751a662748c9888ef0fec2b883730b1511b61828af087ff0ffc1b5444b86720cb4514443b865e0cb45094191987e0644638433395b22b44574833315890ffe2b78c430703004c0148ca0823f031408f43478ade17dc0cdc38107ed05ae0b58197033643a4350419198fe2fcc60d880318cd06361b2802c82d706440b583650a561a8434a864f005a065c21d85e082d7066c0c6819102d61a8421881cd02d60d1c25b88770576065c1fe418d833606440e681910092063414780a0831b0644350804902d6026c1038029068e12dc46581c903860a740c6867f0ba60fba0c6c8c10c8a193c662818c86a71bdc01643478392145a13fc27f04a5098657c8a10833b401401641918ee606742958191020e08fe24d81958cae0b0a0c8c19d0ee6336c040844b07fe1c6c15581910b1606543238787047e0d1a0c8c2ab012a14ac040826103f60c9c190819106a6126c3af86491f8e0174172444b833a14ac3b9808108961c6c53484770936194c2c58049093620ec24e86490cae11b47e3850703c2152617282e1037604d2225c19d0a561dcc225858b0ca6126c23bc0fb14a1112e0ce852b0ee6294407d849b0cae012438d8a69033a14ac3b980810936127432484691f8e14540f083a582ae0b920cec3a50d2e2b24152819d0585091e35d8c59048d0656193819506d90ffe34b86f9007215bc2c58049040e408c0ca86a0874b1dcc0b58625199a28cc67886f90d2a1934328858b0d3207f46748251089e065c25584a10d2a0ff41d284b7079a11dc5ac8bc9046628f21d2c4ab0942149c2a481cb0ab6144c0508429093e0ffc20f83e70ab20da41dc83a51fce112a678ca330396294257ac2fd15e9236e32f88da99d311540504a33946633343b9808115921f9c0248c5d118200fc3504cd1825a1e241f48ccf850608520d1c4a903452f3e5c3834116a52ece26884c711952d5e2b7836b0bee078c62146bb85461aea519c029199a00543b985710b16081c2c28cdb199e2d5c0508a33179e0c2c5d98b54979f4144185829c96af00a400a820702d62d5c0504bb3a1b619447ea4b5799fe16fc5e78bb314762ee45ab8baf0c020cbc6784bcf8a5a33448288517179d1c6638c82de999f333400a8ccf014133461858b42999f15c401483f3194933363b987e91591331605c90092151309e1de8e129437286c6688c26997f18441b54c5d9fae30bc62e434785c20d1c1724be78cee2fd432c46c98b8e2f9a2f5c6c90bd5329e1b88c2e994b310c1b54ca39a3e346a570cae105fa2e8a64fc30b060a2aaa64cc4f316b1324e1728c8381ae196257ccaa104662be262ec0f305851dce0b587730096028420a87ed1fa9316633c870a908321042c34c438bee184c1254c41948213a451e4c3b8ade17dc87f8586985f0a9c154802a97eb0ab45fa4a6980be02dc5344a71948e29c42738a60897f12fc60fc4b50cb105b618c816c9233246414e477384c61dca5fac2af00552f8e14282148f5b1eb44b184f7178d1eb627884e912cd1dce04d87ad19f61dca5ecc30519052f3e25b86a089d711042aa429d89d634d414e8c2e976305bc350477382d61fb43b94bab8a3a0b14153802a951b30241f58c5a94df2a3453748038bfe200a3d6c04b01362eac3d6836a975718c42c3864d0ae2015c1ce48c791c6234c29988c695932b2418282fd17712ea633c8471055e19625b4c52b1f8e00ac07a849692a325445b48d3c967f2cfc5ce4b97813624c25c6c12d05bd2e262b4867916eb195c1704a5197122dd45284b8992be2ee41838ab696eb0c046674b678a2e10b42864a3394662e3c5ce84e7175128ce51984ed09d22e324a8cbf3187e139c63848c986822542330c8c90cc12d6e4ca8533131d2d565aa82f3061225125aacb1105ee25725a2cb4305f22c4c186894696872ee41798b52967f0bf456c4b0b8262106a566c6731599033e06780d10cb12b3615782e08e47067c566872295cf173c5c74adf85fa0c0c4af4acd82ba067a564cc8316012afe29684249577170c5f185c717dd2ab617c8a92951f1a547ea48bb8c6222ea546c2fd193d29be577830b155d1b3e22086ce94d3017405a835d05bd298e29e8131099d29763318c4e917709ec14b474f8b9e2b1238dc8bb106500765d88a5d0ade09142fb83f714c60dcc2c5858504021c6c00e85d910651b3e1c484e71f3100762b782450bea17dc5d883f706e61c6c2c58201003a298c52e80870d9e2d0441946cf8e9e1b3c1924a6394ba15bc12285f707ee0dcc2c582010e3622ea46bc8d7173d1c6e00e82450556324c19083530e351b3e0ba86ce94bb2ec4122856f0bee021c1fb801d06960c940ba877f851202ea1a5c34b0efd13be5378a6889b3298c52e84ef09b22f4a48cc91909da13c448b4919947a13e448c4a3f947e13b4278896a947f2f2427c898292ff13b427c897e92372a3451f84f912352a3627084e5122d29fe64c8bc909c2307a53dcb8909c22e62537ca6f131613544b54a758cea16d2537c4ef09b2)) (q (ReplayFast.packedGroup 6 0x5c0118d0f20110ca604380850f5d0b4e32586550b65096612c82330bd61c0a113c5bf079620d200bc22d002e16fc3fd8906843720ac17e886e802f16fc10d80170042348430d8340802f216c05980b1002e089c004828f0a3e187c2db4227816602c400b8919063a147c3a3866f0f39086e2ee821b06ae089c42d80b30c4616441698b2684370d842df8227010a020c2c9821b19560ca22c9c0b30b260d862df85dd044e0214041836100111e6610386550b0d17761138085010616fc2ee811d06c30d8419345dd863a089c42d80b3106622ac6ca86230b222c9a2c9c0b106bd0d862c8864b0bb90d0605980b1010a020c44c8360843721bc42880b3004223c410d834110c6166c3cc43419b6e0d042ca8dd68b2302cc42d86230042086c2c8859285a7216c169859111d136de04280831bd237dc6db45918b2a16421abc0b3016200241ab48998c9622626d4c2ab1451177634288f08b2302cc010821b016202140418dd51b6a164431185dd0caa0d846eb8329063221922c8c0b30042086c0438ddd010a211c6f385910be623a26cac6470c9602cc058808501060d8416989010bbb021c04285f685a71c340598021043602142ee862305a6211c2ca88f6908f37542f38de685a702cc010821b010e37e46d48ddd1b2a0b4c4234e8188d213ec2654e0f9a4239aa2cdc0850106166a6fbc3191bed164e70c85931bb52c9e42d80851bd2021c7078e190bce23f459388e8825303c409484ff02c520762948395103a0df2475c39b11d539fe04f82649cf715cc0fd837c9cf31e1c42b85f49ceb0cf43554e6b851e0022734c5131ccb073c2864e6189da13c44934e5d848a1bfa72dc9ed01ca272272bcd090c6d2d6e5ad899c85d319dc1744e558a5212f2713c4430d79096619782589c47372c1e48f249c3f0a9c1604da784021dd23e9c529072a12522ccc7d3005501662e0859880ab014c02a80591b4d38562348679025a132a6f5c6650a6640aa293c52702f536e60ce837300590c4e23483129b6320ec29184fb1b5f013c24a480588ce20126d2c12d02c528ce2ba8a329b3b14ac24d4b758c922dd26cbc28104a536566ca8f590b223db26cac5950b263e826c9c0151fbd363e013813a9af3179c442451f8a3e02ea6bbc2870c3d35d60f7824a9adf230c1fa4d6d8cce199458c4d69872600aa03ec07d00f6397a13ecf370bce3d320f4c1e904fa084a6b3c0cb213a04ca6b2c277052d06de06981b69ac70a8c02682c29ac3215c3b5858a9abf032c09b4219850a08622a7c5330a9d35766ab8bf50f11356e10782069ab330bc01580ef0585355e2bb83af0b712c1e1518b0719a1355608390409aa7195c32584c89aa314a42134d4d8aea16d236cc05113251b4e0f5821681d71b6436980ea9a9715bc2fa459f8412167a395c73d0e55231e46383051059231e463806d120935261118f769a8b017c02e82de8c1f05a4307480f905a0c14482880f1a7b231c0364829877e3e6a407c6790ce2203c41482ed109d34ee0738480901f19e418282f9101d34de02f805d0caa191c17247918f221a0246ec81d0b15211624f88451162134c46e4ccb999602a2000c42b00012afe04d8abe829f032c0a74d358ce62872699c0552125175e24885d69a53013c812810c9a4f0e840358e129a3f013c1ce4d1d8276346e15482c29a27141c4404d0b86621aaa377c46501c611ec37781889a1309ec39b4cfda21618da678c2650512094a494c30f060a24a2674c5f50bf216f21a3c3470525309e0408087084920064008e09184e38ba666c12f2012132a62cc12f05c91f4e5fa8c588f67049c17242ff8fa621bc17f882a861b0c3418087b290ff15c43e4c3930b091ef62c685870ae20e7227bc7c909e613dc3de47c98f9213e443f4cc58caa191c17143ff8ade19ac1ff4ca1837e0d7264cc6770b710b460d982d0990b0fec0164c5d8ae607ec2c341f183e2094a5e7c1af06b529765e78bb8870315cc1c044098cf2102243ec87d14b930ee7988e2f043e3de2572cad7107a2b925acc075096d007600e8b59187631745a19051061226aa62ecc3b003a2ee2621c20518b930ee185801d16b20c3c17c895f20a22c4a5d0c6510d412dbe17e8ad0954f0c145534b59803a2b22583c1e10f112be61858ba08e230a8c38842598466096253dca7b09ae13b45c54aef8d261a3c5c14a758d221a4c5bc4a3f872611ac24d4a338c2217d2385c6750e150ffe5ab83fe9453020c04283269327021c519491981660a42398c5b714ea14ea34dc275049d1a6653a8d3a868f09d413d85f4866719ac1b5431f84ea092a0dbc1b70269095e2b78587187601442c2419b81720a4200ec1cd003a14ac0cd401d803a066e35081c30335078e0f1825083371a541469087214600b200ec28f003905ae0cd8b56803b00740e4851702d643340cc81c30a5a1cc467f831f06660b0c82086570c960aa4099869b0e82304412b8b06863f246414e8a5f063e1a62199c73110ee29e41a3833306062bba199c30306651a6e099884a868f264c4cd41e58caa079434d401d839206642969045068e00745144993934a264c4c2896f100625ea1a3c199031e41140b59023038614b401c8207068e003c00682490175212e4258149028236b218fc32f0cb607d43988a3f063e28f61198fca8d331a645b747738446) (ReplayFast.packedGroup 6 0x1ad61838aeb05f641045a3418799fe123424785290a4613440c38c031812228445186b50bfa304460c862b19b60bd45698cd90d021e543a98fc317fa13fc68646b5891a123c26886b48d97410456946b58a52300c32d82f50d6a1a7411b86e30c7a199c3328cd90a422cc45fe856d02d2337c5b646b58a52228c450833b067a2b4c3158a5885eb16fc2e285850ada303a0c3c65b19fe123424784d10bfe0bd422081870e42102e46988d506760cf4575862b14d90bd629182f5088631bc47388e30bfe336c63486630b8a102c539862b15e20cec11b440b8cc60cf411b42f58bfe148c47388e305ea102c0468a7308da18ae100828685eb196c36586a906762bc4820862a830f33fc26884410ba217fc32d86b50816061c31e82f50d01061e2ff8721030e15543b18c2c8d6b1b2c3b48554868727ec4f386b513fa148c29489eb13ea0fac4fb84d108820d0c4f984ff061e244235ac52913d627d41f5852313ee134427e89e71a5a27ca143c2870d6a0b123e2c2250fb10bae5c78b2305d62b123c6c7d9044608746e8424b8052092c128828110cd1db627482368e7300f42c44729888e189a069c3491072034c17145ef997e28cc80f85ee8c27184c05d4727985e0b12392c5890caa0b12389c39710851b866b183b68d5b18f431d82d48b6715dc1d785b28c5f0a8c3c44595854615b41238c9a8a3f0a8c1db904105c201343b744b986e61bda174c5fb05d112a607182d48293009c00a810a8283050474281491b5505060a081431b31128e2998c5488e7192432b82e2887302e410a44338f5a0f4470944158ce61fec8268cc105c6215c60f81b6800f017c00343ad88d21f4a194c4ff07450a1e1c9839b09262eaa142c2331f1509c61978a9a84b307fc08482c48427195432382e082971814305856b04b104964258147029a052a090c2870e7101a620a8cfa800f0784090400582ae04d2000c0051af60a147288001000e38fc2d48270800301a41d6828504260494729800100be09dc3bc851f0832208419486ff0106021c7208e3b1c92179c42f831906ca390a1d6c2851ca2084c31a80071aca38fa109c0010426390404283ac842708bc2198e491c8e00146bd8e4b078a0a147288001000e38fc42b82130832178c6bc8e5284eb09d414b43a984ea0ea2219c001010e0eb620c8068875709d43c643a78ba61daa142c00508e507ae0f5821484e710ac1dc83a6848b15bc2c54213850a16943bc41259ca2084c00285a5024a35ea109ce510c5e1332105c27906ca0a420aac5ab0b621962091c42f04e642b2003c005000d000600080699c7e0554003c2231af5000e319845e8003000c0028d7b028602e46bd80010ebe082a000c001000706c471c400188e639442d28e530b52391c21c8d7b000600040da8e4e800735ec05c821303c2082a000ce470952394c2c781a10592048c37090110e52000421983ab075a392c7248069077e0d9c00180071a663914139826d081a390c720824507f50eae25483aa88e708b46bd43a984ba0a4a168c1bb027509c63b5820b845238f20d4c05f05b219641bb80d71f8e11ca002c0051ca208ac84f8e3c82ab0b4471f400584e2391c00285951ca6390c82f827b012205847228e4d07761ab471f82cb02aa0e7c71c84a3035212e4370872904160ea20aac05b05be06c40aa90d1001e00446848b8902691ab62d2883284e30b4471f8d9304e116560028e53050e0d9488244b98946051c091433f81aa320a168d09f115909c62d490088417163c2ca86210c623942092c2231c7d04861bb8712800b0cfc71c876d0872417c72281611c9a1f14392872720221ab403b813d024a38fc1388597059e082c0028120824b049416482d0824b04940918e3b034212e242ec1b310b91db624f81611c9a128c71c81b102aa1db409a42d199863f7a122c27506ca0a4412282d0917b103467d48ad843a38f229cc539099d1eb63d68e09078a3e623d6c3b9077e389214ec29d0f5a297c27c84f3130122ae1609041009a043225dc4bb09661962453c9471192257a44ccb9d13be039c55a48898b26261a434cbf507d12146098867909911cb63968e98880b214474f84051c95214620384011c9120d6027811290671e1c3b58264903f18446a647d98fb23c641168dc08fb308a41158de48f330c9c0dc83208bbb158c22c45939606331c4e54591878a0ee470641998a16140c29f4017802e17440cc830b10d106662c88017051e06642e887f88333164414785bf0f32005c2e887d910b2005c2c8828f0b7e1e640048199103e41442ee83b703ea164c348865b0c0228f240fc591051e20cc00b800f0042081c64d8305103d1e6600780210b361e6451448338b8e005a3fac46919ad1f7608387dc8b23005c2c885cd11111f762958d188fb3216c44245dd8b3617743ee832f0fb11ebe349868f10bd1e763ce84d709d222f23cec8a709ba22b22c9c593002d1c0e23184d708f517ae119808701020214041808d1ce6397c1f5816910bd17762cd833d06620c743fa45938ba221ea2c8c5d1002d0d862948395184d06660cc882f002e0c1c3eb430d861a1ee41838814833302cc05880230b3606640eb81d106ba067437c419986ae41040cc8087031a1a821a2c34503110666058801f001e06640e9852302190d5e2cd845c868304d41714017920e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ca43ecc490d85217e058859b06b917c633c84cb0be2193c32b84088e0f199438345999f8e126a204c4090b31068e03d81a2895f19dc063c2a305c500de01b80c6853712bc14d8e59080e3b9242bcb6f172921462459000906b223c41a858a909b19cc18d484b883a02b2421c331065a272240dc693170d203e58d8b4907422ce2402c53317a913b627684e914811ffe1678ed68ec31ffc7be40c7818e06143b044df893e328c5ef84df12dd107e2928455083d1f16651898d17a613d4625472b8c9619542da441f8846213420f457d813634421f0c6311a95090e26a90270e560f820f9c2430afa07ca3d6c6910d262a620c0c69303010ca6234832909fe1b8c3768371092917fe8048b0a8a7b14f442845938bfa17fc56740e18b2622244f780e115b51e5e01380150225037609780dc8f1b40242f8461785f22c4a044c61701110a0e23982830cc11d8e0598bf50ec51e0654189cd01ce2c123bbcaa313ba039c5b94769a04a20d23b1c67920ea21a23abc4690d89038e3ab8e5b01c6038456c4757930a243c07389348eab197432f8aa88e93321c57e47298e522acc181895a8e530bf418489328e230c2c55346e9901e206a15ec6e905790b4606a82d081b303640bf47078cce2cf2382cac105e22c6a37ac4ff200d1bb607880ff0055002e295800a81a70abc069434585da0d122c8c3c30b21175e46085d68bd3148c2f445b38cea16ca002c1b100091b96294892282a305446b346e389fe385236ec6751aad01f633e887c80f301e403e443788d236c20d1c43703450c361578c9285ff0c3417f44d98cf2298a258c4b109b11b562b88d028da30ab4673437b86e20dec24d46cb8cb6197c57446b5809a402a330c649112d10ce21987ad07920f041dd8e06886710cc33083d5079a3842330cf9307b6380a219c4331f2901ae32386550c9a01aa14ac39510fe161432985731b3a0a54647459f8b92167a321c11b1dd1188630187288bdb083c0f9459f8cda0e842cf42d58cba0b522f4c505092d17762b6837c8953197425445c581c61e422d2c33d0f4d154e2e482091ec110ce2198fa28a9f17543fd453788b6159a29acc791902182c63f406580ca443436a45218cea132a12dc33d011a1c1412d451b8bee177c1408620896312c4270897e896312c427284f1178912c64b184d712c9120e330851b178e26042718c1c888b05cc44744158996032c0de440b8d2e0aac1a48415107107ae17182e5050607aa1f5ca4f0581091e151824687cb0d24155836e87c72c1c1db438b811617da1c3c7c50f190d1617987808687136c299871e8433169410c432b868626cc19589b086870cd419789d485f7018465342f58cba325a177ce070806381214dc4af1db90a1e021900684db004c012810c845f1bdc210419381a230da0c4c2a30e2226220c3c03d0402162a0c0c331068905961008baa8233011c04f400b8a52061c0c4800b02ca04641f58c6709fa311208cc529030e002c0b28343091e148c08c8c57120e241463884ff13562fcc22085e10bba3a7c0708b01050e433443a8e1a823306242948187001605942ff834319fe123c29184d10a1213f46268bd508820604820811915c506066268bd50882263c59e818105de2b8a0c0c2c3058e0aa409b90cd0bba05020b2cc1b09fa2ff2005c187091e14a429184d10016300c60d8c0908ce1424299897d02ca2cc481786fb0ece153a0b2c97d20820c0c569400b8a4606240c3800b17b60fac5f9850917c225c429981808233197c19d87208017148c0c3818905ea064c1a184d10016316c22085ff19fe123c20581190e42197c8208aea82331344291834303120bd40c381930016123c5a3816502322de45a38c5f11a6235429482870c5607f41028a6d04a2029444d808d046608247334165968e123c177904515d504661778aea801704f42ff8cff07d6119c17d85330a6e14d4634856b074219a4005852102ca05a45bd81191696046c25887490dba1ddc2f6822f064e0a6c15286430cbe2bc208cc83903b101ae0218234801719a41d0856b11ca23842ff87550eae1bd437d87070da212c42f485ed023209b403585c907c60f942ce83870716111400542fb88ce20143aa87530df61d948278ce118d1064e26882fb090614246338c7907d614cc2338193209d120e24f899516b62684233880519ea413a17ac189030e123429184d105ea0bec5a084411a2a319a17dcc710a12267217ac49f027a2d0428a4189830e1234294852309a231ac60a8c6318fe13f45f68c53088214cc23385530ece1bec8278b4118e9061e1a18cff0906123c29485230d3e134432d818718d623fc60a8c63120217144d382f50eca1d9c376879717da0bec8298b4f18ea1ad45c18d0b03123044070862b15f517166318529182a148c635848d09a213fc5f68c53088219942998deb20b6171463e8cdb18e91ad6155870085eb13442758bec830f0d0c0c3852919fe1ad4291848f091a2a3417a897d05f60c1c3658b3085eb300c26884ff17862ff433282f50d021e6c372854e8d6b13442ff83eb0d6a265427f8bdb188a199437185d1046d1b8e19d833115d640fc5bc46b587d6123c35a41878a460d0c0c38be10a520d0c0c38bc30cb61b8c5ed897109fe2f5429984671fa60cec1988ac7207e2d92371c307091e2b1c17d90411649) (ReplayFast.packedGroup 6 0x4823f7c00d1cad0a560068294871700341c54165801a0592315c00d0c551ce600687388b2b00342ca4727801a1c9a0c3c00d030d064e00681928fcb003443647e3801a27123edc00d1ab9062600681888c27003430946d9801a1b623eac00d10d11f160068be6807b003401e47c3801a2882159c00d05651dfe006877e8f7700346ac47b5801a34223d8c00d13251e4e0068c42848f0034123434b801a0d2a3c5c00d16d11cde0068c2e8e1b00345fa42e7801a0b9a37ac00d10411ba600687368dcf00343ed46bb801a40c2359c00d1fad175e0068fd88177003405d402b801a00aa2b1c00d1f8d0e36180838c89af06dc17141ad88c6135c0d6453185460a1a26fc4df060e0bc449c44df940e2a12254c57519d111f627884a8867f0cbc1968a0285df026c132428b861e254a0d5c69117b504461cd8793093502de1838970816b1964045c00d011501b626f87c480c30e3c82c405f86ca217202ec00d01360a2c29688a1033d016e1078a1e807f032c09a401b867e04d200cc2ef1b01003600d800d003200fc16383eb0a0a017a01fc03f003619cc00c88d30fc900fe00d86870dce006600d8019001a0b04036853110220fac16380b502ba175c28787ff03a5006600d806d0a622354463400d8036158c006803f00b6140400c405b807e00342b1801b00b6025c413801880b7016c100801b016e1764149405b8ac61f9401fc00d003641343f186730d66016c28086bb007e21e202dc01b0fc601b403088c6803320fc17b87c2801b003400d81110ac602d402e801900b611f4092810703a61a2c3438649035511f6088801b0a0a158c4608057016a074a00cc5630fa90036088849f0ac61bd400d8019001a231c35986870c92073408588808223044424f847c8223044400d86870dcf23042afc5610d41044608885630dea0064006864b0dd20b0a088c49f0ac6006c46386e70d7600fc33987e4807f006c34285830d0e00342b1801902221e2c01f855f11b11b9e3dd8303102d1a8e1df8f528ac7006c469904908fb34f400d41ab8b061b1202cc56b00b10606100884080bf1bd400c800d039a017a030c5311051017e0e7810c807f018402d88191d363a641df8d98803723642b186a30dea017c02d800d00361b9c1478809007e116431a85290a5a105c0d588d1070e161403388b10fde081c32a88fb0ffa1974161860110c2037c0c0403f8d46222c030805f0e1a00fc1148223045a0f441e28f4f1e22160c7b0403f8ac6238c351888b11b21c34220889d0a5222c4273852d0fde06ac37a86e7051e00fc02f805b08fa37846da8d7f030a3fd46c8447d8ac6238c351888b11b21c34220889d0a5222c4273805d00b6087423e8dcd1b42143416788e9109d11f646c86a30ac6238c445870d0882227429486f50dce0a3c030805f00b6003400d82070f6a0f1c23e850d0a2e0b3c3d847b58ac61a8c445806100be016c2c185d3086623bc286851704121ec6317884e8e1b1b9c351888b00c2017c02d870d1bbe38441128e290c6232a4715859711dd1c36030805f0452088c116870c8dcf158c47186a31116018402f845f120611242e786e70452088c386cf151ee63d6c1df85831ea51b9e351888b1206158c4718449016e0a4c22f805f00ba016c6d58ddf043a0b3c6e5884f040223a446345638d46222c030805b11b21fdc2b0856308651aee0e686f48d470c3c37a8019001a1a8c35d86e70f6a0c143d890410dd3073408646e78dea073c35dc6a30faa1aec24f88450a1a1994471805f00b634e406f88b50dce1b6c3cd8681045a08946f046bb8dea1aec17c88e48d771f5417c8853060a017c317882c8d4723c438686a30f861ed41828d370d761ec2351c6a3118e0be40809041107d1a8e27f86e90d451c3646988f100c201743e1870d0f6923c647888d30fa923c63ea849f118e0be4080904110a523a605a85431051087e7978e2d043e3dda473c22904463c5a472c83f06ca3512408c06100ba204235dc8c100be017433086ba91c3352471647b585f21ed246cc8c10d411ed6427830f0f69235682488290fc9234e0e786f4919314bc3504871820e2322374c1010dd120a6030805f00ba198420d47ff820e06546ce470d8cf23a0237ac8710dea0c2c48246f580be017437a86611a6e335453446f590a60bcc43846b38a0a209c4634627859a0b2c76245678a46159a2c8c7ff1e9510f62fe860b0c4d0dee4dd833b141d002e386903d0552195c4698101058e002c24d8051147e00aa005c00b0b2240f432a848d0b090a0621e8e2910523e9a005c6b30b22040481e86570552195446982c7207e0a0418f86d9093602442fa800a85030404163903d0cae1c3435982a90caa0a042c183831fad0a062c88101207a195c32586550ca240fc37a837b0502002a359c101087d16e679e82231be10b4e32a864b0ca2195c2dc86b305a51c360809041207e11722c8c10120820b1c69c85910e1a177e84f81628b230404163903d0cae126402882a911a635a2140c5df0bee0a046ba443d887a164470b48d3854e40f2411c3950a52208a444c33b11112326295849c915b15cc0f0858685770aec44b48a385e22c82450c08311b1225e6958af0911f177c67848899a76039c15e436986d22a941828b8e86d30bf41858ac4862b04b40d44273880e00ec1dc8369062a)) (q (ReplayFast.packedGroup 6 0xa7c444426b865e08cc3c7864104d50bd65418a150f020ce417a41ad8356196c58b8a171632273c0d685a48a7b005c2df82d3075e1cda257c1c50d75023e2b680170b7e21fc2c28d01041e023a24ac3910b09107e067810c881b164c57d43f78ada1d1c1b88d0083d719540f5437b88e21b02047c393011d0b261ca8584852b158c24a42918ae2161212bca0b065e0cf454e8039138d06fe19c832d067628ac01c89b683770ce4196837b007228ba003c0070b9a17445f8418981720a4a0b2c6470caa193432981eb019604d405c81bb0f19030e0a784ae811f15b41cd88d2800f001c33e80170b7e030c291887f052a023c62e8563031205941478a5082cb125c0b241898dda344a047c5bf002e030c43f840d000e16fc04790fb01860a440e781bf031216fc43f8cfd07ee095a14ac0110736107c16441898b7e21fc33b8cdb193615b446a80510312081c4568d00837f16fc1ca82950b0a336c02d408f800e030c0df808e883f16fc43f80170b0a194c326864710f106fe2df887f002e15b436480bb0312401c31987ca831311a427d853c818719f400e80070b7e0624061808f0b7e0ec466d856d1b4e1da4253866b0b7e336c1b887cb051e326c84f80170c661b9c33b87471b4e00b438086a105b215841e38163024a06fa061c52508aa030c25e8cfc81870a3c22a8cdb19360e447e480c30339062633e801d000e023c00b8cdb1936014420f802706ea0dcc8308189213e1fb220fcc9b0ada16fc2538cb1083e184485c8cca904718f4331878f18691f6e3c38be30be91ed609781ea8f1b15cc10a821286ab04ac1aa82de8ee30d444684715860a2bda364c6770c2a08442da442d896e033c0b14295802e16fc411829508591b0633c8ccc894f16143b88586885b032c085804d059110361db904101ee1aca18ac4b71191016e32a805a86030c1450642c9802e16fc2c68587073600f20dfc9530602249a0d4d0cd0f7e16320cdc3950d821f4a02dc64700b504a63598571048d001e003808e80b70b9402d82e2824315c43c640af915a1e22047c5d10d91016e4568cce800f19f400e80170b7e19dc66d8c9b0ada0144003805b015e1454651808f10fe3404107909f096e234a047c0070cfa007466d8c9b00b602bc6518515011e014400b85bf0762409403a84b703122942057c0510ada19dc00b85bf024221fc680870d041e234c01585630dda230c057412180a215b433b80170b7e353c1ce850d11960dc43a3909f096e1c5418a816280b719f4047801d03b2336c64d80510722005c33b85bf0ada001c680820f005619f41ca88cb0a1a427c25b80cf0352058a003c67d19b6326c028856d002e16fc003805b085a21fc23483f70f8a01d43f6405b8b7e19dc66d8c9b00a2005c096805b10fe11a427f83130e1a1d040df836e80b704b433e80070b7e336c64d8051002e0e741d885b3075e14843da8b66800f336c64d8051002e0e541c8870d000e145c14e88e50ada19dc00b85bf1115001e00b8cdb193601441c8870d0ada16fc33b808f06de016c0618ba9000e1f6a061c6970d3e4014876842304c6066a02dc01719b6326c2b685bf00a20e44386836f081a417c3f684090242016a047ccdb193601442b686770b1e0b2400b85bf025222d446c887f1a02083c84f88d3005617bc29f8cfb1b72129c06184c3200e0b6c252808f0821236645a8cdb1936014400b85bf0762409428688cb213e12dc3808189051e079245accdb193601442b68677002e16fc1ca83910a1a232c680820f213e00ac25b80cf20820a3c10347ef882e1a82094ccdb193601442b680170b7e2364094842d10fe11a43e28db9098b0d4435d442d8cee0e741d885170dba16cc1d788b5098904a666d8c9b00a219dc00b85bf0fb6083c84f842d10fe04a4015442d9936005c66d80510b7e0e741d883af085a11643f748d999b6326c02883950722236428b829d11c6239686684b691c7005c66d8c9b00a20e44386856d0b7e19dc445c7011752001c44582e491b3005c386812d06de1d8c1a888d891830cec07382d486570cac4608331067a288a0dbc1b705bd236600b80ba91ab005c35d430796b60c1c44b42e985560d2441c86ff16ba0ba2469c5630f89234609582de918f195c16c84ce90bb0b94151813501960b0a24bc10910b90e3e29488c7092e12541c786ec918f14a423585630dda0e5c24e44d78556135c19148c1866e0caa45ac5af0a4222c60988542914336bc24b489d802e16fc22a87ef1965222e32984c1193121e635a849a90a70b8442982e490db0aac1a48b5f107121a6455826d025e17c2430c60704b5217607b802a8f670abc3d9485386a204d2186c30d0a910af623180e7057a11ea427c70d0cb1211618582f9161920fe231833d05a920b623787e28b8b033408644f189e217123abc4fb0ead20460f78250867f204419f8a94905320a4552830312a520a617e8309124d209e17c830f1271208617b8b228fbf11a43f1438d82024102175c38d05d5100614d8143003300643ef8401080e361240ccbcf033d205e71781431ddd20461968339144920262728bba871b0e3458682f115491ff608381948fef09b4162459986760cf4501400d801a16622f8c00d0be110260068408801700340054329801a0ca235ac00d0d691bb600686ec8ec700343b14121801a) (ReplayFast.packedGroup 6 0xd2018c20503fa08042c1813d039e42e43b5802f06ca07141d283a901220a4c11880b304ce01042f285450f76117c1da8027027600c40ae803504463dec7bf8f4d1ec63b1c7ba854b059a203a01acd8d1b6636fc7158e191c6a02fc0d1403186ce00c41118e711eae3dd405e8407006900c67008d9f1b1a37cc6d98de71b7e06140b3402f8ed642e40e7813d0402160c1b182b706ca07141d48091052608c4133804108be0ed42a287a302ae057402a8223005e0f441e28f4e805f1a8c7ad4001806200bc00040558126015403c8847113a019444580bf06221c2435786f3085610bc70c488b91160b2c16783b91d9d019645f8dab1b7637ec6cc818500c922766c08d870772360a423cd7f1bbe02fc42343a5a09a0a8c33983a4911f37bc71885e71c391e8e22f87a2908f368c6da8ddb0346378a2f2c5e517e10a064238ddc844f089c140488b94aa0b346fa47a5809e0144163415f87d6057c163442b877210ac52a87a51c1522267158e1b0bce37b243cce211be2179c71b48758892069a42fc4ab09420ee425244f590be13d426d898c90bf266c2718c4a90a3115c7e088751c49211684d90cd058d1f4e00582c32136160c3e984570f470ed42194577a1de186c16087a3058d128e2518c6e85eb19542bb82f48273071c09c4825a082190433b80ce903b027c3f48201103a353c8078d9704c920763f48201030e1a841ce83731096353c807888e8c5b110460b44a389463192168c2d10585069e0d3862c8fff0b04161804d1fe116ae2d582e48ffb09ec30e47f788c61a4c5c147f588c61a4a3efc00b1872318416a46938d260cc416a47dd8fba2f445e484d317b91f763ee88f309aa311a3eec8cf18551f1e2c1834b05811f0e1da85e1086610045df479397d6173c63d478d8fd2080430bc617058d1c9e2218389048501261c483a10485003640e8361072a14a451f8d110092003473d809c8c7318e411b44dd8cca137411b40f186c220741be80f101fe00f2389c71311b914f61b081010a791c4e101800c8c5702140408264830f0c74100811501fa03bc0c383910e25045610082c5022a19546a1411584020c7416287270caa23b2020c04102291576315831d040209642ae8a3f07361cda3c0c2d70d660b9a270c97309c225823adc90d09c2242a29ec53d05851c4e39b82c08e0b16ec2c646fd875e1bb628b81bc85df09d417746e58ffe1f741c981028d93322c13246ad89be0a94807904519c608142e2467f87261cda310c44d0f622e5a21ec44908791476305862084b314740c3858b0caa0962090c56d0241125632588c685cf0b5c173445588aa3fba1bac37510a10b5e2b8849485a30b5c168466788d61b92039c07304c90d0e34883428c7318e43564641854622aa31fccdb0b75019606480648c770a8c66844ed89da29c2315c31d0c55061e18e81868567348415940598cd20162081c793020513b662084ed09e6296a30bc04f0ef918566af8d1b026d17f62fe833d065e275a2feca2d066226e22e6c1071049172e2b687f48b8f041c3fe8a18877f3e7c7d683bf1c65164e33a86550b261cda245c65906ee122c68f42f58af20bd22dbca53184208da2d2c59b054a411407b87de8b3302cc42f4593875e16f229ec6570dca0a9c24b87130e6d11f611b863d0cce251c59b847d13a513c606d86930c7618fc34789d716e213c44a641bb807206ec54f832f141d13a627489d9065e26ea274c331067a28ba26fc1fd04b5129e13180a0835b06b44d6832f13810396072894688770b0c420810d0b02033a08ac11505850bc621d86fc82070b0416381030e6d0bae185861684d71d6c49d425b854e1fda0d6c33d0662280206dc5c701b6174400381ac83732c7c3008a16835b0be458e40db835a036c2df8da6835b19f400381ad0ba20baa0d6c5d101b60a3c0dc8d2481b706b406d85d1000e13a412d826b0ba2001c0e584de84b7174412d82b504d600e419f84a701b616fc16482f084d7174406d800704d613a6005882684d717441358007039e137a135c5d10b7e036c12d82c904d60ad425382f18356196c33f82f10b962b0c6838ab8894f1744003825b0b9a2c8212dc5bf0cb6001c2e8867d003a036c1648c9b03ea0be40d58b1f142e273c58a860104b50d360d589e71cea2922164c56d05910d2e1c982a7092d089e11387c71c060f3c70843278e6e0bd624b82c281b7173400380db0ba20be459042b5856a2fa43008a44856b17f43028a4284d716644da8339138506e600385cd1145036e06d81ad800e174442240db800e174414782b51936336c028867d002e007400385bf035a036c0dc90ef064e1854110834b046106b62df8007193609ac87785d119b619f400e82f507ee192c17c8b1f142e18040d6432790d616da17ac5bf000e326c8778cdb213e01442b680170cea1b7429e86b30dee11c43f6865884d7174464d856d000e16fc83084a704d61344274889d0e0909ae2df856d1936418466d8051040e078434c860903ea0e1433e801d000e0be413542bd86760af20dcc17321fe07943878321069a05ea06dc6970cea01442b6801701b607f429e83770f85036e34b80170b7e05cc87f81e50fc60c9c19081b901b509ae57782f50cb609aa17acb0915f6164c4e8426b85ea180413542f58b4a2852135c2f504d616964ff89af0b27))) (q (q (ReplayFast.packedGroup 6 0x37c2df81a314ee2bbc0378c511872118c3ef406f99e608da023c0a5005e00c40378047038a034415f845f027e0f1c061806b80d6292c2c2413f963e0be45f540c38ada1f7425b83c7050e16c42d6858506e21a62023c06f00621f7401780c308be011c52583c717d9030e82080df00620a8c037802f0fba12dc032867708be1c04143846110fa0f1c38789e317920ad43498b6080df00bc05280650bb6030c0e2806f01a334740b1406f814a176c01780310fba12dc06880df027e01942c1806f075210cc11889e317a22f2415a87f6827f00bc05285db0b0600c40c2813f05a2058a09fc7dd096e03442198bec818716fc01887dd096e4104151870108c221f438785fd15de030c82080df18fa052c61c8887027d052e23d82d50db6181467b879b115e2992052c02f00621a2c1f58bff0b06073c3d18bec80cb08040a54047814a2fb2017c031005e143c3478065076e185c16082c70ca21df400a80471f9215941fd825105ee269a135cbd713c62f244b586ef16c10196017850f06ca42e4032425192821004595415f85a6085c1c3402f805e0e920a5c2c1054e1954328900f069900be732814b0b063994017814b8d0a192c0ae82c2805f052c017413f86922bbc2fe8c91046d00be0188bed1cca2d040174139884e1782068c2bf04cd00c60af8845006102961da8800809f0e7422b8371078d00c60af84df006219f425880db0a26013c05283b70c2e1c7410b8c3a814b057c26f80310cfa12c406d8513009e38bc25b8205040203442c0825104d604e47e48eef0cd634a41ce80a51f623a941b88e7d027e3f947da83c708062582135c7070cfa12c4289826b08be21ac1e34251809e00c433e815f0a2612c425b80db0b6e2094128861914963e2c7de85e50bce0f1c45e8fb081a30814018867d02be12c406d8513009e12dc06884071f92209c7ce8e2f07a2116c7da440780620814068867d02be12c406d8513009e209c7ce8e2f10020f447da845705ae401a068c04f006219f40af8513096212dc06d90410546043401380d10e02101a2dbd0410dc2171441c45a7804e005408644078c3208d47de88010bc90d362c586a1109633c2135c0db0699013e018867d02be09ac163877d009e16ea135c031040a160c0af84df0f1a1ab4128867d0bb615b428984b1096e209434790b90aee01bc2988fc90122178444784070b4e107c092822305f209ac73644078866209a142c0b903a5056e84f815a82bf057c142815b82b60b1a142d09f02bf0a140af82c70062036c33e81cf02ba232c71782291e610a160e780310cfa057c0d185db11960b1c0ae80fd05820a9c32a864b0ca2195c80783b70c362074408840683470b1c07e82c1054e403c1db81a282bf00c406d867d040208140af828507de073c4658e2f0ede1dca274c4e90b6d0a160af81cf0d460614018867d119612dc1028201013a160c35086af0a760a12357c0db086635b41a6c2b50cb61a041a687948d4700c433e85db06ca030a142c4210a5d057e018814b8cfa3992018c03102be2102018c15f0062052c28984b10d1e060410286ad108a078c25b8285024a205c08680270d463f2481286af046a20042e1c5c317dd1abe2b6876f052609ec34c46a38962144c22f9007045a0f1c6f78a4704662d8a142c96f135224844a785cf05091a3e30a82a30ffd052e0e7909f0062057c0a540c3818641020a5c50d119612dc10281fd030207d41b2876f05260ea411880b304f61eec22f85710d1e0ed41e38bef17ca291c0a58b628d1f1cc40a345b988be157e803843288570a8c33b82e106a20a8c33b885c82bf057c215854ba02a0b1a215d09f02bf057c163842b0efa013c3f345318312074a215c15f076e0b1c07e80310bb60b04153864b0ca2403c2b6861b0b761a844258cf10012024417d85bc880f02442de853b149a08a402a43a582ba0b1a02ac281043a0152188c2c706221df4027870486230b0415382c7201e0edc07e81cf08ae068e3828187072200243dd415f8062080467b81a30d5a176c28984b1096e15b44128615062208142c1815e86233f9422f41a38062080467b85db0d1e073c465850d030a08042c181a306220d8e16181630552071409d4311896e037c15f826708662f4c4f28bcb107e291a133c5a7050d068e25b9041054619dc38080df08c221f441c8531086627945e5869316c506160e7845e82bf144c2ed856d02be04944d5415f8a2612c425b80df021a033c2d3843317a627945e587f516c501be22d845f039e3f2428984b1096d00c60378031030a1a2c34286450abe025a0a3c14702bd061603780310d0a192c161815d0d15059e0fe86d882bf21e41128280829b08b41118f61078a3dca0a3c22d044616e47c085e71ed5024e1118f8080df211484f815e806300c42ea861905820a9c1db821707d6192c3288657058e403c0ae806f0f1a143c3be88110aca005402782350dee0104049821d0501050e163815d07d5024e6e38dd31afa37046e58dc50b2e09ca02acdc91ba6179c6e140418452088c78d8f0f0bce3c4a01acbdb100a2f82018c5d503ea160c10080310d5a42e41b28091052602e4133804103a60ed4032904d0d0e18543228fe50aae10cc2f2803500aa01e64b68969122e052c4a440658aca158435080a9005901560a681431de100d67188db3028e) (ReplayFast.packedGroup 6 0x148c11f908b01ee04240058565028618540fe90ef06da1a840f1800902fe01fc1fa84a109560fe42088117086a113c193855b212200ec05f8429019209a40ef83672111050e2ed86a10b1e10ac25084ab07f209cc2d484a480cb00bc03282c1058e06ac1db900f00120d2c03287e681a3111c0d34065805e002c12d851500da12dc0d5806500a21a840fe839309260c9c8209045001101960328143005e002c12d851519b60592032c143005e002c12d851500da12dc39781ab08b2174c2c180d101ee019411a86b308660a42032c02f0016096c28a806d096e050c350858301a212242bf85d3032a019215ac3b50a7e10cc01a88e084b7050c35b802f04b61a143258647058612442c2425b8bb2050e0a1802f0622096c0d585db02ca014452581fd03360e4c22b8327078e0a462cd82b482cb002c068810903fa0594148833282cb05942c243118286096c01786870c961924826868b0fa6002c1884143805e06ac0fe820502861234248839306da410400483268287096c017800b035614541da845f02861fec113831086670c9c2cd811c862325c417b8b24828708140fe857f2172099c1938563070635442f0406d828601b212dc1ab005e099c12d82f580a20b360fe828787260c9a12dc02f0356099c17a825b0b09099e059829284b7096c01781ab17fe42e406882870016116c15f858f059a099c219806d078a14fc01a8d4884cf14ec3f68266859b09dc14942878a5241642358d1084b700bc0058b3b0a2906ae017820105820a9c8078cf105820b1c084865506fa027a0cad0590bc1056e220844912f1050e65184f481a3065424c40cd8a521092044c0891bbe0f547a9408987b60f346ec402f805e21140ad802f819a050c06680d1069a0224147802f097a019c1ff841316ad033606880cd04b600bc044828f0c62403c18f8d4a819b03348228286819b0344044802f0d2a013408685d90ba615fc0d580cd019e1cd441c867a81a3022406882cd01de03f401781c50622216c30943118622021404587810665092671982231ef903460178089097a03441db82c1058e403c15380fd1cd61eec0e781c50c26219c29740d18bb2071473480d1009a03bc31886f50621050e11c802e81130924044802f0c2e0912044c249005e08e40a18249058e03f416082a7055200bc2ed885b048a1ec404483a6828709240a143a5843a378a124c3a504920d36822804d021a03341b2889484930f0c1d2859b005e07141a6824901750f167048e251c2609cc6c443c38afe08041a3802e874f071405d43a5850e00bc0c083638ade0d1a1a6c0670ade1a543a58b770cd50c462fa85f3010e022a143c02f0e6a06ae10080911a95053e7ce8f9907ba3822017c14f005e06aa110cdcd1e5a0f1479341ab8c2e1f9a017c14f219a00ba0a5c01f0c8100be110814f0d1e06ac188834d0d1612c425b802f06ca08143b782df01860a1c1e38b231272036c0a54287a00e0ed41b88cda8443053c34781ab06220d3434584b1096e00bc35082d11fca02e40d984590442105c1028cdb0b0a1dbc1da8cc5018620041438b1e869b053c289850f0d0a15845be4311851e00ba168cfe503a506ae0a7802f06ca0e9c34782df0356176425884b70186251c092804d0ba615fc33d841e83571764289414f82b606ac42081ab029e0b36161864b0d0a0b320a7c1ab005e013407781cf02ba053c34588cb096e0a3c1b2876f05be383c35087810a5d09ae0a6826a850f1a843198147081e1162135c2251bb60f0c6ef41ab82b606aa0dcc2871bc106ae0dc900f005e0edc73582c701fa0b04153826b0b7e0a3c31a861b05a2073c0d588cb06220bec3f34311814a0b4e111821d1b990b460dc83a481a3410406841b984d606e4166d041039e14341b141ab829e06aa0dcc14f037109f632c85710d6906e6017828f04fa0e9c13585bf035706ac0e7836502ba232c16f80c31646285c4e78b1b163206e419e84dc856b221443988590ff21f842f5887a84fb00bc31a858304fa14ec3f686a1217210840e7852e850f3d541e88f6e84fb00bc2c1863502ba10ca135c5d9005d08ee11d8ddf0782376a11dc3c907b63d6a0c2c2091779057e13e82cd0476179c75b40c381860b3c1658ed281871bac7a340a59bc23d741e28f6e80cb0ed41c14047a13e152a017c02f0a96427c017403194fe314447a8c38805f00bc03283eb076e00c40238617058e0c443be80150abe04fa032c031008e13bc01780650d16057c345814b134a262c4c184630cca0be43c888a912810196032802f0062011c27785bf014a176c100857f096e3f2453b88250d5a030c63f40a580ca00bc018804709de12dc343864b0cde0b0c026810d0402160c35680271fca08d4219826a80cb00c402384ef005e0194345820102be35cc34586ad0bfa052c4d2898b132e029426e415f81b61e4a0a5c68f102d030e2fe8aef08f902964d18605123d019601880650402011c01784ef096e176c2bf8825027e16fc34786ad0bfa029409289a51346262c4c189971282247c278866d0c0a1db2052c583040a043401385b880cb011c01780310d0e1a3c325866f05860134086878d0b06009c22f85b9211608bc3e1896a808f00c403280a5039e1f7402383b705820b1c8078655054e03f400480c302be0bec2c440c38062403c2fe83b7058e)) (q (ReplayFast.packedGroup 6 0xa8c2e5406f821a007c050404f834208a41118f1480130024017860d119100ee1138277078d002600080090bb6229401d82c7208a0b0c08e87350552022435f82cd04021d2c3fe813f15de29dc35f85db08ae013c26881470bfa01bc2e885c918e501be0378c7e81131cd485c88a50bb602240b3874b0ffa025c09fc147027d025e2ed845704d605340a38e291c42385c6c58e371bca100c2cb8c0a8113176c22b806702c900ee00488a50002176c01d8457005e022402682bf2172025c35f811701de0614133803d0d6612ec2668371029e0dac55d815b0bca024a0c2d0090046050e0e2877e822f0c5c0864097914a176c04b80ef099a050c0b3836b022e176c22b815d078d050e2ed845700ce050a04bc4570a2e34a421981de8113176c04b400980760004017867500120b1c16190ef0cae195415482a7030a02242da827b038a02ec150861e81130b1c161802f21de081410081bc80130004017856d0012013415f81fd0402099c0754009805e19d4160865704e6403c01d8001011203f412783af1a3e1cdc3f48008849f00bc01d86750582195c06c41a19b9608746ef41818c0621d2044c4570a2e0a7469481df05a6022204bc2c1070e0a9c30d403b800206842ed803b058e4114161811d0552025a01dc0010342176c08480f70302099c01e824f057e0d2c01d424f8bb6060413382c10f921aca0d0c00b0aee00040d082c705860aa4127855d04ce025a127c2c3058e00bc2ae8205037b099c0488592834300bc00081090b4a068415f85ca83430b04153802f03420ebc22e849683430b0432a80f7005e19d4005857708d206f42de849104f6091430f4185805e145c0de83af0f1a081412d802a81b33fd41d984ca812f21fc3594001800201fe65c802e800300bc00083b720821b84151867900fe076c04b80d902bf145c3ff8121083d03662ca83e281430a8c28b8868812f008400f864119b618ea03fc2a30de215fc2e5856f08b233f2038c0710586195c32590e280e30ecc7fa84c680ab19d43f285bc8033145c3ff84c6800323240058577005e11a423a8459051e096c051828d093e02ec0d081b1030a0b1c82282c30e6a192c32a81b9049e17dc06c82cd06ca161466d8631056e01544a3807100fe000417a815e8003025c14d80190002028202ad04500fe0c3c02a42cd8f4a0bea127cc9514661afa0dcc1b10dd2133a0c2c28f051a096c05d81b1001615dc01784590146042407b8365035e1ba444a8311064e06e4166824f08d2354c26487e3202e188c1b881df0112088c044801905ea0c3c0c24327859a131a188c5e1203e12f424784c685eb24ec1048976837332fc1c5900900520c7a044c08903710b3624786a0856b0ecc68d81328503173414e84b684ef1244694427384ee1ea20adcde50032056a0c2cc0d165e304c1048280829f0f1c3ac804f809e053c1ef83d307b2381a0adc185162904de34a857501d5047e0fe856d01d71c2c416802a818b1eac28d40a1818a03ac08f4097880a1cb474b404f829e013c1ea83cd1c51013e70683db1f3500be04b804f005e0b1c0e490cc812f013c01780f92135013e01781cd005e072402786e50a1d013e017804f0d0e191432581dd0585013e04b802f0142013c29681cd07221e7c081404f805e07242e384b1096e013c0ad9040809f00bc05085c7012e0ad41668051039212c425b86f9009e409409b8272859b028401785c7204a072425882b5012e0edc09b81cd0f4a013c139c82708ae09ca15ac02f0142160c16381c9039a01b425b81dc84e70ad44b740a1805e21c40e484b10142410425b815b83ba00ba050c02f10e2073446584b71faa077c01787e904b6040c1398871039a232c00a8615012e10cc29d81cd0142056c200830f10a2305a15acbd3164609a43214273805e07340178871119612dc04b8fd508ad053e0a78273079e0f4471742739c4a0f5c7da426997de2f042238bde812f00bc0e482690bb21b9434280970c8a1be2134c01d005d09462ec801c847f184425442198ae6162a0f4c96d12c2111c4b3403b8e4a042439c402f805e002c422803a82b714fc0328b5b1f6501960ad8999088625d201dc065007608e4163802f10b61f1c1224065807600bc03284bd03d201442499041208a0b0c735867e83d300ec0338065005e00ec34a86d70e5e11640f4800b0d2a1b5c28a806d19b61dac15a41e98bb201920d5c1e90432352a032c03b04020d8a02ac4210356015403882cf02bd01562108b2f0802251201dc02f00ca00ec16085231741010603f804100a906ae14d89e916d6295c600823302d23aa201dc1ab0076096c01782f500ca00bc291823f0d8a193c350423f80ca00bc01d800b0a0a08fc0efc82703be25ba11fc5650a461a8425084ab0b460ee42ac403b805e0194291904101ee08fc017904101ee0a8c01d80650a46002c3508cdb0c8a1dac429403b835600bc01d805104a2096c1664251807600bc0328523208203dc11fc58307261acc350801707dd00ee01780650a4606ac11f80f700761b1423582510d66096e2cd800884a31b14324864f0a46147c1a885471f9214da0efc827104106560a3807f84a20be417b89a4807700ec01780650a0a01fc409876b076a059630c8143844e045e2f28117012638da08bc0db0b8501fe2b28064807700bc03285050356) (ReplayFast.packedGroup 6 0xc140a68aac80ef148c03b905f1fbe141c07f849c83270cec19c89be831724942798d2e830b083414b418384f20a5a0b6c5db21360fbc245414d876e05320b3c6311cf1036e2df823901b5059618f83e082bf2fdc0468a60816b1a5405a415b83da00f4059821482ab03bc07e802a829b0004175414788921af20a0c2171136387a09fc217035622b209cc3a10aa504360868a570c0629f209bc52d0af904a6282904c823f041c2c5411d99a611fa08bcc2318660e845e5410d8c0e181460b406580ca07a2084c393092d041e1bb88368207027422a40f7836e0c8a045c15705bd00be045802f005501c63488c66808f011c0388a3881b3338c06c86c280e3011c03840d9817209343cc40a186421e641af40798d7e40240148078812f13440c5806c8123042414a408988de332203fc533180500be125802e80f315ec6524019803231a2038c337137901563488b46809b3f041344047867a0cd44ef4043949e0b0a020c7b1194900ee3ce88b311be134c462402f87e617da00ccc5f0a66313a001cc7118ce14cc62b4001808e00040e68003076e00bc00090511aaa00ec00c87fb0cf20a8c2ea876b06ca0b8201dc00100060774820400380020734000802f0006194486d82c3020e00643e885d90002000c32882c30d3e1a540cb87ed0972178422f84268033145c14040038002000c10081dd058d000e000802f000632e400e400384b600040818571002a009c01785d70dca000c82382a5105a196433880408007000401d8fd508ae00bc3e885d504b6175c33886d32092040c2b880150052060c24f831f009a0b1c0fa8583094e1a840e182b506ca0d1c0c780910bc2010c00c80550006100403c405580aa019444482231dfa3d1475f816d1e7501560a0840105ee11245964043808601544c8894b12ea24fc3a2891c80ab100417b8b28809b07740004043932e1004602403b84b600040818015004e00bc2eb86e5039200ec020c51703be176c22f8781029d00ee01386750df9006660a8401134d000e58a82f712c1000600186510582080400c80030ca20b04161804d0d2a0004017803b03fa099c0208043203a1fb2021c6450c9e3fcc29c40198006194416186450d2a193c000802f0fda40741d98538800700bc0018679076e0d94100851e80070004001828f04b6071c35d40038006080400c4041850e1d5a00cc001039e096c00c82c30caa192c32b8003208a1cd4000802f217243bc28081c705260ad413d8539059a1c5c2f18fc9040a116c2c985db03290066001804d057e43bc12d8001005e073c1d4829304f63f2408f8d4b08b6006436b8d28803314042ed8757022e0592001c003058e00040e786a10f1a124c12c4003858e339480782c1054e0c7c325865704e60004149827b1f92116c1608655000200bc163864b0cae0ecc29c87170bc6096c16681cf0a020102000c003000200bc00c803ba10e1944160864507d20b84016812f03c21dac36c8cda8033000432882c105860804845845f210e002e34f8695005a36e409c4003805e000c824800b0002194416186450d2a193c3f6901d01b1000e000802f00061fac32286950c9e1fb480e80428007000432882c1040214c2000c00100fe000401790490c1a1e34298400180060edc100800080130a8409b4001805e000c3709041076e0004004867905462c1c0af846901ee0d8413e40098006410406f802f0cf20a8c37083b700020024350872f0a3e0d241a8834f14ea1ccc519859519b6174c20b843b0c6e150c317812d0b5e2ecc4808907002e22dc40687f310ca180419886388013000c15186e1076e00bc133811e800700ec00c8001051e096c00186bf00120b1c16190b9059a01542104009800600ec14780010032339400480558c6a0b5c80440098d7e0222001c03b051e096c1468009005e19d435d81b100060b0c32b84af0a2e1ba4264400380760a3c12d8019005e19d4004800119ca01c401783af0cea0a3c12d828d201e0b0432b8655059a09cc6ba8a33045e18d4001869880770064000845f06ae00ec16382c321720aa4166842106f21aca01dc0010032117c1ab803b0d7e015485c80899fc2108202ac5db00a900ee00c8009005e00ec33a807080770b04166870480330d5c01d802f00320b0c32b864b00870a340dc86ba8033002401d8357008612bc15f802f0aae0062038c2bf0bae09f432c80ef0196145c0904043805e0b1c16086570c96036201dc3570076176c000807100860b0a038c00906ae00ec2ed80010f0203bc28b81df00df117c1e340558582010e1548780807700bc33a8009008601bc16182c1009a43bc01d802503ce2e1402a4043805e0024000804300e20b0c02681fd007501c6004806f805e19d432b82a90dda00bc0e2854300e1010e01786750582195c15481a30dd900ee33a82bf03261f8c0778517082900263978001805e00241db90410dc20a8c33c8001209218343fd841f0ffe0b942d0876a800300bc0048679054600ec0219009005e000422b8009076e4104370803b00de0a8c33c8043011218bc07781e102aa00ac25988910b52053a044c2a3083e1ffc2d5406f85461b54378403b80121b8482083b7005e0224583806f0002115c00483b7005e022458390410bb600ec07b81290402216c1484089801200bc37090410112002c464408980de)))) (q (q (q (ReplayFast.packedGroup 6 0xc75142778292199a139c53f0006115c026806d0a2a3eca138cacd1a61001600282e284bf14fc0018fba820b19cc329865706190186030878b072e041424e425b90862a8419d89da819b0334508832f1541033619c832d1461016621e86c700b101360268c6d0c5a2fba04ec09d0199094e5fd8c0716d627a43078c00849b0c141878912847f0ab4117c20f0f11089e65f853b047d065e34a819681bb11c406e420d8ec60832109d05f02c502b618580ac841b0d7465085fe83e30c4c0da825683d71ecc0154095812a094a0f4c2a3003e02c42cc834083cf419c17241df8cca0c2c5d241bf8f9a1c0c57c41bd8692135a0dcc35d08e506be67f8e5d14e906b6644835a8347009c0bd411982321b220cbc5750f890656182892683170d443ea4185860a20ba0bac29f057905b622581a282b7009c1bd405fa10e017a0a6c5d50c7d05162bc825a80c311ac03041218e22215a07ac6950dad036e4038481107a0ae456e40d3830a2152056c3051561028e18583051029025e2b787ab0bed01de1828ab280e7191c32a82e100b6049c0ad4039807205345ec405b8ca619340f5404b8b1621541094039809613440cb81950cfa016c00e81cd00721c141178ced07360e4c0f8808104be1e2c01281b88073012c268805b0cfa00740e68197032a036c01c869b00e614ac0e484f71946025c33c83a307360e4c07a870d0f1600f412d816c80e719f4117405b8096065c0ca814d0cfa016c1478705015a417c0398227037e07c441985db069206b2039c05b0cfa0a3c38280ad032e065403986d70d2e07c2039c19500b60a3c33e8705015a065c6a79025035e33c202dc04b09a2065c0ca867d00b601cc03b84f71946083434d80a30cf211a40c487410a8604bc2b480d30ada096c1d7858b073600aa069c5db20120e4c2c640a3832a01cc0258077194619e402d846909a2326c05181310242132c7f0858a814701dc03981d280ef012c039814d00b6065403b818904ae062a03bc04b00e6065402d824d04ae02c4257407380b6148c02584d1032a0534039826708b6159c0a2836505be2dd444088a1203501ce03b814d032a073c29180a30096134464d81bd03d2246c0f3808d07f21a8202dc04b029a077c025867d039e2542025c04b032e065433e801d02ea01cc0698ced0e0a0e6c1c98477039207c4040825f0e1a06e4012878b0a2a04bc02d816f0b95016e2ed805a837306e4015858704b6176a0f8c70520be0a2413281bf0bb607c2129c52b0022041440c41ef860a2bea0bac67d009600740cb814d01b61c141c281cd02ea07ba10fce2504523cb20f7caef03de09ac10f824f065a2dcc5bc8b7b16da200c5b2424f95b62b4c5788aeb10062b1a10fcafb065a2e0a0f7c305081905d6025819501a636a441c81750efd06b6109858681a7012c0cb814d00e606b40698876835b00e417840d3832a065c025807300722bbc06d867d003a29dc32d86a9046e06b4358827080e70734025c197032a012c2b680d30b1602b482f8073037f0994042856d0b1619dc475839304e633c423b87ed043e07ba039c0d3009615b42c580ad04ca0a240ca81971a9e40941298073035e2322069c195009615b40cb82e90d36096c0a68193193629dc06d865b15de034c0df86a9046e1ac41388267049e21da138c66514a62ff41588c4c849f15b4371846906520ebc2c5869f07361f12069c195032e012c1748aef029a064c64d8a7701b606fc11b866501a621dc0d6c2670359034e32d80d309d106b61b281c508322e32069cbfd1c4e2f52025c197032a19f402581ad051e0a2438285db015a0e6c2c38c5d04ca191c129808501a600f2106c69705560d24657820d0c8e1bc2106c2ab06921bfc2fd80f6835b09c40a68195032e012c0e780db041a2bbc0c981c504ae06b2106c3490dfe20e42fd820c8097065c0ca867d049e0a3c144804b0bb60994419858703e2191c682424f829a21dc13b8197049e05340ca80db0702162c32a8cd100fa2bbc0c98301046d093e127827084fb06c416f424f870a053413b8193032e036c577827d14ee093a13ec277032e2bbc6a7814d0326065406d828d042a0d945c681ad860206b213bc197032a1bfc1c08a3484e71a5c12088d284e3053443b426b8cb61a7411b86db0c7a09a623c830515b5096e15685ec84b30ab410a425788d213fc33c812d0e8106f623483a311420524360810a837700e40de81ba8097176c382804b0f79093e411823680b7016c2c341ad80fa08da0c9c193035907b6466827f05c1065e0ca856f03da1a54122839310b60e6c38686f1037e065c126c14d03170c140c5424b803a176a0cbc1970d2a065412281ed0ade0e4c42d839b0f8a087e24386a0832f07b40cb814d037e065411c867d048a07b42ed856f0d2a0e4c42d839b0e1a1bc482f86311cf20c1429f8897043d08be0e4829c844f134414e88cb0ed2369210bc6ff10721e1c106cb5d05bd07b60a681ed039221da0f6c6950d4206fc29741e98eb613e427289e083cf138427c880883bf24a41828e60837f05340e78876835f0db441c81af0a4d068617c81a0837b06f41968339089606fc516851d144d06f657d81a3036e147412b41b98ae600f404a8cf0836f28141978a9683572b5c5658ac107122b920d1c271141106861828a92832f091424684bc832b) (ReplayFast.packedGroup 6 0x17c00681cd001a34d4826812902c202be2b0809d862e1a8204bc4fb075901e6221824280cf07dc0ba405f82da2c02006c00d00be0c14563405f801a017c5f94031816e2b1a006c03108da00c4279800700be00340338ac910ee0f9417881f100f22bbc04e823704d6198c1c28cdb0e2901e6018800d00ce21dc0f8805f15920f9409684f3000e15bc04b8079201a327423086570cc233440748219070a1c5439d87950e7a09a204bc5d3044d01de185807680cf00c40338051860a2bfa006c05f1592017c04b801d00a200c42798007042e003432d807d0d021e540c98a750d5602760578914801b00c404b800d09e621dc182805f003a085c29f850d112e059a006c031000e13cc04b805100fa017c00e8217032629d411b800d060200c401c805f003a085c0b5400d8062025c02f801d042e29d4028807d09e6001c0c98237072a395400680cd01e203fc83086f70139033612680af8c0207ba04bc067006213cc251800714a63232018c0310219014633b8cdb0ba6326c1fb80511ab500c602f8b0100be2b240b4805f003a085c04b8031032215bc0b58381048a1eac652403180be05a404b8031060626ac09680af201a03340968679015e016c2c58399072213143ea40af99b602bc64d40cda0c203343308107a0123272066d06706de402424a40af87320c342c180af040d00c617e805f003a000c29f850d119600c4066889903ee3a8c2228f2e8063017c001853f0a1a232c6b88147006219dc66d85d30ada326c81281e5020d00c60a3805f003a14fc28688cb042e000c0cb803102d63cba0a3c05f003a14fc28688cb0312085c0018d7102ce00c433b8cdb0ada326c1868173020d00c610b88cb0a1a14fc0018197028e3cbc018844503c60a1c7c482330eed065e29f8003045608a410e825f1c5a3ddc82f8d6082cf06f42b7816701d21dc435d416784723cbc10e81671eed0626071810f04fd025e02f809703e205b204bc05f1592017c0b480030a7e05b400e82cd0cbe01c40c4809709b6299c5fd86070882154204bc16900be007410b80030a7e05b40c482cd0cbe01c404b8a790f421c7c3a8844104a5025e0b4805f003a085c001853f02da062404b86770ba617ba04bc16900be000c29f816d031205ac122839b012e1e1c7ef827c831303c484f84c30e5d05b618189aa82d3017c0338c80828f298453389bd02ea28c2033c067060a2bc4033805f060a196c43b81691426051c1f28ac8828f18142e787ad05e2051a0b4c8971212416a088c97b06062b42033c05f18e2017c033811102d21814540416980e2112446d85cf02d2350435e416980e2236c2e78169028e0ce4580416980e2284453084ed14d6119446081c9137904462e7862502221814038818882232844181892080cf019c086c05f18e1019e3128067053103361698a1080cf019c0e2825700be173c224862500ce071403880030a7e043433b81c910da05f406681110cbe1b2c67c8aa102d22722088c4490b9e044426d8a670c0a051a088c54d0e3e1d943028753137a299c535860f146104362ed8fb708ae0ed41ca80f1213e0efa033c4490c4a017c0b6805f0892173c312807100ce044408681899602197c16041118ada337c06684690c4a14a41be8111213e41840cb87c519ee0fb435e40678892173c31285db00ce043422b8d6b05822c02033c5db072a1504382806721ea0bd20b6c06d0a2a000c29f845f1f6501662e0805880bf05b402f8b9105fa2b1a0b6c05f02da05e415c416d80be0afc0b690490312017c0d581a70c0a28ec17e8a128357139c26d82bc834f06ac22485cf05fa225c0d341ab8eaa112447c8ba506862e9a0c4c84d02db017c15340e983c21f6a062c011004e04bc238820d0fa9017e2a78179018a017c3b5820b0115017e3fd80c50afe1dac0c480e900be102c53a87fb209a13442df8cc1068e19447ea8a77035605b431481ba83570c443d3873f036e0a840d582950d7906de188824f0e4106263b5904d09fa017c0db40c582f20c7c0e4831f0312031482681c302c2117c8328419198219447ea804f049f0194181824f15f5031654782450ade03120c4c31f209a13f40c4431f81d20714105841901150c5e087831381c20ff2045c08b209909f613e88e707490c4632e865f15b50c361c883990e190bee339839b090a0e4c42742f58c3214d4049909f1c6d0ba64bd830917290b7651c8309124100c60188b8113f231440ba8c3885a70bf451c42178692085c33b886c859b220c67542278cee28cc2fc881e837b19dc11340f7855606f437f83490cee1e1c07b42c795fa0c0c4d442c1860626a469f892083cf2b6c1818986818f1a1c0a982a303ce031a15fc8b915e10af656a82fd17310ae657f82fd176d0ad61488309125d0aa6495830915550a9e56f893706122ada150c99906062bb214fc53f09850a464ac8303156104d62a490670ebe0b8c05c813484db09b418482fd125909b6557830312ad0966136803f807e333c49e8548807f0b8c1708439007d06260e1820b052103a6339828503a6082c074818905c60b7c81c825885370d4409882de84fb239c6e740058ce6001410a81b784fa09c2002c025055a00120b6c33f02da13ac2aa81b7052b0c0c0324291883209c2146c4b505b90a1e29f827e85030abc62c41b5826206d4239841a84ff)) (q (ReplayFast.packedGroup 6 0x23c32a809f00221522025c6730d0e04a429286a100963fdc18b4013825219cc34387bf015d0016002804d00260724564401380264124026c2a7001a001400cc1c30efd004e0098019159101160b9852b01f61c4a00cc54f009a004c006800500ae31740328061008a02b400c806b06d20e8400e8a6f06d20484220807708ae17047d340458a5a2df4022406598ba033c2c68585199e080c03940618ff6015e002824b00ae004c0bc818280af00141258179009a004c069808a809b0a9c009c0050392004a024c125006b06544b74013800a004c01a800d0092007443b8272809303dc465850d013201d425b8fd4806b00140e480050026003400e806d0a2a05ac29f803508ae09cc7d9830f00c900d62958e7b00c1004e00680050392004a018c031181231346348be1186231bc6a383a100f100c6026803117e2306463b8c5508820122018c65d006200d422480570c060ac41c486bd0f061cf406d405780fe2ff2018c031181e2f0c0538bfc809b30946148bf9179a30f429981808063180c0684013a09a03dc287809500ea05a414f8056800b001400981791591006664f8ae0802700c4156800d18ba0014009801914a208bc2ed40198cf20ab462e81fb0baa034c68b82e505c2090411e813106b9004e0068031055a07ec0128005002619dc10781450a920b941708241047a04ac1ae40138062003462e85db0ce61a1c006803118ba176c3398173055a15cc0128013000a01346a78485109a0bec05a826d00ea0064086404d801a00c462e8173055a07ec2b98025002639ec08985db0ce6143c82f819900de047a018c04d0cee00c4002800d025e04b40a68b9314de037422b81f102420da40a187690425037633b8b93025a15b407f838f11da177c3cb883501d61f5482f80dc829b001409780310a062b220a1c6cf11ae2cfa097c005009a19dc0978b93159104be097804d0a9e1432097c031000a213456440cf8b0a15c40c540ad815a2bd45d6404d800a0134564407780ee1d22053c4490d71023e12286c8809b41340188673000a3fb40ab821505ca0b7c15580a6808b0e441868399025d00c61538005801a00140bc814301c500160068005011e01140068143000a043c067856d0a9e023c0188679001a145c02687050406033423783af099604c43bf404d8a2e0a7433c800d0f7e409402684b70406160c0ed802b07620ebc36e82d90995033e0478005001a0114018800d0312033c1b28b8c819f00c400681890536074a066c70d0056102446180cc813b194c32685710321012e10180990692012a047c031000a0034047854f013a08fc096808f019e023c2a7870501d611bc1d78c9d038a150a075c56d11da1c3400480eb0d3e049e1318d10819f15b447683910faa0d443bf409d801a15b44768679053a145c03a84b7013a07ec156820f0da232f40f982e1098235dc66e409d8ada2ea4075802b0cae0ebc29088b116fd023e04783e5209202642ed8c5d05ae1c34668408f811e176c28b82d702b6051a047c679209a102c04c8075011e15cc1568173013a20cc66082e5062e0a3204ec41d0139023e42a829b0efd00c6002800d011e00c4022cd4f02e500c604780310a9e15b433b80051196143407180450f2e033c38285df1ff200c4002854f0a1a023c4658314819f19dc1b88373042601342c1874705b60b640168376809b115c01c905f009901160228d1f106a033c382909f096d011622b800d024e080c3828039008a0136026821e824f00ac1ce81270bbe1c12071c87700bd023e018856d0cee153c002800d119614340718193011e07ec156817320be12dc08f408f801a00c42b680050a9e23b40a6853f0a1a232c7ef8197011e23820cbc53f000623820a6c0050062038c2a7850d001a15b44658193106a23b4015839105ae05342ef812b042202ea0c9c56d0cee049c216909f20be1c12071c54f01c5062e2c2858d0c8e080c0f5418985120852025c173009500c600681430061051e62e802b04060b9a04cc01304060e6404c8192825f00ac09387b3199e0b8a037c3fd09860aec2184031800a143c037904d002a176c03a806b0062017a071c8490a2214fc43b818880df043c2878483046a41342ed81a90062038c7528e9d1b360f2c55d4031a09a176c0378030800b0034002860d028e05d409786e304ae04b41d7818a825f04bc0a383af06ca06d40e9412f828e18340ba80750ada11a43e2870d1186065c085812f06ca0fa20cbc541019a115c01584ab03f600e402641478c1a051a0c9c24519e1064633c870d0f6a00aa0a3c5db18ba21fc0ba802b025e051c3b1821482eb080c1cd8704800b00340a1800482e715cc0fd858a82db000c047c305112d0016002800d0a7e05ac0b686770a2a01b46b8808f1f7605cc2ee803904e505ce2b688eb0b0607ec46981490f6d05b6002816b02da14fc2ed806d03363eec003827282db001428a416b860e000a0b4cb5b0606225a00cc6190a7e130c28c84a30a6600643058c62800b19cc18d904d0a9e0a14373800482cf0a0c0dc41478cf20a0206ec163036603b40ea40b78712348a006c00d01ba21dc05b410d85520c0c17e8954816f02dc006c00d054e34d456440ff993604b4382877507320c343c4820f0b5217c2078c29105fa0ad206ec1cf001902de00681cf016d033615780dc816f) (ReplayFast.packedGroup 6 0x14b400e86a10bb2421c16b83528033006404381cd051e117c5cb4007854a001a01dc2ed05ee24aa01cc6270b2100d611d80a4806300547ef802500621fb434a8015004e00a41f3901d0f621564250885f077a18d41f74031802a3f7c0128695004e00a43f685a3203a1ec42ac84a110be0eec22f8565096d00be1b58afa8057000c5924025804a0004563800305da2c92012c003164a0bcc5c8402180422af400182ed16310086001800117160bcc58c401f8442388c1ed83c11b8d006e10181fb0055005e112822d1bad004e0018b44801f02040438422801b000c1754007814209e4118400581720a5a001c0050006021c0078fdf0fd9000e0018005000e0c7448c40078002000e0018005001a05e4003400d800a000c004c0b3052d001e051821a8007000c2a78005030a241a001c007000a02cc0588779000604b482481cf171a198400488930019000e002885b010620e4040800f010a0084009828f02f2081c00181cd106200e444f8863105623f43f8880b011a08cc0fb8e628007001405880b30ef2003c010828f040e000c0bc80831072007401d818510c620ac46287f11166019c405400382f20014058800f06c200e42a38fdf000609f2009c007039e001400980b10a8a216c059861d004608d43bc801711ee05b42ed876080270014003885b010620e43d78017010e02043fd904d109a134422f82670c56160c2108030801302c412b4007800a0024012800f0162001c009801b054619dc0f4856d0e02166c0b384bf003e075c1db84c100ea216c059801d0c3e1f2c2c18fe508660c2c4464025800a001c0048013054619dc0f485cb0295007e3dc830f10dd006e2a780138546001405980b1003e1de42cc87188013001c00282ff0ce61dec003800505fe05e442d80b30162003c30e877900ea03c439480090a0209b422f88290892004c30587cf06062bea009cf75044638aa004c007000a0bfc05880b30ef21e141388105001233541ae40078002001a006c023020d001e00287d7060620ba002c005001a001c01a80010026009466d4007801a001c002856d048e0eda006c007000a0f8c0028035000e4104006869700020edc14c817903fa1a7c062801d0c82042404884fb03b100360028007076e1b840fe809d048d001e0028007001a004c01a8cdb003600962298db88037001c00282a30026336c38083750585001e002800720a20edc151904101e604d4339801d0027001400680350531001e002801301be000401f801b000e01f402b8060803700fc0028035003600bc65681f5004a0ed4038803d009a011a01ec005006a0094000802f007e006c00981fd054600f453c80d9009630fa01ec005006a0094000802f007e006c02082990026081402480ef007a16140fe80e902ca0d5436184531129011e5fb89ed14c2045c0af8cb510c10106002801b040a004c01a8025005e000401f804901de00f40fe80df0546160c335805b10aa017c0238071070a30fc020865d023a29e4353405f86aa0364309836a80b7000414c4049995a169c2588513219a0b7411a804905d100fe002801b002607f41518101007e191436b800102020762017c013000a006c10281fd004a00d402d805f01de05543c083910bb6040c002801b03fa004c012805b005e00040ef800701be232c030c6810f2a1cf40df830b173d00be00280250026006c0fe820500b6000406f80350546017c07781550f020e442ed802f01b218c4433402f805e286c081881b008e2a044658c7f187e180416a405f80020a8c12c86451f92076202dc2a3020214a45be803e80930124184896f131a267c48783a1011a39da024c04912ba2eb46938ba280af0c2c53d404d8cba013402b84d513ca2184523405793e22184533404d97f613545e0404b90360cac62b8bf3016e306a024c28b171d00d610083b6804b00140098673004a0a8c12c80c7076d009633982a3071a410401f81fd076d006e1db800480274104002400d80020012004c64700b5001600280091a6a2b2400281cf0013001400d850114a20734002801b0a02003400980250eea080c528828f035231742b68049021e03341d786dd0b66084405785f10c3e0b640044025803600142808a51039a004c002801b0a02174c528800d0ada085c012810f006a012c0b985bb0406033423783af09b21dfa025c5830072017a01ac10f14a2149404c86a100ea0c4a012c0970eae20ec21b80f50b06042c01281188037001400d87fb14a20734002801b0ff6004c33b800d0ada16141fb87750406294407b81a9009212c4289810f00ae12dc0ed82d9024a071c168814f006901262b6858501ea1b5c1648cfb0319006e00980050baa29440e680130baa29440068005035e03dc2e9856d0cee012c2588513021e015c03085bb219a12dc00d83650099006e2e985bb219a12dc2b686770b5229440e382d1003610cc0244061870a160c01c82c70222286c12d86030f1e079a02bc52501322d64350404b94a203dc2e986770a4603d436b81750c9e012c02b8e7f0b06126c0a483fb0319015e32890f903da00942a4404b8bba0e5413b81268027001400680130a02012a026c2df038e006a009c00d000a004c025ca51038e1dfa009c005002607341534013854e001409486730d0e0034205801302e62154025804d219a02ba026c1730b16))) (q (q (ReplayFast.packedGroup 6 0x2ebc09c8ba48027003c00682f705e6257a007c00d05ee00f4025800100590036015800f0006004c0008019128e00345a18501143a142c0248b3d0c962cdc26a80150585004e001803d1525003e001803d1526004c0078003000200645a8894720722d342e485d90d0a32ec452806b0c8e2cf42c283a11ec2088c82f8e16802700fc009800c801f003c0108013800200bc0094021801e003401f400f800600f4007802100922a4a010c0290045003e001800f128e00a400c400f80060084268800f09ce13543528b38801f00842688003001e136c3528b32805300f42e780031676000400f8a910052134449b904900762a2c54483a1008e1c9c54340498636040436f40478006008429e8a928043412459d8003167a000c59b802100062d32010c0031696112435c8533004100f617e8003007a0bb4589403d85da0c0c15b8003005a251a01dc509003d00b6016801f008e00be024802d003e00fa016c03d0a1600ec82485bf09a20084012804d05da2bc457182ed16762bdc336853308ce08241d0802d209e0f9c3a686cd0b3e1674304856b005d013601d803d0bb2142c2688025209200840018b4b00062cf459d853308ce000c02684490a9a1d9c37d904f169901360018b508077000c01d8503009201341768b52809b00ec2818049160100ee01d803d808e000c01e8a92808f0bb417c8b00807b0c145a9403b8042000c2858199007a00ec44b82ed19dd00ee0238225043a00ec79a40479efa08ac1168f17213e378a01ed0370006229201dd09f049100860018b4700420bb4575402180020bcc5d3401182fa05ec0088020806b038c0008046805b14cc7e184670cd20e8426d84ac8053000c17b802c80430acc0d18324803f1a2c2ec8001005241345498029003e24dc01a80210d0e192c5ff86a5209a2b8c563820900aa0e8426d805915f6013409f8f5c803f008400f8bff0d4a413409e8025007604f408d83a109c60ed47708d5f1d3900d60008aff00530bb4014904d0d6e2d42014c2ed0052413415b803d039e251a014c0210d4a413459e802507422ffc01a8a4b0c4a1a1c3228b4b0892136c0148fa2806b0bb4352904d167a0adc01086870c9619245ff8025074200d401e8947039e2d2c02c8b4f009a04fc1228f5d0446427c709403589b613545a586c5166d00a63f78456804300845ff904d05da2d32010c00117fe2bda00fc6870c962ffc06f82c3003e015c57b401f8d6e1a945ff80df0d0e1924826868b0c960b0c014805b00a2017424c8a4b0bd21d7422b80210b06229482f801f043a00d202ec2ed15a90146343864b01be0b0c014805b00ba41345ff86870c92037c45285e90d4a14fc014864b058608241768af1112e01447bb405d85da2b6a02dc0570d161764343864b01be0b0c3528ae300b62bc42698aff158e112469586b880b71a1c32580df058611d40e681cf01c1015e176802880ab073c57840298d161764343864b01be0b0c8268a930cbe1a9459e864916a2016c4e980e706762cdc2f4875d16962cc4014805500ae180c2a8405b8d0e192c06f82c3209a2a4c3248a190392039459b40578a662d1a029c05305ee0c24587405392860bcc4ad405189b60092026c56f0d2a0ed404490088097000449b404980060682023c00316a901160288afc802f005c6ff82231e95010684f900e8027004c00080e2807f000c5a9403d800600b61818a9280532cc42238b508047006400189468033000c1848b12802b006400a8023202a12dc1d980c303ba00a407e802d04ea0a64018c187040239fa016c6b705d62c42014d015096e07740098cb70d16176414b4023a02a0c2400e8019002a008c45380ef076603e425b817f005200c46f0822d005a3de2018c4b7044a088c717802da26a3f947f64029805a087411282231b9a36f471790b9117600a46c4402d85e60c247b78de11dfe3b040608053045a01ec0d2868d1ef2426445d81231ef500a60d2807b05e60c2413782231c6236b4712842f019202fc69940239e8e088c6fe401da01e006e1d58006803309e40d9835e802b005438d90ef1c3e186a00acbff1149003e001800f002a2cd2007c00f1735005600082ed15ad003e1798b3480171934476800b05ae3f7c007400b80160974326858b0722417c007d0050fd9002e3268695001609942c5806902dd002e34f864d0c8a1a540058583184e003c00a8425084e114480e909f0a32129405d84191ade113c13c84350b7a0fc42cb83192165005600590b8801f003c01381b30339003e34f8583184e00c400d400b8a5a12f400c809b0a5a002c0e0801d002a1134498800f0722008c0cf8029003605dc0d6402980ba0bba011c00b003a005422683910a5a003c076814704a2002c00e8015089a0e44296800f01da00fa00ec0f90229005600c8015003a00a401185d905dd00a600a802d0052051a016c52d010e2ec2014c00b002a070400c809b0a5a03b40cf817721da04dc7ed802d1fa9007600581cb003a117a011c583026d00560058019013614b40118027072215c4022858b0d420704322905d0e461a1c564400b813614b401e800b008e01040148027002a0e443108abf1fca15941bf86970f822062020c00b00823f94843819c808f006410082ee8083026c49880a9001700f400c809b1faa02ac22f800a807f006400d82ee807b) (ReplayFast.packedGroup 4 0x7c55b401181961d0a004c0130531001e009800d000e089410e82cb0012004400a909f002d0056009800920c900468328f228013003400382cf043a08940018009070e0e7c75a400984ba0034179803d001e2adc0078003002a003c00680070596089400982f9000600e400b8151219a0a5c161815904f6192c32a8f910bea1cac3448534800f004c00682f7007a000c00c8063006608b43ec8009007206c41d983a91d22001c12a82630d4239bc05e80371e06063c0084007803208b400980630fb20ea479e800d001200e417c82f7007a0a4c13d8093000e24dc0ab8d4b0d16098429a872b0641001e000800680130d94003c0130006001451b801900c61f64009829904ba003417c82f3007a000c00b8009156a001c52e40098032018c00b800d045a00e40098005053200243ec82f705e600f40108ab680330034179803d001e2adc00c8de500060e7c00780191bca0034001803900820d6200dc00d05ee00f401689368033004c00682f9007a006400d80190002003417c801305e62b9c5da40198032004c00682f3004a173c5db402184ba000c0fc81ff000e229c65d8d8f0f75006e3a780448033004c01e9037004a00042e485cf15e5005600d83588027003417c800f05e62ee4009800f001a0bcc00190390bb232ec45283b51722)) (q (ReplayFast.packedGroup 3 0x5e00682f9001e004c01a80170032417c3f482988033003c003801302c60a6413a80f901fa00c200bc00d05f200d4007815d001100560068345108a1be400982990006014c0068345004a0bdc179895708be1124100804e800f004400080070026000c00a80050265005600380130006001409d801702a61a9400a40178022002621f8008802b0044000800d05f20bcc5dc4011801a0bdc01e8937005a002e00682f3007a2ada003c00d05e600f406a80cb000e0b1455b80cb000e0354162801a800f032c06b80d5004e001c00882c3002a15fc32c86950016321200ac00d05ee00f449b82f3002a00b456440158d06) (ReplayFast.packedGroup 2 0x88001001a0be41798bb9000a000c0088b3b0281001600682f7007a001c49b802d0009001e000800580160014001801d06b10016007800d05e600f455b80170012010c004901500324054009800f000a00340038171002900260078007002600340b08171000a00240ae8015802a0742004c00f0011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28975 : (runProg 6 (evenMask 217) (s28975,get4 s28975 0) p28975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h63 h64 h80 h84 h88 h94 h100 h103 h109 h114 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s28975 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4224 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z908 114),Z5194,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1925,(R Z5730 u109 109),Z1925,Z1925⟩,⟨(R u62 Z2781 62),Z6855,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4494 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u46 46),(R (R Z5872 u63 63) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3092 u64 64),Z7046,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z482,(R (R Z4720 u63 63) u127 127),Z482,Z482⟩,⟨(R u28 Z1407 28),(R (R Z5417 u63 63) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2274,Z6356,Z2274,Z2274⟩,⟨Z3524,Z7329,Z3524,Z3524⟩⟩,⟨⟨(R Z651 u109 109),Z4861,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1704 65),Z5582,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2596 114),Z6723,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3826,Z7632,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4298,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z974 20),(R (R Z5221 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1973 u118 118),Z5758,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6872,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4550 u63 63) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u57 Z1248 57),Z5338,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z6016,Z2196,Z2196⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z7159,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z517,Z4782,Z517,Z517⟩,⟨(R Z1495 u94 94),(R Z5451 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2320 u46 46),Z6448,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3642,Z7533,Z3642,Z3642⟩⟩,⟨⟨Z705,(R (R Z4897 u63 63) u127 127),Z705,Z705⟩,⟨Z1773,(R Z5617 u109 109),Z1773,Z1773⟩,⟨Z2643,Z6750,Z2643,Z2643⟩,⟨Z3873,Z7822,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4340 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z5251 u100 100),Z1054,Z1054⟩,⟨Z2041,(R Z5792 u109 109),Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4608,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5356 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2230,Z6104,Z2230,Z2230⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z549 28),Z4809,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1554,(R Z5484 u109 109),Z1554,Z1554⟩,⟨(R (R Z2449 u103 103) u109 109),Z6596,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3712,Z7598,Z3712,Z3712⟩⟩,⟨⟨(R u80 Z785 80),Z4938,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1823,(R Z5661 u100 100),Z1823,Z1823⟩,⟨Z2672,Z6793,Z2672,Z2672⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4414,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨Z2083,(R Z5833 u109 109),Z2083,Z2083⟩,⟨Z3018,Z6926,Z3018,Z3018⟩⟩,⟨⟨Z452,(R (R Z4669 u63 63) u127 127),Z452,Z452⟩,⟨(R Z1389 u92 92),Z5388,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2250,Z6224,Z2250,Z2250⟩,⟨Z3430,Z7274,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z590 80),(R Z4838 u100 100),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1605 u127 127),(R Z5528 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u80 Z2493 80),Z6664,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3756,Z7616,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),(R Z4993 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1839,Z1839⟩,⟨Z2723,Z6814,Z2723,Z2723⟩,(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z926 20),Z5201,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1945 u46 46),(R (R Z5737 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2825,Z6859,Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4504 u100 100),Z247,Z247⟩,⟨(R u88 Z1210 88),Z5317,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2169,Z5956,Z2169,Z2169⟩,⟨(R (R Z3121 u92 92) u122 122),Z7062,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z486,Z4736,Z486,Z486⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5427,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2284,Z6392,Z2284,Z2284⟩,⟨Z3581,Z7367,Z3581,Z3581⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4869,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1723,(R Z5588 u100 100),Z1723,Z1723⟩,⟨(R (R u114 Z2610 114) u122 122),Z6727,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3831,Z7682,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5228,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1981 7),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2900 u24 24) u64 64),Z6876,(R (R Z2900 u24 24) u64 64),(R (R Z2900 u24 24) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4560 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),Z5342,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6036,Z2207,Z2207⟩,⟨Z3323,Z7176,Z3323,Z3323⟩⟩,⟨⟨Z523,Z4789,Z523,Z523⟩,⟨Z1499,Z5457,Z1499,Z1499⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3651,Z7552,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z722 7),Z4901,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨Z2649,Z6758,Z2649,Z2649⟩,⟨Z3877,Z7827,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4356,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,(R (R (R Z5257 u63 63) u100 100) u127 127),Z1064,Z1064⟩,⟨Z2047,Z5799,Z2047,Z2047⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4620 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5365 u109 109),Z1341,Z1341⟩,⟨Z2238,Z6160,Z2238,Z2238⟩,⟨Z3385,Z7232,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z560 28),(R Z4814 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1580,Z5489,Z1580,Z1580⟩,⟨Z2454,Z6612,Z2454,Z2454⟩,⟨Z3718,Z7602,Z3718,Z3718⟩⟩,⟨⟨(R u80 Z796 80),Z4950,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1827,(R Z5668 u100 100),Z1827,Z1827⟩,⟨(R u20 Z2676 20),Z6800,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4024⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4424 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1141 7),(R Z5288 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z6963,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z461,Z4696,Z461,Z461⟩,⟨Z1393,(R Z5395 u109 109),Z1393,Z1393⟩,⟨Z2254,Z6245,Z2254,Z2254⟩,⟨Z3446,Z7283,Z3446,Z3446⟩⟩,⟨⟨Z609,(R Z4844 u100 100),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5538,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6680,Z2507,Z2507⟩,⟨Z3761,Z7620,Z3761,Z3761⟩⟩,⟨⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R Z5702 u100 100),Z1876,Z1876⟩,⟨Z2740,Z6822,Z2740,Z2740⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5206,Z961,Z961⟩,⟨Z1954,Z5747,Z1954,Z1954⟩,⟨Z2852,Z6864,Z2852,Z2852⟩⟩,⟨⟨Z269,(R (R (R Z4512 u63 63) u100 100) u127 127),Z269,Z269⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z5322,(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨Z2177,Z5976,Z2177,Z2177⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7105,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z490,(R (R Z4750 u63 63) u127 127),Z490,Z490⟩,⟨(R u28 Z1417 28),Z5441,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2291,Z6424,Z2291,Z2291⟩,⟨Z3606,Z7494,Z3606,Z3606⟩⟩,⟨⟨Z683,(R Z4876 u109 109),Z683,Z683⟩,⟨(R u114 Z1744 114),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2619,Z6735,Z2619,Z2619⟩,⟨Z3840,Z7796,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4313,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5233,Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u88 Z2911 88),Z6880,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u71 Z324 71),Z4582,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z5347,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6068,Z2213,Z2213⟩,⟨Z3335,Z7185,Z3335,Z3335⟩⟩,⟨⟨Z538,Z4795,Z538,Z538⟩,⟨(R u62 Z1510 62),(R (R Z5463 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,Z6488,Z2401,Z2401⟩,⟨Z3674,Z7562,Z3674,Z3674⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4923,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5648,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2659,Z6762,Z2659,Z2659⟩,⟨Z3986,Z7838,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4364,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1074,Z5263,Z1074,Z1074⟩,⟨Z2054,Z5812,Z2054,Z2054⟩,⟨(R u121 Z2960 121),Z6899,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4642 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1353,Z5371,Z1353,Z1353⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨Z3412,Z7259,Z3412,Z3412⟩⟩,⟨⟨Z574,(R (R Z4825 u63 63) u127 127),Z574,Z574⟩,⟨Z1585,(R (R Z5507 u63 63) u127 127),Z1585,Z1585⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6632,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3733,Z7606,Z3733,Z3733⟩⟩,⟨⟨(R u80 (R Z805 u72 72) 80),Z4962,(R u80 (R Z805 u72 72) 80),(R u80 (R Z805 u72 72) 80)⟩,⟨Z1831,(R Z5676 u100 100),Z1831,Z1831⟩,⟨(R u20 Z2686 20),Z6804,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4466 u63 63) u127 127),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6970,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z470,Z4704,Z470,Z470⟩,⟨(R u28 Z1398 28),(R (R Z5402 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2258,Z6268,Z2258,Z2258⟩,⟨Z3456,Z7289,Z3456,Z3456⟩⟩,⟨⟨Z623,(R (R (R Z4848 u63 63) u100 100) u127 127),Z623,Z623⟩,⟨(R u65 Z1689 65),Z5547,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6692,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3787,Z7624,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1897,Z1897⟩,⟨Z2764,Z6827,Z2764,Z2764⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4274,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),Z5211,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R (R Z5751 u63 63) u127 127),Z1963,Z1963⟩,⟨(R (R Z2872 u103 103) u127 127),Z6868,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z292,Z4528,Z292,Z292⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),(R Z5332 u109 109),(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,⟨(R Z2186 u122 122),Z6000,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3183 62),Z7147,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z497,Z4774,Z497,Z497⟩,⟨Z1461,(R Z5445 u100 100),Z1461,Z1461⟩,⟨Z2308,Z6436,Z2308,Z2308⟩,⟨Z3613,Z7499,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z691 80),Z4886,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u114 Z1757 114),Z5608,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2634,Z6743,Z2634,Z2634⟩,⟨Z3861,Z7808,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1047,Z5245,Z1047,Z1047⟩,⟨(R u7 Z1996 7),Z5784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z6884,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4592 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1300 28),(R Z5352 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2222,Z6080,Z2222,Z2222⟩,⟨Z3355,Z7218,Z3355,Z3355⟩⟩,⟨⟨Z544,(R Z4801 u100 100),Z544,Z544⟩,⟨(R u62 Z1518 62),Z5474,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2425 u63 63),Z6580,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3696,Z7572,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z745 71),Z4933,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,(R (R Z5652 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2663,Z6773,Z2663,Z2663⟩,⟨Z4000,Z7847,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4376 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u24 24),(R (R Z5267 u63 63) u127 127),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5819 u109 109),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6911,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4660,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5380,Z1381,Z1381⟩,⟨Z2246,Z6208,Z2246,Z2246⟩,⟨Z3424,Z7264,Z3424,Z3424⟩⟩,⟨⟨Z581,Z4833,Z581,Z581⟩,⟨(R Z1601 u127 127),(R Z5522 u100 100),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2485,Z6648,Z2485,Z2485⟩,⟨Z3739,Z7612,Z3739,Z3739⟩⟩,⟨⟨(R u80 (R Z810 u72 72) 80),Z4976,(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1835,(R (R Z5685 u100 100) u109 109),Z1835,Z1835⟩,⟨(R u114 Z2703 114),Z6810,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4478 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5308,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2157 u46 46),(R (R Z5868 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3060 121),Z7024,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,Z4712,Z478,Z478⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5413,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2262,Z6281,Z2262,Z2262⟩,⟨Z3517,Z7325,Z3517,Z3517⟩⟩,⟨⟨Z646,Z4856,Z646,Z646⟩,⟨(R u65 Z1698 65),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,Z7628,Z3806,Z3806⟩⟩,⟨⟨Z895,Z5052,Z895,Z895⟩,⟨(R (R Z1921 u103 103) u109 109),(R (R Z5716 u63 63) u127 127),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨(R Z2770 u118 118),Z6850,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4228,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z909 114),(R Z5196 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1928,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1928,Z1928⟩,⟨(R u62 Z2786 62),Z6856,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4496 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5313,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2163,Z5874,Z2163,Z2163⟩,⟨Z3105,Z7047,Z3105,Z3105⟩⟩,⟨⟨Z483,Z4722,Z483,Z483⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5420,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2278,Z6372,Z2278,Z2278⟩,⟨Z3527,Z7330,Z3527,Z3527⟩⟩,⟨⟨Z652,Z4864,Z652,Z652⟩,⟨Z1706,(R (R Z5583 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u114 Z2602 114),Z6724,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3827,Z7654,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4300,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5222,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z1974 u118 118),Z5759,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6873,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4552 u63 63) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u121 Z1265 121),(R (R Z5339 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨Z3318,Z7167,Z3318,Z3318⟩⟩,⟨⟨Z518,Z4785,Z518,Z518⟩,⟨(R Z1496 u94 94),(R Z5452 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2386 126),Z6460,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3645,Z7537,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),Z4898,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1777,Z5623,Z1777,Z1777⟩,⟨Z2645,Z6751,Z2645,Z2645⟩,⟨Z3874,Z7823,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4342,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R Z5254 u100 100),Z1056,Z1056⟩,⟨Z2042,(R Z5794 u109 109),Z2042,Z2042⟩,⟨(R u57 Z2948 57),Z6892,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z387,Z4610,Z387,Z387⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5360 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2233,Z6108,Z2233,Z2233⟩,⟨Z3378,Z7224,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z554 28),Z4810,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1574,(R Z5485 u109 109),Z1574,Z1574⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6600,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3713,Z7599,Z3713,Z3713⟩⟩,⟨⟨(R u80 Z787 80),(R Z4940 u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1824,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1824,Z1824⟩,⟨(R u20 Z2673 20),Z6794,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z4014⟩⟩,⟨⟨⟨Z141,Z4416,Z141,Z141⟩,⟨(R u88 Z1114 88),(R (R Z5276 u63 63) u127 127),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u57 Z2086 57),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3020 57),Z6947,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,(R (R Z4670 u63 63) u127 127),Z453,Z453⟩,⟨(R Z1390 u92 92),(R (R Z5389 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2251,Z6232,Z2251,Z2251⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩,⟨⟨(R Z596 u92 92),(R Z4839 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1606,(R Z5530 u100 100),Z1606,Z1606⟩,⟨(R u80 Z2495 80),Z6668,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3758,Z7617,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R Z4998 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1842,(R Z5699 u100 100),Z1842,Z1842⟩,⟨Z2731,Z6815,Z2731,Z2731⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,Z5203,Z943,Z943⟩,⟨(R Z1948 u46 46),Z5743,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2826,Z6860,Z2826,Z2826⟩⟩,⟨⟨Z259,(R Z4506 u100 100),Z259,Z259⟩,⟨(R u88 Z1212 88),Z5318,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2171,Z5960,Z2171,Z2171⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7089,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z487,(R Z4739 u100 100),Z487,Z487⟩,⟨(R u28 (R u20 Z1412 20) 28),(R (R Z5430 u63 63) u127 127),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2287,Z6400,Z2287,Z2287⟩,⟨Z3586,Z7377,Z3586,Z3586⟩⟩,⟨⟨(R u80 Z679 80),Z4872,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1725,(R Z5589 u100 100),Z1725,Z1725⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6729,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3833,Z7683,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4308,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5230,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1984 7),Z5770,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2902 u24 24) u64 64),Z6877,(R (R Z2902 u24 24) u64 64),(R (R Z2902 u24 24) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4562,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z5343,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2208,Z6040,Z2208,Z2208⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩,⟨⟨Z525,Z4790,Z525,Z525⟩,⟨(R u62 Z1504 62),Z5460,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2393 126),Z6476,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3653,Z7553,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4903 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R (R Z5637 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2655,Z6759,Z2655,Z2655⟩,⟨Z3878,Z7828,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4358,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5258,Z1070,Z1070⟩,⟨Z2051,Z5800,Z2051,Z2051⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4624 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1346 28),Z5366,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2239,Z6168,Z2239,Z2239⟩,⟨Z3386,Z7233,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z562 28),Z4819,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1581,(R (R Z5493 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2459,Z6616,Z2459,Z2459⟩,⟨Z3719,Z7603,Z3719,Z3719⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4951 u63 63) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1828,(R Z5670 u100 100),Z1828,Z1828⟩,⟨Z2683,Z6801,Z2683,Z2683⟩,Z4030⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4442,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1143 7),(R Z5290 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R (R Z5849 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6965,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z464,Z4698,Z464,Z464⟩,⟨(R u28 Z1395 28),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2255,Z6248,Z2255,Z2255⟩,⟨Z3447,Z7284,Z3447,Z3447⟩⟩,⟨⟨Z615,(R Z4845 u100 100),Z615,Z615⟩,⟨(R u1 Z1672 1),Z5540,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6681,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3762,Z7621,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5011 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R Z5703 u100 100),Z1879,Z1879⟩,⟨Z2741,Z6823,Z2741,Z2741⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4260,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R Z5207 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,Z5748,Z1955,Z1955⟩,⟨Z2855,Z6865,Z2855,Z2855⟩⟩,⟨⟨Z270,Z4516,Z270,Z270⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R (R Z5326 u63 63) u127 127),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨Z2180,Z5980,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7139,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z491,Z4768,Z491,Z491⟩,⟨Z1447,(R (R Z5442 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2292 u100 100),Z6428,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3608,Z7495,Z3608,Z3608⟩⟩,⟨⟨Z685,(R Z4881 u109 109),Z685,Z685⟩,⟨(R u114 Z1746 114),Z5604,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2620,Z6740,Z2620,Z2620⟩,⟨Z3854,Z7798,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R (R Z5234 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u88 Z2914 88),Z6881,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u71 Z325 71),Z4584,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5349,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,Z6072,Z2217,Z2217⟩,⟨Z3337,Z7209,Z3337,Z3337⟩⟩,⟨⟨Z540,Z4796,Z540,Z540⟩,⟨(R u62 Z1513 62),Z5464,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,⟨Z3675,Z7563,Z3675,Z3675⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4924,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5649 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2660,Z6763,Z2660,Z2660⟩,⟨Z3988,Z7843,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4366 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,Z5264,Z1075,Z1075⟩,⟨Z2055,(R (R Z5813 u63 63) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5372 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2243,Z6188,Z2243,Z2243⟩,⟨Z3413,Z7261,Z3413,Z3413⟩⟩,⟨⟨Z576,(R Z4826 u100 100),Z576,Z576⟩,⟨Z1590,(R (R Z5508 u63 63) u127 127),Z1590,Z1590⟩,⟨(R (R Z2479 u16 16) u64 64),Z6636,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3735,Z7607,Z3735,Z3735⟩⟩,⟨⟨(R u80 (R Z806 u72 72) 80),(R (R Z4965 u63 63) u127 127),(R u80 (R Z806 u72 72) 80),(R u80 (R Z806 u72 72) 80)⟩,⟨Z1832,(R Z5678 u100 100),Z1832,Z1832⟩,⟨(R u114 Z2693 114),Z6805,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z4044⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4472 u100 100),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u109 109),Z5864,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3048 121),Z6976,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z472,(R (R Z4706 u63 63) u127 127),Z472,Z472⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5409,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2259,Z6272,Z2259,Z2259⟩,⟨Z3501,Z7290,Z3501,Z3501⟩⟩,⟨⟨Z625,Z4850,Z625,Z625⟩,⟨(R u65 Z1692 65),(R (R Z5550 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6695,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3789,Z7625,Z3789,Z3789⟩⟩,⟨⟨Z859,(R (R Z5028 u63 63) u127 127),Z859,Z859⟩,⟨Z1903,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1903,Z1903⟩,⟨(R Z2766 u118 118),Z6828,(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R (R Z4120 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4280,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5214 u109 109),Z969,Z969⟩,⟨Z1965,(R (R Z5752 u63 63) u127 127),Z1965,Z1965⟩,⟨(R Z2873 u127 127),Z6869,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z293,Z4540,Z293,Z293⟩,⟨Z1235,Z5333,Z1235,Z1235⟩,⟨(R Z2187 u122 122),Z6004,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3192 62),Z7153,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z503,Z4775,Z503,Z503⟩,⟨Z1470,(R Z5447 u100 100),Z1470,Z1470⟩,⟨Z2310,Z6440,Z2310,Z2310⟩,⟨Z3620,Z7500,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z693 80),Z4887,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u114 Z1758 114),Z5610,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2635,Z6744,Z2635,Z2635⟩,⟨Z3863,Z7810,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,(R (R Z5246 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2938 57),Z6885,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4594,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u28 Z1302 28),(R Z5353 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨Z3359,Z7219,Z3359,Z3359⟩⟩,⟨⟨Z545,Z4802,Z545,Z545⟩,⟨(R u62 Z1519 62),Z5479,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2427 u63 63),Z6584,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3707,Z7573,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z748 71),Z4934,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,(R Z5654 u100 100),Z1820,Z1820⟩,⟨Z2664,Z6774,Z2664,Z2664⟩,⟨(R Z4002 u100 100),Z7849,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u24 24),Z5270,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6912,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4662,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5381 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2247,Z6212,Z2247,Z2247⟩,⟨Z3425,Z7265,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z583 80),Z4835,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1602 u127 127),(R Z5523 u100 100),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u80 Z2487 80),Z6652,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3741,Z7613,Z3741,Z3741⟩⟩,⟨⟨Z811,Z4977,Z811,Z811⟩,⟨Z1836,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),Z1836,Z1836⟩,⟨(R (R Z2717 u84 84) u100 100),Z6811,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4484 u100 100) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5309 u63 63) u127 127),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R Z2159 u46 46),Z5869,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3069 u127 127),Z7026,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z479,Z4714,Z479,Z479⟩,⟨(R u28 Z1404 28),(R (R Z5414 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2269,Z6284,Z2269,Z2269⟩,⟨Z3519,Z7326,Z3519,Z3519⟩⟩,⟨⟨(R Z647 u109 109),Z4857,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1700 65),(R (R Z5571 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6713,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3821,Z7629,Z3821,Z3821⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z5053 u63 63) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1922 u109 109),Z5723,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2771,Z6851,Z2771,Z2771⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4240,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z910 114),Z5197,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1931,Z5734,Z1931,Z1931⟩,⟨(R u62 Z2787 62),Z6857,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4500 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5315 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z5906,Z2164,Z2164⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7048,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4730 u63 63) u127 127),Z484,Z484⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5421,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2280,Z6376,Z2280,Z2280⟩,⟨Z3531,Z7334,Z3531,Z3531⟩⟩,⟨⟨Z657,Z4866,Z657,Z657⟩,⟨Z1712,(R (R Z5585 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6725,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3829,Z7662,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5223 u100 100),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z1975 u118 118),(R (R Z5760 u63 63) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2878,Z6874,Z2878,Z2878⟩⟩,⟨⟨Z298,Z4554,Z298,Z298⟩,⟨(R u121 Z1268 121),(R Z5340 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2202,Z6024,Z2202,Z2202⟩,⟨Z3319,Z7168,Z3319,Z3319⟩⟩,⟨⟨Z519,Z4786,Z519,Z519⟩,⟨(R Z1497 u94 94),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2388 126),Z6464,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3647,Z7547,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z719 7),Z4899,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R (R Z5624 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2646,Z6756,Z2646,Z2646⟩,⟨Z3875,Z7824,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4350,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,(R Z5255 u100 100),Z1058,Z1058⟩,⟨Z2043,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2043,Z2043⟩,⟨(R u121 Z2954 121),Z6893,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4616,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5361 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2236,Z6124,Z2236,Z2236⟩,⟨Z3382,Z7225,Z3382,Z3382⟩⟩,⟨⟨Z555,Z4811,Z555,Z555⟩,⟨(R Z1577 u63 63),(R Z5486 u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6604,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3715,Z7600,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z790 80),Z4941,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1825,(R Z5663 u100 100),Z1825,Z1825⟩,⟨Z2674,Z6798,Z2674,Z2674⟩,Z4016⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4420 u63 63) u127 127),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5281,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3021 57),Z6953,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z456,(R (R Z4671 u63 63) u127 127),Z456,Z456⟩,⟨(R Z1391 u92 92),(R Z5390 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2252,Z6240,Z2252,Z2252⟩,⟨Z3443,Z7278,Z3443,Z3443⟩⟩,⟨⟨Z599,(R Z4840 u100 100),Z599,Z599⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u80 Z2498 80),Z6672,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3759,Z7618,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),(R Z5000 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1843,(R Z5700 u100 100),Z1843,Z1843⟩,⟨Z2732,Z6816,Z2732,Z2732⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4252 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,Z5204,Z954,Z954⟩,⟨Z1951,Z5745,Z1951,Z1951⟩,⟨(R Z2850 u63 63),Z6861,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z267,(R Z4508 u100 100),Z267,Z267⟩,⟨(R u88 Z1217 88),(R Z5319 u109 109),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2173,Z5964,Z2173,Z2173⟩,⟨Z3124,Z7100,Z3124,Z3124⟩⟩,⟨⟨Z488,Z4742,Z488,Z488⟩,⟨(R u28 Z1413 28),(R Z5431 u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2289 u100 100),Z6404,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3589,Z7384,Z3589,Z3589⟩⟩,⟨⟨(R u80 Z680 80),Z4874,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1735 u50 50),(R Z5591 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6730,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3835,Z7782,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4310 u63 63) u127 127),Z35,Z35⟩,⟨(R u28 (R u20 Z990 20) 28),Z5231,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u7 Z1986 7),Z5771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2904 u24 24) u64 64),Z6878,(R (R Z2904 u24 24) u64 64),(R (R Z2904 u24 24) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4564,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R Z5344 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6052,Z2210,Z2210⟩,⟨Z3326,Z7182,Z3326,Z3326⟩⟩,⟨⟨Z529,Z4792,Z529,Z529⟩,⟨(R u62 Z1507 62),Z5461,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2394 126),Z6480,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3654,Z7557,Z3654,Z3654⟩⟩,⟨⟨(R u7 Z725 7),Z4921,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨Z2656,Z6760,Z2656,Z2656⟩,⟨Z3881,Z7830,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4360,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R Z5260 u109 109),Z1072,Z1072⟩,⟨Z2052,(R (R Z5801 u63 63) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2958 121),Z6897,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4636 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1347 28),Z5369,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2240,Z6172,Z2240,Z2240⟩,⟨Z3388,Z7235,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z566 28),Z4822,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1582,(R (R Z5502 u63 63) u127 127),Z1582,Z1582⟩,⟨(R (R Z2475 u46 46) u64 64),Z6620,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3721,Z7604,Z3721,Z3721⟩⟩,⟨⟨(R u80 Z800 80),Z4952,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1829,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1829,Z1829⟩,⟨(R u20 Z2684 20),Z6802,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z4034⟩⟩,⟨⟨⟨Z163,Z4458,Z163,Z163⟩,⟨(R u7 Z1145 7),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5850,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6967,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z467,Z4700,Z467,Z467⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5400,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2256,Z6260,Z2256,Z2256⟩,⟨Z3452,Z7287,Z3452,Z3452⟩⟩,⟨⟨Z620,(R Z4846 u100 100),Z620,Z620⟩,⟨(R u1 Z1674 1),(R (R Z5541 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6684,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3763,Z7622,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1885,Z1885⟩,⟨Z2744,Z6824,Z2744,Z2744⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4264,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z5208,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R (R Z5749 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2858,Z6866,Z2858,Z2858⟩⟩,⟨⟨Z290,Z4520,Z290,Z290⟩,⟨(R u88 (R Z1232 u72 72) 88),(R Z5328 u100 100),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨(R Z2183 u122 122),Z5984,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7145,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z492,Z4769,Z492,Z492⟩,⟨Z1450,(R Z5443 u100 100),Z1450,Z1450⟩,⟨(R Z2293 u100 100),Z6429,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3610,Z7496,Z3610,Z3610⟩⟩,⟨⟨Z687,(R (R (R Z4882 u63 63) u109 109) u127 127),Z687,Z687⟩,⟨(R u114 Z1755 114),Z5606,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2623,Z6741,Z2623,Z2623⟩,⟨Z3859,Z7799,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1044,Z5240,Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u88 Z2923 88),Z6882,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4586 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1282,Z5350,Z1282,Z1282⟩,⟨Z2219,Z6073,Z2219,Z2219⟩,⟨Z3351,Z7213,Z3351,Z3351⟩⟩,⟨⟨Z541,Z4797,Z541,Z541⟩,⟨(R u62 Z1515 62),Z5466,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2412,Z6572,Z2412,Z2412⟩,⟨Z3689,Z7564,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4925 u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5650,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2661,Z6766,Z2661,Z2661⟩,⟨Z3990,Z7844,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4368 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5265,Z1076,Z1076⟩,⟨Z2070,(R (R Z5815 u63 63) u127 127),Z2070,Z2070⟩,⟨(R u121 Z2962 121),Z6901,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨Z2244,Z6200,Z2244,Z2244⟩,⟨Z3415,Z7262,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z577 80),Z4829,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1591,Z5517,Z1591,Z1591⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6640,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3737,Z7608,Z3737,Z3737⟩⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z4966,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,⟨Z1833,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1833,Z1833⟩,⟨(R u114 Z2694 114),Z6806,(R u114 Z2694 114),(R u114 Z2694 114)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4474 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5306 u63 63) u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2136,(R (R Z5865 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z7003,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z473,(R (R Z4707 u63 63) u127 127),Z473,Z473⟩,⟨(R u28 Z1401 28),Z5410,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2260,Z6276,Z2260,Z2260⟩,⟨Z3503,Z7314,Z3503,Z3503⟩⟩,⟨⟨Z628,Z4852,Z628,Z628⟩,⟨(R u65 Z1694 65),(R (R Z5558 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6700,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3801,Z7626,Z3801,Z3801⟩⟩,⟨⟨Z864,(R (R (R Z5035 u63 63) u109 109) u127 127),Z864,Z864⟩,⟨(R (R Z1918 u103 103) u109 109),Z5713,(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨(R Z2767 u118 118),Z6848,(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4286,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5215,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1968,Z5754,Z1968,Z1968⟩,⟨(R Z2874 u103 103),Z6870,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),Z4546,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u57 Z1239 57),Z5335,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2188 u122 122),Z6008,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7154,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z514,Z4777,Z514,Z514⟩,⟨Z1472,(R Z5449 u100 100),Z1472,Z1472⟩,⟨(R Z2316 u46 46),Z6444,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3632,Z7506,Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R Z4888 u63 63) u127 127),Z696,Z696⟩,⟨(R Z1760 u100 100),Z5615,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2637,Z6745,Z2637,Z2637⟩,⟨Z3866,Z7813,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1050,(R Z5248 u100 100),Z1050,Z1050⟩,⟨Z2030,(R (R Z5787 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1313,(R Z5354 u100 100),Z1313,Z1313⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨Z3372,Z7221,Z3372,Z3372⟩⟩,⟨⟨Z546,(R Z4805 u109 109),Z546,Z546⟩,⟨(R u62 Z1520 62),(R (R Z5480 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2434,Z6588,Z2434,Z2434⟩,⟨Z3708,Z7576,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z5658 u100 100),Z1821,Z1821⟩,⟨Z2665,Z6775,Z2665,Z2665⟩,⟨(R Z4004 u100 100),Z7851,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4392 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 Z1103 88),Z5273,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5828 u109 109),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6919,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨Z1386,(R Z5382 u109 109),Z1386,Z1386⟩,⟨Z2248,Z6213,Z2248,Z2248⟩,⟨Z3427,Z7266,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z585 80),Z4836,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1603 u127 127),(R (R Z5524 u100 100) u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u80 Z2489 80),Z6656,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3753,Z7614,Z3753,Z3753⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4978 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,(R Z5689 u100 100),Z1837,Z1837⟩,⟨Z2719,Z6812,Z2719,Z2719⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5310,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2160,(R (R Z5870 u63 63) u127 127),Z2160,Z2160⟩,⟨Z3071,Z7032,Z3071,Z3071⟩⟩,⟨⟨Z480,Z4716,Z480,Z480⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5415,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2271,Z6288,Z2271,Z2271⟩,⟨Z3521,Z7327,Z3521,Z3521⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4858 u63 63) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1701 65),Z5577,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6717,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3823,Z7630,Z3823,Z3823⟩⟩,⟨⟨(R u114 Z899 114),(R (R Z5056 u63 63) u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1923 u103 103) u109 109),(R (R Z5724 u63 63) u127 127),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨(R u62 Z2774 62),Z6852,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4244,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z911 u84 84),(R Z5200 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z6858,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4502 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5316,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2167,Z5930,Z2167,Z2167⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7049,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z485,(R (R Z4732 u63 63) u127 127),Z485,Z485⟩,⟨(R u28 Z1410 28),(R Z5423 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2281,Z6380,Z2281,Z2281⟩,⟨Z3570,Z7364,Z3570,Z3570⟩⟩,⟨⟨Z660,(R (R Z4867 u63 63) u127 127),Z660,Z660⟩,⟨Z1713,(R (R Z5586 u63 63) u127 127),Z1713,Z1713⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6726,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3830,Z7668,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z980 20),Z5224,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1976 u118 118),(R Z5766 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2899 u64 64),Z6875,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4556,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),Z5341,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2206,Z6028,Z2206,Z2206⟩,⟨Z3322,Z7175,Z3322,Z3322⟩⟩,⟨⟨Z522,(R Z4787 u100 100),Z522,Z522⟩,⟨(R Z1498 u94 94),(R Z5456 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2390 126),Z6468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3649,Z7548,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4900 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1788,Z1788⟩,⟨Z2647,Z6757,Z2647,Z2647⟩,⟨Z3876,Z7825,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R Z5256 u100 100),Z1060,Z1060⟩,⟨Z2044,Z5798,Z2044,Z2044⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4618 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z5362 u63 63) u100 100) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2237,Z6148,Z2237,Z2237⟩,⟨Z3384,Z7226,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4812 u63 63) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1579 u63 63),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6608,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3716,Z7601,Z3716,Z3716⟩⟩,⟨⟨(R u80 Z794 80),Z4947,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1826,(R Z5665 u100 100),Z1826,Z1826⟩,⟨(R u20 Z2675 20),Z6799,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4022⟩⟩,⟨⟨⟨Z159,(R Z4422 u100 100),Z159,Z159⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),Z6959,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,(R (R Z4672 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1392 u92 92),(R Z5392 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2253,Z6244,Z2253,Z2253⟩,⟨Z3445,Z7279,Z3445,Z3445⟩⟩,⟨⟨Z606,(R Z4842 u100 100),Z606,Z606⟩,⟨Z1659,(R Z5534 u109 109),Z1659,Z1659⟩,⟨(R Z2501 u128 128),Z6676,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3760,Z7619,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1871,Z1871⟩,⟨Z2735,Z6817,Z2735,Z2735⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4254,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z5205,Z958,Z958⟩,⟨Z1952,(R (R Z5746 u63 63) u127 127),Z1952,Z1952⟩,⟨(R Z2851 u63 63),Z6863,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z268,(R (R (R Z4510 u63 63) u100 100) u127 127),Z268,Z268⟩,⟨(R u88 Z1223 88),Z5320,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2175,Z5968,Z2175,Z2175⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7101,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z489,Z4749,Z489,Z489⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5440,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R Z2290 u100 100),Z6416,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3596,Z7489,Z3596,Z3596⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4875 u63 63) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1743,(R Z5596 u100 100),Z1743,Z1743⟩,⟨Z2613,Z6731,Z2613,Z2613⟩,⟨Z3839,Z7783,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4312 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5232,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2910,Z6879,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z317 7),Z4578,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5345,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6056,Z2212,Z2212⟩,⟨Z3328,Z7183,Z3328,Z3328⟩⟩,⟨⟨Z535,Z4794,Z535,Z535⟩,⟨(R u62 Z1509 62),Z5462,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2396 u109 109),Z6484,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3663,Z7561,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4922,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1805,(R (R Z5646 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2658,Z6761,Z2658,Z2658⟩,⟨Z3974,Z7831,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1073,Z5261,Z1073,Z1073⟩,⟨Z2053,(R (R Z5810 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u121 Z2959 121),Z6898,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4640 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1349 28),Z5370,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2241,Z6180,Z2241,Z2241⟩,⟨Z3390,Z7258,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z573 80),Z4824,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1584,(R (R Z5505 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6628,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3722,Z7605,Z3722,Z3722⟩⟩,⟨⟨(R u80 Z803 80),(R Z4954 u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1830,(R Z5673 u100 100),Z1830,Z1830⟩,⟨(R u20 Z2685 20),Z6803,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4036⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4464,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u7 Z1146 7),Z5294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R (R Z5851 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6969,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z469,Z4702,Z469,Z469⟩,⟨(R u28 Z1397 28),Z5401,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2257,Z6264,Z2257,Z2257⟩,⟨Z3454,Z7288,Z3454,Z3454⟩⟩,⟨⟨Z621,(R Z4847 u100 100),Z621,Z621⟩,⟨(R u1 Z1675 1),Z5544,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6688,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3784,Z7623,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5020 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R Z5705 u100 100),Z1888,Z1888⟩,⟨Z2761,Z6825,Z2761,Z2761⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4266 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z5210 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1961,Z5750,Z1961,Z1961⟩,⟨Z2864,Z6867,Z2864,Z2864⟩⟩,⟨⟨Z291,(R Z4524 u109 109),Z291,Z291⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),Z5329,(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨(R Z2185 u122 122),Z5996,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7146,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,(R Z4772 u100 100),Z493,Z493⟩,⟨Z1459,(R Z5444 u100 100),Z1459,Z1459⟩,⟨(R Z2294 u100 100),Z6432,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3611,Z7498,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z689 80),Z4885,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1756,(R (R Z5607 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2632,Z6742,Z2632,Z2632⟩,⟨Z3860,Z7801,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4322 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5243,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5783,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6883,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4588 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R (R Z5351 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2220,Z6076,Z2220,Z2220⟩,⟨Z3352,Z7215,Z3352,Z3352⟩⟩,⟨⟨Z543,(R (R Z4798 u63 63) u127 127),Z543,Z543⟩,⟨(R u62 Z1516 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2414,Z6576,Z2414,Z2414⟩,⟨Z3691,Z7569,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z742 71),Z4932,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u103 103),(R (R Z5651 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2662,Z6772,Z2662,Z2662⟩,⟨Z3996,Z7846,Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4374 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5816 u63 63) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z6909,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4654,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5375,Z1379,Z1379⟩,⟨Z2245,Z6204,Z2245,Z2245⟩,⟨Z3422,Z7263,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z579 80),Z4831,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1600,(R (R Z5520 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u80 Z2484 80),Z6644,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3738,Z7611,Z3738,Z3738⟩⟩,⟨⟨(R u80 (R Z809 u72 72) 80),Z4975,(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨Z1834,(R (R Z5683 u100 100) u109 109),Z1834,Z1834⟩,⟨Z2697,Z6809,Z2697,Z2697⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R Z4476 u100 100),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5307,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2151,(R (R Z5867 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z7018,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z476,(R (R Z4708 u63 63) u127 127),Z476,Z476⟩,⟨(R u28 (R u20 Z1402 20) 28),(R (R Z5411 u63 63) u127 127),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2261,Z6280,Z2261,Z2261⟩,⟨Z3505,Z7320,Z3505,Z3505⟩⟩,⟨⟨Z631,Z4854,Z631,Z631⟩,⟨(R u65 Z1695 65),(R Z5562 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6704,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,Z7627,Z3803,Z3803⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z5041 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5715,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R Z2769 u118 118),Z6849,(R Z2769 u118 118),(R Z2769 u118 118)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4296,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z973 20),Z5218,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1971 u118 118),Z5757,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6871,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R Z295 u72 72),Z4548,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u57 Z1242 57),Z5337,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6012,Z2189,Z2189⟩,⟨(R u126 Z3198 126),Z7158,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z515,Z4780,Z515,Z515⟩,⟨Z1487,(R Z5450 u100 100),Z1487,Z1487⟩,⟨(R Z2318 u46 46),Z6445,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3633,Z7508,Z3633,Z3633⟩⟩,⟨⟨(R Z703 u94 94),Z4896,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R (R Z5616 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2638,Z6747,Z2638,Z2638⟩,⟨Z3868,Z7815,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4334,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,(R Z5249 u100 100),Z1051,Z1051⟩,⟨Z2031,(R (R Z5788 u63 63) u127 127),Z2031,Z2031⟩,⟨(R u57 Z2943 57),Z6888,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4602,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1322,(R (R Z5355 u100 100) u109 109),Z1322,Z1322⟩,⟨Z2225,Z6100,Z2225,Z2225⟩,⟨Z3373,Z7222,Z3373,Z3373⟩⟩,⟨⟨Z548,Z4806,Z548,Z548⟩,⟨Z1553,(R Z5481 u109 109),Z1553,Z1553⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6592,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3710,Z7577,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4936 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z5659 u100 100),Z1822,Z1822⟩,⟨Z2666,Z6778,Z2666,Z2666⟩,⟨Z4008,Z7852,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4408,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1105 88),Z5274,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6920,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z440,Z4668,Z440,Z440⟩,⟨(R Z1388 u92 92),Z5383,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2249,Z6216,Z2249,Z2249⟩,⟨Z3428,Z7267,Z3428,Z3428⟩⟩,⟨⟨Z587,(R (R Z4837 u63 63) u127 127),Z587,Z587⟩,⟨(R Z1604 u127 127),(R Z5527 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2491,Z6660,Z2491,Z2491⟩,⟨Z3754,Z7615,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z823 1),Z4989,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R Z5691 u100 100),Z1838,Z1838⟩,⟨Z2722,Z6813,Z2722,Z2722⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4488 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5311 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),(R (R Z5871 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u28 Z3091 28),Z7040,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z481,(R (R Z4718 u63 63) u127 127),Z481,Z481⟩,⟨(R u28 Z1406 28),(R (R Z5416 u63 63) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2272,Z6292,Z2272,Z2272⟩,⟨Z3522,Z7328,Z3522,Z3522⟩⟩,⟨⟨(R Z650 u109 109),Z4859,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1703 65),(R (R Z5580 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2590 114),Z6718,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3824,Z7631,Z3824,Z3824⟩⟩,⟨⟨Z907,Z5193,Z907,Z907⟩,⟨Z1924,(R Z5728 u109 109),Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z6854,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28975 ok28975)
