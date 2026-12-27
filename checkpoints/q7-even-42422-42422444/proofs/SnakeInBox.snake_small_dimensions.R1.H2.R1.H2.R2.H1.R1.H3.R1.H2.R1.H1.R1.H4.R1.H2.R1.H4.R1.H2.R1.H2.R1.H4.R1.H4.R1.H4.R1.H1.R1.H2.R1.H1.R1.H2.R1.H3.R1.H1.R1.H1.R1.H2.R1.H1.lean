import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 765702099425345572) (lf 57349)) (node (lf 6641602578041397330052) (lf 1080956277062434856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113813212455107) (lf 8855401031261475225664) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545428901930) (lf 1130534358286712852) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 80999653353768227677749252) (lf 123154362794056) (lf 8781560010671462629438) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 864785692495446060) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 123153758814280) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 1130500274902138922) (lf 2007269) (lf 2007269))) (node (node (lf 10182836931262867980292) (lf 7527082315773431414812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566636692) (lf 954862082686779444) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384981) (lf 1008922871877861460) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 6493992579054663139336) (lf 3162391) (lf 3162391))) (node (node (lf 86322065875085) (lf 1116978477548650524) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 864793390150582330) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778806339) (lf 8855464099248444571744) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 909808493555662868) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 1116978478555529244) (lf 936838889426518052) (lf 1335443)) (node (lf 3288670247) (lf 9150539916047970631720) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 8486529200181396406336) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 137999044313114) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 1008923973335646294) (lf 1071965570348154950) (lf 385041)) (node (lf 7449468967) (lf 8486421102795223040044) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 954875277229064268) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 1130525564072607792) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 7527136358968959959068) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 8855355988668131672116) (lf 1531963) (lf 1531963)) (node (lf 745549) (lf 9150666041026793046100) (lf 745549) (lf 745549)) (node (lf 3326241) (lf 7305793433487435923464) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 1116978477548781596) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 1116994970223067194) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603338648727093284) (lf 1080989262411546724) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490135) (lf 909809593067290646) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 1035922479140667403) (lf 1071967769371164710) (lf 11074084997)) (node (lf 97318121808009) (lf 8855446054063609479208) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731147) (lf 1080976068271767624) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792259289136) (lf 16844636192) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214731789) (lf 1035953265466703883) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833321) (lf 94566456442924) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 112158642487372) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 1130534361507938372) (lf 3195139) (lf 3195139))) (node (node (lf 14563860617) (lf 1035913683047874588) (lf 14563860617) (lf 14563860617)) (node (lf 96114251527134608856825886) (lf 8855401024664405458996) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451415) (lf 8855464093750886432854) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 1071931485487693832) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 810740296735686696) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 918839882200711232) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214755541699262988326) (lf 137997836402696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424615) (lf 7453223280784909303834) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 102261695397899) (lf 999892582744703018) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 7822230229749414133804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412365) (lf 117654858416200) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 1130525563267301412) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 8264898035527627112476) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 8264979113515059462196) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 963886874530332756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 134704670769240) (lf 3195149) (lf 3195149))) (node (node (lf 87421711769747) (lf 8265096193911231774748) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 8486529193584326639668) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 125351439925338) (lf 6510338081) (lf 6510338081)) (node (lf 3309881) (lf 882782499758440460) (lf 3309881) (lf 3309881))) (node (node (lf 88255274414891845003001860) (lf 7896071247040891846696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874309) (lf 9150503900445091135552) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 1130493675819008012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391859) (lf 891809487940616224) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 123154362793995) (lf 1071946878649942052) (lf 286731)) (node (lf 8412526040113556504708) (lf 918826689000734760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13826089154) (lf 1026926274868363328) (lf 13826089154) (lf 13826089154)) (node (lf 16175177901) (lf 137998775926806) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479126669) (lf 136348502523976) (lf 7674755369545411149892) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 9150449846254446313516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322190992) (lf 1117018059967332424) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 1103492970789290026) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312403) (lf 8412526031313100505116) (lf 10537312403) (lf 10537312403)) (node (lf 16510337202) (lf 1026919677798449204) (lf 16510337202) (lf 16510337202)) (node (lf 136904298930389) (lf 8486529211176512684116) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 792708304429432840) (lf 3293463) (lf 3293463))) (node (node (lf 10537304204) (lf 1008892085552283676) (lf 10537304204) (lf 10537304204)) (node (lf 55531042054213) (lf 7822338323837052616762) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 8855473106447699329120) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 936830093333495828) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 774711497837576203) (lf 909820588183601190) (lf 1089541)) (node (lf 7046766631) (lf 963862686348263464) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697860) (lf 1035933474525855808) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16108085454) (lf 1130500273828397082) (lf 16108085454) (lf 16108085454))) (node (node (lf 647199) (lf 123154362794074) (lf 972891875701358672) (lf 647199)) (node (lf 62125695688745) (lf 8265096202707324796972) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933397) (lf 954875278302806092) (lf 5704933397) (lf 5704933397)) (node (lf 136905708437720) (lf 1103492972131467326) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1252017190627065862) (lf 8265006121918684200988) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1414164371814629402) (lf 8265096207105371308084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794653) (lf 1026938369496268886) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 7453376393276635529224) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 1116978477951549468) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 1008908579568877626) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099008066820260036) (lf 1117018060370149476) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 7305703369191469744150) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 954862086109429812) (lf 7453340383171314171946) (lf 13221601413)) (node (lf 11812544648) (lf 8855464068462118993960) (lf 11812544648) (lf 11812544648)) (node (lf 14027448523) (lf 116554273030216) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 138001863180320) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473609) (lf 1117019160485757030) (lf 3288473609) (lf 3288473609)) (node (lf 106114751733905) (lf 8855446056262632734764) (lf 106114751733905) (lf 106114751733905)) (node (lf 103367511432038939215151174) (lf 8855446073854818779212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 1130534361642156102) (lf 3293443) (lf 3293443))) (node (node (lf 14496743572) (lf 7822338307344378200092) (lf 14496743572) (lf 14496743572)) (node (lf 105565935583390) (lf 1026919677798596660) (lf 105565935583390) (lf 105565935583390)) (node (lf 105785658228184424664121374) (lf 1035945570495938646) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 6051225687487578062860) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 810740297943646248) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 1008911876090298432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135255904018658) (lf 1103492968507588616) (lf 135255904018658) (lf 135255904018658)) (node (lf 3441003) (lf 7453340374375221149722) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 1008911876090232839) (lf 891809490222497840) (lf 9740205138888510980100)) (node (lf 102266125508770) (lf 8412526040109193527340) (lf 102266125508770) (lf 102266125508770)) (node (lf 62127843418185) (lf 123151745499208) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 138000118136870) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 8855193845887406506012) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 7527136372163099492404) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 8855401042256591503444) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 1130534363252768862) (lf 3162383) (lf 3162383))) (node (node (lf 86871888846994) (lf 8855392004271011168284) (lf 86871888846994) (lf 86871888846994)) (node (lf 5570650179) (lf 1026919679543509044) (lf 5570650179) (lf 5570650179)) (node (lf 6510288977) (lf 126450951569498) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 891789699013197836) (lf 3473723) (lf 3473723))) (node (node (lf 99517413499043) (lf 8486367057400671240232) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259970569) (lf 8265096213702441074752) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 1130511268005314572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375481) (lf 909835981346619424) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967253020) (lf 7453340379872779288612) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 9150503887250951602216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388921869) (lf 1116998268757950528) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994217999302828) (lf 1130511268676403222) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 1117004866834595916) (lf 972885278631592004) (lf 112711552966797)) (node (lf 3288719403) (lf 94564040376364) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 1117019159478976584) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800663) (lf 1130525563669954602) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 9150395794262824747036) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252682358934) (lf 1116991671688036404) (lf 135252682358934) (lf 135252682358934)) (node (lf 1117015867454570708) (lf 1026937271729553492) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 1071931485487153160) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 8486529180390187106332) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 918836587021303866) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1117015860944126048) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 8781343815899115896854) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 1008898684568207400) (lf 909834881834975270) (lf 4630585349)) (node (lf 57727649128485) (lf 1026913080728829992) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062963875027648652) (lf 105561572851776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856913489) (lf 1103492969715548186) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302673) (lf 136348502523994) (lf 1071978764487688286) (lf 1302673)) (node (lf 62125695672337) (lf 8265105209906579554348) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 963882476483821644) (lf 119311307530437) (lf 119311307530437)) (node (lf 16779215084) (lf 138001460822078) (lf 16779215084) (lf 16779215084))) (node (node (lf 10671546515) (lf 8855301932278463594524) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078634) (lf 8855392017465150701620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 117656200626262) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 891787499989942280) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732817) (lf 7527046293573482151976) (lf 35736342732817) (lf 35736342732817)) (node (lf 98530627489893313900199942) (lf 8855473085556978401338) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820014244) (lf 1117024657037197418) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375461) (lf 7674755344256643710998) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7231862348606289805445) (lf 1035926879402246196) (lf 8191246174918057443370) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 9150620980841263448104) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198023) (lf 116555346772040) (lf 13893198023) (lf 13893198023)) (node (lf 132507124760752) (lf 138002668584992) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 136348502573176) (lf 5436219409) (lf 5436219409)) (node (lf 864788446778294416) (lf 8855473077860397006892) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 122610110881991) (lf 9150611993433217990732) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 1130525565817438282) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 8412634117704157593628) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1116991671688183860) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340878) (lf 1117010363788755030) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375413) (lf 76972793528332) (lf 3375413) (lf 3375413))) (node (node (lf 15235113123) (lf 810740299017388072) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 1080969471201968192) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 1130525561388253192) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 8191264180520473935898) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11342520453) (lf 1035933474257109003) (lf 909823888732012592) (lf 11342520453)) (node (lf 26941055131661) (lf 810742499382820908) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 131948912263240) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 138001997414438) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 7527046286976412385308) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1026937269984641108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 7453151213295266594824) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1080962874132480052) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 131948912394330) (lf 123709958062288) (lf 123709958062288)) (node (lf 3277119) (lf 936825695286984716) (lf 3277119) (lf 3277119))) (node (node (lf 95119098552453) (lf 864783495888109608) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 8855392024062220468288) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 1130525561656688652) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473785) (lf 936859778536783904) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 1008892084880637963) (lf 8781541981979301953572) (lf 1597573)) (node (lf 26940786663461) (lf 8265096200508301541416) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1008911876761583680) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 1130517865746268182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828892453732493) (lf 1035944469373550603) (lf 7969930297422576746566) (lf 918828892453732493)) (node (lf 3154468903) (lf 1116987273641525292) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 8456585288) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 1130511270421233712) (lf 2040055) (lf 2040055))) (node (node (lf 14295474325) (lf 8264979100320919928860) (lf 14295474325) (lf 14295474325)) (node (lf 8120705065) (lf 8265060178308352278580) (lf 8120705065) (lf 8120705065)) (node (lf 52232909905995) (lf 1035944470984310868) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211553) (lf 7453277314084833198088) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 1035913683316555804) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 963872580879171642) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 1117015861346893920) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 1071939182068498454) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 1116985075625295912) (lf 936859778536783910) (lf 2483200005)) (node (lf 3288670217) (lf 92367433187368) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 954875276826345544) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662138960) (lf 1130525562596212762) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1695903) (lf 1035951066443415563) (lf 1695903) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 1008900880974168108) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070629994644) (lf 1026932871938129996) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1720444884563509310) (lf 1130517868833275972) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429642899) (lf 963856087936204828) (lf 14429642899) (lf 14429642899)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 8855446079352376918102) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 8781559980984648679432) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516225564) (lf 774711501998358568) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 118211393151171) (lf 102263037968442) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 1130485978969063432) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506533) (lf 1071939182069088278) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 98965107228724) (lf 8191264189316566958122) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1080956278002286632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 117653784674376) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 137999715450916) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 756690504137375772) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564830864) (lf 94566456573996) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 122609976631495) (lf 1117004865827848268) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 1130525566220091472) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 9150503880653881835548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567408) (lf 1008905279691817012) (lf 12953567408) (lf 12953567408)) (node (lf 1008928926440472734) (lf 1080987063388209242) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178809) (lf 7453250294686092181516) (lf 3178809) (lf 3178809))) (node (node (lf 55528357437477) (lf 837761896781660200) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 918839883140268096) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498665) (lf 1130484879725854732) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457393) (lf 909817289648668704) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 105562176995392) (lf 7453376422963449479230) (lf 221195)) (node (lf 1351106279510409228) (lf 837764097147093036) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573325) (lf 1035951066443415624) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 138003205521446) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 8264916049926136627228) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 8855301945472603127860) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 1117009263874228308) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 7453178234893030866952) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1026906483659063324) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1080962875072053300) (lf 14161633475) (lf 14161633475)) (node (lf 15101264080) (lf 131949851967578) (lf 15101264080) (lf 15101264080)) (node (lf 3547567) (lf 7453178241490100633620) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 92365017120808) (lf 125905424130181) (lf 125905424130181)) (node (lf 58829979639883) (lf 8265105220901695832128) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 137998641659924) (lf 66527500509225) (lf 66527500509225)) (node (lf 3416479) (lf 1071967769371164704) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 792723697592221732) (lf 155653)) (node (lf 8412526040113757855906) (lf 1116985074618269736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 113263389532354) (lf 9150548936441364922432) (lf 113263389532354) (lf 113263389532354)) (node (lf 1630361895557480490) (lf 1130488178931875862) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 126452897726536) (lf 7674737355146901635140) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 8265006130714777223212) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178579089) (lf 1035953265466703944) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 1130507971483648042) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 7822230220953321111580) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819259543) (lf 963869282075738164) (lf 12819259543) (lf 12819259543)) (node (lf 136904298930391) (lf 8855446078252865290324) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211543) (lf 7453223270889304653832) (lf 3211543) (lf 3211543))) (node (node (lf 86321998758028) (lf 85770363420700) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042021443) (lf 9150449853951027707962) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806307) (lf 9150612004428334268512) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 7453250299084138692628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 85770967695388) (lf 8781623046772594769956) (lf 1597587)) (node (lf 26940786663433) (lf 954855488435683368) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 8855464081656258527296) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058063) (lf 1130493676758532122) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 1035945568885194763) (lf 972888577166475338) (lf 647185)) (node (lf 7449600047) (lf 8855355984270085161004) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 8265096220299510841420) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 138000521297968) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136348821) (lf 7822284264148849655836) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115755) (lf 9150503893848021368884) (lf 34638576115755) (lf 34638576115755)) (node (lf 745501) (lf 1080980467258097748) (lf 745501) (lf 745501)) (node (lf 3195173) (lf 7674728314962298044424) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 85770363551772) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 102263037837370) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307497681061) (lf 1117018059967381604) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211615) (lf 82470351716374) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221568645) (lf 94566456066055) (lf 118754235842598) (lf 13221568645)) (node (lf 96768365985928) (lf 9150593959243499175976) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989319) (lf 1117004865827602504) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107217) (lf 138000118136864) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288473613) (lf 126450951569419) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 8412724198492798189612) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 3219847) (lf 1130514570432561222) (lf 3219847) (lf 3219847))) (node (node (lf 14563844233) (lf 85769021095964) (lf 14563844233) (lf 14563844233)) (node (lf 12953575611) (lf 9150548929844295155764) (lf 12953575611) (lf 12953575611)) (node (lf 69825364418639) (lf 9150611998930776129622) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440941) (lf 6051198665889813790732) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 7527082322370501181480) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 954868679756546112) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118569510) (lf 1130496974085505032) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3457383) (lf 909811792090546202) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 1116994971229945914) (lf 7453340386469849055280) (lf 1122313)) (node (lf 102815948431523) (lf 7896017206044386557996) (lf 102815948431523) (lf 102815948431523)) (node (lf 62127843434569) (lf 1080981565829988424) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056437) (lf 134701181108260) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 8412471988117571960860) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 837768493851426868) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 8265105231896812109908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 138003205652568) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 8412670146501176623132) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 1026919678201331764) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1080989262411497562) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 8781532961585907662860) (lf 3359035) (lf 3359035))) (node (node (lf 95119098552483) (lf 864783493472190504) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535120437257) (lf 918839885556187200) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 137998104838156) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424627) (lf 909823886718533664) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 126452897726475) (lf 7453250307880231714852) (lf 286739)) (node (lf 8412526040113757855876) (lf 8265060171711282511912) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 1035933474257322048) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1130496975025029142) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 9060728904) (lf 909834883848290372) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 864785694911365164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823360118928) (lf 125352782102600) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147495) (lf 1130514568553513002) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925139) (lf 8486313007608072929308) (lf 12147925139) (lf 12147925139)) (node (lf 135252682358934) (lf 1035926877187407924) (lf 135252682358934) (lf 135252682358934)) (node (lf 15101272277) (lf 1026937270387376212) (lf 15101272277) (lf 15101272277)) (node (lf 3326231) (lf 909801896485896200) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 8855446047466539712540) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 8486421110491804434490) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369789635) (lf 9150621011627589025888) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 999880488116797460) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 810740300963545128) (lf 909823886718533670) (lf 872488965)) (node (lf 57727112241161) (lf 8855401018067335692328) (lf 57727112241161) (lf 57727112241161)) (node (lf 936861435992506508) (lf 8855473088855513284672) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957436235982) (lf 1130507970409906202) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647215) (lf 126450683035655) (lf 999913473465630800) (lf 647215)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973385237) (lf 8855392030659290234956) (lf 5973385237) (lf 5973385237)) (node (lf 16712106200) (lf 1130514569895690302) (lf 16712106200) (lf 16712106200))) (node (node (lf 10256777031044682629126) (lf 8412580074508629049372) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414164371814563866) (lf 8412670159695316156468) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 696397) (lf 1035945568885227606) (lf 696397) (lf 696397)) (node (lf 3211559) (lf 7674737322161552801800) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 6641602578033813061672) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 8855464078357723643962) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260004) (lf 1117019159479009382) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342687) (lf 7453277321781414592534) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074183301) (lf 963869285364187188) (lf 7453367404769078444074) (lf 11074183301)) (node (lf 96768365985928) (lf 9150611973642008690728) (lf 96768365985928) (lf 96768365985928)) (node (lf 14027448519) (lf 1008922871206674504) (lf 14027448519) (lf 14027448519)) (node (lf 132507124990160) (lf 138001997414432) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5435957257) (lf 1117019159478976523) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607913) (lf 9150593961442522431532) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038939215151126) (lf 9150593979034708475980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 1130517869235929162) (lf 3318163) (lf 3318163))) (node (node (lf 118757323341960) (lf 7896125283639350624284) (lf 118757323341960) (lf 118757323341960)) (node (lf 1581121) (lf 1035926877187555380) (lf 1581121) (lf 1581121)) (node (lf 105785658223678075989245982) (lf 1117010363385987158) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 7453178237092054122508) (lf 3211569) (lf 3211569))) (node (node (lf 12013838499) (lf 8264952085320225423400) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1026926274868215872) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857387704518) (lf 1130514566271811592) (lf 130857387704518) (lf 130857387704518)) (node (lf 3457387) (lf 7453367395972985421850) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 1008911878707740736) (lf 7674755358550294872112) (lf 79791760605864921497911300)) (node (lf 12483649698) (lf 8486313016404165951532) (lf 12483649698) (lf 12483649698)) (node (lf 62128917192781) (lf 125351037190216) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 138000520839206) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 9150341751067296202780) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 7822284277342989189172) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 9150548947436481200212) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 134706147213416) (lf 3211535) (lf 3211535))) (node (node (lf 102265185861787) (lf 9150539909450900865052) (lf 102265185861787) (lf 102265185861787)) (node (lf 13356277955) (lf 1035926877456089140) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1080990361923141722) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 7674755338759085572108) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 864783494545932328) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 8412670166292385923136) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227497) (lf 1130512367516958732) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408249) (lf 972886377069330464) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 963856091224653852) (lf 7453367401470543560740) (lf 1106053)) (node (lf 10847144907794660253702) (lf 918826691416653864) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5167996997) (lf 105561572720704) (lf 5167996997) (lf 5167996997)) (node (lf 1957999) (lf 1130512368188047382) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 1008922873824018516) (lf 1071964470836527172) (lf 774704907479523460)) (node (lf 3288719399) (lf 1035922479140896812) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 126452293746760) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 138000118644778) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 837755297430192156) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362510377) (lf 98964502806580) (lf 4362510377) (lf 4362510377)) (node (lf 6376087627) (lf 1035944469642133588) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 6494019600652427411464) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 1026906484061798428) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 954865381624414266) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 123153758896224) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 891795194289324054) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 1035920282332479528) (lf 909835981346619430) (lf 1409392645)) (node (lf 2751766537) (lf 1035920280117788712) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 1130514567479771162) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695889) (lf 9060728922) (lf 1695889) (lf 1695889)) (node (lf 62126769446953) (lf 963864885371519020) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098997070630109380) (lf 8855401037858544992332) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826438225983) (lf 1130534361105285182) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237139) (lf 9150449837458353291292) (lf 1237139) (lf 1237139)) (node (lf 1126004372998078618) (lf 9150539922645040398388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 8412724221582542372950) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 7674755336560062316552) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 7895981175048344272936) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 1035930177333149754) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 136347898544234) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 8191264178321450680342) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 1035926877187244043) (lf 891806191687614506) (lf 1105927)) (node (lf 58827831877675) (lf 1116985074618548264) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1080980466318344264) (lf 14966972619) (lf 14966972619)) (node (lf 132506990543024) (lf 138003608223776) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 82209907429036952849055752) (lf 6346436651858344083484) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1080969475564863656) (lf 9150620983040286703660) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 135804653084887) (lf 8855473095452583051340) (lf 135804653084887) (lf 135804653084887)) (node (lf 3383707) (lf 134703731245130) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 8486421093999130017820) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362477601) (lf 98964502954036) (lf 4362477601) (lf 4362477601)) (node (lf 1008928926440472734) (lf 1026943867054456922) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391797) (lf 7453223273088327909388) (lf 3391797) (lf 3391797))) (node (node (lf 1017911383730454691) (lf 8855247895680004816936) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 48933703852103) (lf 1116998268757803072) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454243941) (lf 134699302060040) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375473) (lf 909811794104107034) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11342585993) (lf 105562176831552) (lf 8781560002974881234992) (lf 11342585993)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 136347495645256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 134703730999334) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 7822194192156302082076) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 8412580087702768582708) (lf 3557187621) (lf 3557187621)) (node (lf 66526426882121) (lf 1035944469373599828) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326223) (lf 675614713446580232) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 8855401011470265925660) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1116991671688314932) (lf 13624729795) (lf 13624729795)) (node (lf 15101313240) (lf 136347495776346) (lf 15101313240) (lf 15101313240)) (node (lf 3309887) (lf 972854492306014220) (lf 3309887) (lf 3309887))) (node (node (lf 125905692598437) (lf 918826688061177896) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1130534357749841932) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506553) (lf 972888576092618784) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 7969903257133114802212) (lf 1204359)) (node (lf 2751782949) (lf 8412670153098246389800) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 8855446067257749012544) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 1130525562327777302) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828892453707908) (lf 1117009264881107028) (lf 936857581124190278) (lf 918828892453707908)) (node (lf 4228243499) (lf 7822338316140471222316) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1117024657037197384) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 1130512369932877872) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925125) (lf 8855274910680699322396) (lf 12147925125) (lf 12147925125)) (node (lf 171528109326376) (lf 8412634130898297126964) (lf 171528109326376) (lf 171528109326376)) (node (lf 52232909840411) (lf 1080980466318524500) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 792708308187611144) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 8855473069064303984668) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 9150548933142830039098) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339076) (lf 8855473108646722584676) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3359063) (lf 7305649325995941199894) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 918828891043889196) (lf 972888576092618790) (lf 4630814725)) (node (lf 7046832169) (lf 8412724196293774934056) (lf 7046832169) (lf 7046832169)) (node (lf 7449747535) (lf 112156226453576) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792662138928) (lf 137999044902938) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 113260302041222) (lf 1080987064931844192) (lf 113260302041222) (lf 113260302041222)) (node (lf 91882494649641645491159056) (lf 1035922479141044268) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1761367) (lf 1035940071327088716) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 1130522266879852612) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14429708439) (lf 85767947354140) (lf 14429708439) (lf 14429708439)) (node (lf 69823350956091) (lf 8412679166894570913844) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 9150593984532266614870) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 7969930263337716285448) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516225552) (lf 9150359772062875484200) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486173379) (lf 9150666026733141884986) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808136231) (lf 1130488177992351752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 738675003700281370) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 1008908580172857402) (lf 909820590197129258) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1116985075021316136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 1008923970718318664) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 1130500274499485732) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 7527028272577902870556) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 9150666019036560490540) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 9150666036628746534988) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260681) (lf 138002668781648) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 918820094346887196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581246) (lf 8855446060660679245876) (lf 1581246) (lf 1581246)) (node (lf 122609909481630) (lf 1117015860944044122) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211577) (lf 7453277316283856453644) (lf 3211577) (lf 3211577))) (node (node (lf 55528894308389) (lf 864783492264230952) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 8265060184905422045248) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 1130485979237498892) (lf 66528037642343) (lf 66528037642343)) (node (lf 3482023) (lf 90166933094432) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 105561572507659) (lf 7674755366246876266558) (lf 352267)) (node (lf 97318390292645) (lf 864785691287486508) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 123152416637000) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 138003608223782) (lf 1728691) (lf 1728691))) (node (node (lf 46732801122323) (lf 774704906270769180) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152566751396) (lf 9150449850652492824628) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769417) (lf 116556688998484) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227925) (lf 909801896485847048) (lf 3227925) (lf 3227925))) (node (node (lf 1946378261) (lf 1035913683048022044) (lf 1946378261) (lf 1946378261)) (node (lf 15235375299) (lf 1116991672091082804) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 136347898544218) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 738671705165398036) (lf 3195205) (lf 3195205))) (node (node (lf 125906229502117) (lf 1008898681950765096) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979607107) (lf 8412679173491640680512) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 137998641709076) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359103) (lf 118754235842592) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 909817289648685092) (lf 286725)) (node (lf 8412490009117514285188) (lf 92367433039912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13826097355) (lf 963875881829974080) (lf 13826097355) (lf 13826097355)) (node (lf 16175177957) (lf 137998775877654) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 126450682888203) (lf 7969885260326791331908) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8412580083304722071596) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 125351439925320) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007221) (lf 1130511270018580522) (lf 2007221) (lf 2007221))) (node (node (lf 10182981059645083369476) (lf 810733700873879580) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16577454231) (lf 98962086887476) (lf 16577454231) (lf 16577454231)) (node (lf 15101272279) (lf 9150593983432754987092) (lf 15101272279) (lf 15101272279)) (node (lf 3227927) (lf 738665112659066888) (lf 3227927) (lf 3227927))) (node (node (lf 10537353364) (lf 8412724189696705167388) (lf 10537353364) (lf 10537353364)) (node (lf 46734412161093) (lf 102261695512634) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 1026943868799320160) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 7453277320681902964756) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 774711497837576199) (lf 999889284209819684) (lf 1597603)) (node (lf 57727649128487) (lf 8265105207707556298792) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323533) (lf 9150611986836148224064) (lf 130306155323533) (lf 130306155323533)) (node (lf 16108085478) (lf 137999044362266) (lf 16108085478) (lf 16108085478))) (node (node (lf 385035) (lf 1117010364392734806) (lf 999910174930747466) (lf 385035)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 8412670172889455689804) (lf 1744981) (lf 1744981)) (node (lf 1693419988264484952) (lf 1130534360165761072) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7822230220957683957892) (lf 7896071240443822080028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 7896161325630509187124) (lf 34638576050203) (lf 34638576050203)) (node (lf 794709) (lf 1117009264277127252) (lf 794709) (lf 794709)) (node (lf 3227941) (lf 7969876220142187741192) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 9150666010240467468316) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 8855446063959214129210) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909316706469) (lf 9150666049822886068324) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244383) (lf 7305676347593705472022) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000375941) (lf 94567060717612) (lf 130849266532390) (lf 10000375941)) (node (lf 11812544676) (lf 1008898683964227624) (lf 11812544676) (lf 11812544676)) (node (lf 7449731143) (lf 112158642372680) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 138000520839200) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957261) (lf 1080990363466727526) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 8486511174787770613804) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641470535) (lf 8486511192379956658252) (lf 52232641470535) (lf 52232641470535)) (node (lf 3252619) (lf 1130517868967493702) (lf 3252619) (lf 3252619))) (node (node (lf 10067542152) (lf 1080949679992668188) (lf 10067542152) (lf 10067542152)) (node (lf 12953575583) (lf 963869284760207412) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418591) (lf 1026938371241181270) (lf 69825364418591) (lf 69825364418591)) (node (lf 3457325) (lf 7453151215494289850380) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 7822230227550390878248) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 963875879145504832) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 1130500272620437512) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359083) (lf 7453250302382673575962) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134925950981) (lf 105562176553024) (lf 7453367408067613327408) (lf 40134925950981)) (node (lf 11544125602) (lf 810742496966901804) (lf 11544125602) (lf 11544125602)) (node (lf 62128917192783) (lf 1117010363385823304) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 137999715991588) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 8486258964412544385052) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 9150422829054728552500) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 8412679184486756958292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 1130534362850115672) (lf 3260685) (lf 3260685))) (node (node (lf 102814874558611) (lf 8486457122796149047324) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 8855464075059188760628) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1117018059967332442) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 7453376395475658784780) (lf 3391803) (lf 3391803))) (node (node (lf 99517145063587) (lf 8265006128515753967656) (lf 99517145063587) (lf 99517145063587)) (node (lf 57730333745221) (lf 7896161332227578953792) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273269289) (lf 1130496974353940492) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506547) (lf 909831583300042784) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 756690508365234204) (lf 7969759141945038684196) (lf 548883)) (node (lf 10846892702916925472774) (lf 8412634124301227360296) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388921925) (lf 105560230543424) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 1130500273559961622) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 954875280248963148) (lf 7969930296323065118788) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 918828887084433452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966672) (lf 126450951569480) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147479) (lf 1130517867088445482) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 810733701947621404) (lf 14295408787) (lf 14295408787)) (node (lf 16510238870) (lf 98963160629300) (lf 16510238870) (lf 16510238870)) (node (lf 16711885013) (lf 8855464092651374805076) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 999873890375483400) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 9150593952646429409308) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 918836585679126586) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1035951068054077536) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 1071938082557460500) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 92368037019688) (lf 96764002959398) (lf 1409359877)) (node (lf 3288670245) (lf 963862687690440744) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697804) (lf 1080969471202246720) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040902862) (lf 1130511268944838682) (lf 16040902862) (lf 16040902862))) (node (node (lf 81605370723245044590002182) (lf 126452897726554) (lf 1071971067906293840) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 954857687458938924) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704818709) (lf 9150539935839179931724) (lf 5704818709) (lf 5704818709)) (node (lf 2056379) (lf 1130517868430622782) (lf 2056379) (lf 2056379))) (node (node (lf 1252047977422446598) (lf 8486367050803601473564) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1414162721943142426) (lf 8486457135990288580660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696349) (lf 117654858448982) (lf 696349) (lf 696349)) (node (lf 3227943) (lf 7969885227341442498568) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 6862963506918730334248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630151028807) (lf 9150611983537613340730) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099004218327990436) (lf 9150666050922397696102) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 7453340372176197894166) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 98965106933812) (lf 882798992432857130) (lf 13221666949)) (node (lf 1400875) (lf 1026913082473742376) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1026937269984591944) (lf 14966989007) (lf 14966989007)) (node (lf 132507124990128) (lf 134703730999328) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288604689) (lf 126452897923174) (lf 3288604689) (lf 3288604689)) (node (lf 132503030800529) (lf 1008900882987483180) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511405016791359471638) (lf 1008918475173527628) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 1130522267282505802) (lf 3350935) (lf 3350935))) (node (node (lf 14496743560) (lf 918820091930968092) (lf 14496743560) (lf 14496743560)) (node (lf 4362592305) (lf 98963160776756) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162959) (lf 9150666042126304673878) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244337) (lf 738667307118886924) (lf 3244337) (lf 3244337))) (node (node (lf 15235063971) (lf 8412526037910170271784) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1035933474257174592) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255434215622) (lf 1130517864806744072) (lf 135255434215622) (lf 135255434215622)) (node (lf 3539307) (lf 7674755346455666966554) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740205152082650513412) (lf 1008911876090232843) (lf 7969903263730184568880) (lf 9740205152082650513412)) (node (lf 1417261) (lf 810742498040643628) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 126450683035720) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 138001460477990) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 756690507761254428) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 7896071253637961613364) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 963886876946251860) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 138004682096744) (lf 3244303) (lf 3244303))) (node (node (lf 102265051635858) (lf 954848891365916700) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624713411) (lf 8855473082258443518004) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 1117019159478976602) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211583) (lf 7969903243938975268876) (lf 3211583) (lf 3211583))) (node (node (lf 125906229436579) (lf 8855301938875533361192) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 8486457142587358347328) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738633) (lf 1130514566540247052) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424633) (lf 108858631045152) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 1008892084880637959) (lf 882795693897973796) (lf 1204357)) (node (lf 10847144907794593103878) (lf 7896161319033439420456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 8412724209487914467392) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 1103492969447112726) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 918820095555379332) (lf 1026937272333533268) (lf 7674755370644922777670) (lf 918820095555379332)) (node (lf 4228259887) (lf 94565114118188) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 131948912394312) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 1130534359763107882) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 7822257242551085383708) (lf 10537312389) (lf 10537312389)) (node (lf 8120705077) (lf 7822338320538517733428) (lf 8120705077) (lf 8120705077)) (node (lf 6376087579) (lf 8855473099850629562452) (lf 6376087579) (lf 6376087579)) (node (lf 3293467) (lf 7453250292487068925960) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 8855464061865049227292) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 9150539925943575281722) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 909809593067241494) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 1035920280117379083) (lf 999907975236206630) (lf 2483134469)) (node (lf 7046766629) (lf 92366091010088) (lf 7046766629) (lf 7046766629)) (node (lf 5436465227) (lf 1080969472141819968) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 1130517866014703642) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302663) (lf 1026943869403299936) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 9150548925446248644652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109332) (lf 9150548943038434689100) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1720444884563640414) (lf 1130512371275055172) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302679) (lf 918820090991411228) (lf 1302679) (lf 1302679)) (node (lf 1126004372998013082) (lf 954862085505450036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034767) (lf 8486511197877514797142) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 8191264170624869285896) (lf 3162411) (lf 3162411))) (node (node (lf 10625612834976808796176) (lf 774711500924616744) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 1080966172667363386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616135) (lf 1117024657439916144) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424613) (lf 909809595080851478) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 98965107064884) (lf 7674755355251759988778) (lf 73735)) (node (lf 58827831894059) (lf 92367433318440) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1117009263874179144) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 16845176864) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 6641584557038233780252) (lf 9731940489) (lf 9731940489)) (node (lf 1080961228892078224) (lf 1080958476085968940) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122610110881943) (lf 9150621000632472748108) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 138002266128458) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 918820093004709916) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047604256) (lf 8412724202890844700724) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123160269340830) (lf 1035951066443415642) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424565) (lf 738667311682322444) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 9150395800859894513704) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 105561572573248) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 137997836943368) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408241) (lf 8781559990880253329434) (lf 3408241) (lf 3408241)))) (node (node (node (lf 756683911430455428) (lf 1116998268757737479) (lf 972874283515314224) (lf 756683911430455428)) (node (lf 1351106279510458404) (lf 837764094731173932) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298487312) (lf 8456454216) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056371) (lf 138002265882662) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 7895981168451274506268) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 8486367063997741006900) (lf 3557072917) (lf 3557072917)) (node (lf 53332287332425) (lf 116555346821204) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522833) (lf 7305586267904576503816) (lf 3522833) (lf 3522833))) (node (node (lf 18143888236557) (lf 9150548916650155622428) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 98964503085108) (lf 14161600707) (lf 14161600707)) (node (lf 15101313232) (lf 8456585306) (lf 15101313232) (lf 15101313232)) (node (lf 3350935) (lf 1071933684510949388) (lf 3350935) (lf 3350935))) (node (node (lf 99517145063557) (lf 954855485617012776) (lf 99517145063557) (lf 99517145063557)) (node (lf 50032947060803) (lf 954868682575216704) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642281) (lf 1130485979774369812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3187075) (lf 999910174259494944) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 1035913685262712860) (lf 8191264186018032074788) (lf 1335431)) (node (lf 22542605918217) (lf 954855487093506088) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 9150593972437638709312) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 137998776467478) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139275) (lf 116557293273172) (lf 972886378143219782) (lf 139275)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 131949851967560) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 1130514568956166192) (lf 2023655) (lf 2023655))) (node (node (lf 14295408773) (lf 837755301054070812) (lf 14295408773) (lf 14295408773)) (node (lf 171531867521064) (lf 8486421107193269551156) (lf 171531867521064) (lf 171531867521064)) (node (lf 794715) (lf 1117009263874359380) (lf 794715) (lf 794715)) (node (lf 3277089) (lf 8781442887394336833544) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 1035913684658733084) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 1008908577555562554) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339044) (lf 9150621013826612281444) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424599) (lf 7453223278585886048278) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 94564040146951) (lf 999910174259494950) (lf 9463472261)) (node (lf 57727649128457) (lf 8486511172588747358248) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 1008918473160097864) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792661942320) (lf 1130534358689366042) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 106114751766697) (lf 94565114265644) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232775721043) (lf 1080976068271882316) (lf 52232775721043) (lf 52232775721043)) (node (lf 3162371) (lf 1130525565414785092) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 1008892084880998428) (lf 10134659209) (lf 10134659209)) (node (lf 69823216705583) (lf 8486466143189543338036) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 1008923972731666518) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 936823496263729160) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516209168) (lf 774711503340535848) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 127008023044291) (lf 1080966173606936634) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 137997836353544) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359079) (lf 909811792090497050) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 102261695397895) (lf 8781559999676346351658) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 7084360466799689891884) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8781650092566125297862) (lf 1026938369496236104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 1130512369127571492) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 7822176177757792567324) (lf 14026940553) (lf 14026940553)) (node (lf 3959840787) (lf 1116987274044571692) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 1080976069211586636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 1130534362313244752) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897477251082) (lf 7896161312436369653788) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 9150593965840568942644) (lf 12953567408) (lf 12953567408)) (node (lf 1843297) (lf 123153758814298) (lf 1843297) (lf 1843297)) (node (lf 3227961) (lf 7453340366678639755276) (lf 3227961) (lf 3227961))) (node (node (lf 55528894341157) (lf 7527136365566029725736) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 8412634137495366893632) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 1130488178260787212) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539313) (lf 111055640772640) (lf 3539313) (lf 3539313)))) (node (node (node (lf 614411) (lf 116557292929096) (lf 7969903271426765963326) (lf 614411)) (node (lf 97318390292621) (lf 7822284272944942678060) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 1080987063388209224) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224480056518695862450) (lf 16845176870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 7084360458003596869660) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751380) (lf 864790092957876276) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509781) (lf 8412724220483030745172) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277077) (lf 738665108229881864) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 85769021243420) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 7822284280641524072506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 8486529217773582450784) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 909808493555613716) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565637) (lf 1026913080728682536) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8486466149786613104704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 1130507970007253012) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3383707) (lf 1071975465952673824) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 90166933110820) (lf 548869)) (node (lf 8412526037914533249156) (lf 7822338313941447966760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13691871426) (lf 1008911876090445888) (lf 13691871426) (lf 13691871426)) (node (lf 16175177933) (lf 1130493676490096662) (lf 16175177933) (lf 16175177933))) (node (node (lf 95118293082253) (lf 131950455947336) (lf 891820485338775620) (lf 95118293082253)) (node (lf 130303739076749) (lf 8486367059599694495788) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670284) (lf 1080989262411497544) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023543) (lf 1130512369530224682) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645553156100) (lf 8264952078723155656732) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12752142486) (lf 1008905279020531764) (lf 12752142486) (lf 12752142486)) (node (lf 16711885015) (lf 1008922873220038740) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 8781388844198808289288) (lf 3277079) (lf 3277079))) (node (node (lf 10537353356) (lf 8486511165991677591580) (lf 10537353356) (lf 10537353356)) (node (lf 55530505183301) (lf 1116994970222919738) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 1035951066711900256) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 7453340371076686266388) (lf 3195211) (lf 3195211)))) (node (node (node (lf 873787397950718084) (lf 774711503944515624) (lf 1071946878650482724) (lf 873787397950718084)) (node (lf 2751782921) (lf 8412679160297501147176) (lf 2751782921) (lf 2751782921)) (node (lf 130305886822541) (lf 1026926276613275712) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235982) (lf 1130496975293464602) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 385055) (lf 117656804900950) (lf 1071967769371410506) (lf 385055)) (node (lf 62125695688749) (lf 954857685043019820) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704933445) (lf 8486457149184428113996) (lf 5704933445) (lf 5704933445)) (node (lf 16712122612) (lf 1130512370872401982) (lf 16712122612) (lf 16712122612))) (node (node (lf 1237015) (lf 864776896402423836) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 954862083089530932) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794701) (lf 1008923970718351446) (lf 794701) (lf 794701)) (node (lf 3309861) (lf 882780300735184904) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 1080949680932519964) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 9150593969139103825978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 1080989263351119972) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277151) (lf 7453250300183650320406) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 98965106786356) (lf 7453277332776530870314) (lf 11074117765)) (node (lf 11342741640) (lf 8486529186987256873000) (lf 11342741640) (lf 11342741640)) (node (lf 7449862223) (lf 963886874261880904) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 138001460477984) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731785) (lf 1080990361923141643) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 1008900881645305900) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 1008918473831350348) (lf 52232641372183) (lf 52232641372183)) (node (lf 3285391) (lf 1130525565549002822) (lf 3285391) (lf 3285391))) (node (node (lf 118757323341960) (lf 1116978477548503068) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819325087) (lf 1008905279020679220) (lf 12819325087) (lf 12819325087)) (node (lf 105784551419033653416149022) (lf 9150621006130030886998) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522861) (lf 7453160222693544607756) (lf 3522861) (lf 3522861))) (node (node (lf 3422904355) (lf 7896017203845363302440) (lf 3422904355) (lf 3422904355)) (node (lf 1035945575865442438) (lf 105559156654144) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1108016365720846534) (lf 1130512367248523272) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 7453277323980437848090) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740061023700435124228) (lf 963875882433953856) (lf 7453376415266868084784) (lf 9740061023700435124228)) (node (lf 12483657899) (lf 8264952087519248678956) (lf 12483657899) (lf 12483657899)) (node (lf 53331750395977) (lf 117656200593480) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 1130534359360454692) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 756690506419077148) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 864790089333997620) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 963886875604074580) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 138003608305758) (lf 3293453) (lf 3293453))) (node (node (lf 837756402579759250) (lf 954848890023739420) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5033746499) (lf 9150611980239078457396) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 125352782102618) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 7674737324360576057356) (lf 3440955) (lf 3440955))) (node (node (lf 125905424130211) (lf 8412580081105698816040) (lf 125905424130211) (lf 125905424130211)) (node (lf 48933166948361) (lf 954868680159297600) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 1130507969470382092) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 909834881834975264) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 864776899422322716) (lf 792723701350400036) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8486421100596199784488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448843) (lf 1080969471202115648) (lf 5436448843) (lf 5436448843)) (node (lf 15906480301) (lf 1130507970141470742) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1035940071326973963) (lf 936856481612562500) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 954857684640268332) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670224) (lf 1080990361923141704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800679) (lf 1130522265135022122) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626131) (lf 8855247889082935050268) (lf 99516339626131) (lf 99516339626131)) (node (lf 16510337174) (lf 1080962874132201524) (lf 16510337174) (lf 16510337174)) (node (lf 16711950553) (lf 9150611997831264501844) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 74773770321928) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 1008892086894460956) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 9150503897146556252218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007363) (lf 1080987063388291168) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 7453178242589612261398) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 954855489039663144) (lf 909831583300042790) (lf 2483101701)) (node (lf 26940786647049) (lf 1008898681950912552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062962225558880396) (lf 1116998268758081600) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 1130512368456482842) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 126450683035659) (lf 1071975465952804952) (lf 1187975)) (node (lf 62126769446957) (lf 963864884297777196) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 954875279644983372) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056429) (lf 1130525565012131902) (lf 2056429) (lf 2056429))) (node (node (lf 10256777031044682629126) (lf 864776897476165660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276699) (lf 954862084163272756) (lf 105015911276699) (lf 105015911276699)) (node (lf 630813) (lf 1117010363385856086) (lf 630813) (lf 630813)) (node (lf 3260711) (lf 8191246156226359771144) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793629) (lf 7084324435803647606824) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687899719) (lf 1035930175990972474) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 1117019159881777254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 1008905281637974068) (lf 7453376411968333201450) (lf 13221798021)) (node (lf 32438747504683) (lf 8855473075661373751336) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040730831) (lf 1035944469373550664) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919390896) (lf 138002265882656) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436088337) (lf 126452293746699) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 9150611975841031946284) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038939215052822) (lf 8855464088253328293964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 1103503968053215306) (lf 3449251) (lf 3449251))) (node (node (lf 14496727176) (lf 8265060165114212745244) (lf 14496727176) (lf 14496727176)) (node (lf 4362592289) (lf 1080962874132348980) (lf 4362592289) (lf 4362592289)) (node (lf 123710025162911) (lf 1080981566769725526) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309873) (lf 909804095509102604) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 8486313014205142695976) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 105560230395968) (lf 57729259987013) (lf 57729259987013)) (node (lf 135255904018630) (lf 1130522262853320712) (lf 135255904018630) (lf 135255904018630)) (node (lf 3285391) (lf 7969903251635556663322) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152083120300038) (lf 1035933476472012864) (lf 8191264192615101841456) (lf 9740205152083120300038)) (node (lf 26941055131685) (lf 9150395803058917769260) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843385361) (lf 7114276936) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023603) (lf 138001863180326) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 6862963500321660567580) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 864790090541957172) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1008922871206723668) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 7453115184498247565320) (lf 3260687) (lf 3260687))) (node (node (lf 102265185853586) (lf 963856088204754972) (lf 102265185853586) (lf 102265185853586)) (node (lf 14161584323) (lf 9150620987438333214772) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 126452293746778) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244351) (lf 909804097522712588) (lf 3244351) (lf 3244351))) (node (node (lf 99517413531813) (lf 9150449844055423057960) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 954868681233039424) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738601) (lf 1130517865075179532) (lf 66527500738601) (lf 66527500738601)) (node (lf 3449251) (lf 1071965570347876384) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 1008892087498440732) (lf 7453376408669798318116) (lf 1335429)) (node (lf 1384489) (lf 954855486019764264) (lf 1384489) (lf 1384489)) (node (lf 5167996941) (lf 8486511185782886891584) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574827) (lf 1130514567211335702) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828891648401540) (lf 1035944471588290644) (lf 909835983359918150) (lf 918828891648401540)) (node (lf 7449485359) (lf 1080958476085690412) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 136347495776328) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 1130507971886301232) (lf 16712130775) (lf 16712130775))) (node (node (lf 12147990677) (lf 837755298638151708) (lf 12147990677) (lf 12147990677)) (node (lf 8120606761) (lf 918833286070501428) (lf 8120606761) (lf 8120606761)) (node (lf 6107521051) (lf 9150621005030519259220) (lf 6107521051) (lf 6107521051)) (node (lf 3178785) (lf 765686710423339016) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 9150611967044938924060) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 954865384040333370) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531981545509) (lf 1080987064327864416) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391829) (lf 82470351667222) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 92366090600455) (lf 108858631045158) (lf 4630618117)) (node (lf 57727112224777) (lf 1116985074618417192) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 1116998269160849472) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 1130522264061280282) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695879) (lf 1035951068658057312) (lf 1695879) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 963864886713696300) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098995421161226388) (lf 1008918473160212556) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563640382) (lf 1103492972534120516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1761431) (lf 954848888547246108) (lf 1761431) (lf 1761431)) (node (lf 1126002723126591642) (lf 963869282344288308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 1008923971389489238) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 909801898499457032) (lf 3195179) (lf 3195179))) (node (node (lf 10625756950164884652048) (lf 8264916056523206393896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 1116994970223198266) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616103) (lf 1130480481410842632) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457381) (lf 8781559988681230073878) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 1116991672695062580) (lf 7969903260431649685546) (lf 188423)) (node (lf 58827831861283) (lf 9150666016837537234984) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 116556688949320) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 138004682096672) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 7084306414808068325404) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564863632) (lf 1116987273641803820) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441649815) (lf 1035940072937799756) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 1130534361910591562) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 8855355975473992138780) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953567408) (lf 8486511179185817124916) (lf 12953567408) (lf 12953567408)) (node (lf 123160269275294) (lf 123152416637018) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473717) (lf 909804095509151756) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 810740300359565352) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 7822338327135587500096) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 1130534357481406472) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441009) (lf 1071941381092343834) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 1116998269764829248) (lf 7453367415764194721854) (lf 106507)) (node (lf 1351104630041640972) (lf 9150422824656682041388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298454544) (lf 1026943867054456904) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 138002668584998) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 774704903854850076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 864790091615698996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1080980466318393428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 7453160220494521352200) (lf 3178773) (lf 3178773))) (node (node (lf 2214830107) (lf 1008892084881145884) (lf 2214830107) (lf 2214830107)) (node (lf 15235342531) (lf 9150666023434607001652) (lf 15235342531) (lf 15235342531)) (node (lf 123709958062288) (lf 1117024657037197402) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522881) (lf 6051225691885624573972) (lf 3522881) (lf 3522881))) (node (node (lf 125906229469349) (lf 963862685005971496) (lf 125906229469349) (lf 125906229469349)) (node (lf 58829979623499) (lf 963875879414054976) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129453998121) (lf 1130488178797658132) (lf 62129453998121) (lf 62129453998121)) (node (lf 3219847) (lf 111057654333472) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 1035913683047514123) (lf 909817291662245924) (lf 1597575)) (node (lf 57727112241189) (lf 8855392010868080934952) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 1008911878103760960) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324271) (lf 1130534358420930582) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253969) (lf 117656804606038) (lf 8781650087062056714310) (lf 253969)) (node (lf 4228243495) (lf 8412634126500250615852) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 136347898544200) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 1130517867491098672) (lf 2023639) (lf 2023639))) (node (node (lf 14295670933) (lf 864776895194464284) (lf 14295670933) (lf 14295670933)) (node (lf 1405189058732654632) (lf 918833287144243252) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 745557) (lf 116556689129556) (lf 745557) (lf 745557)) (node (lf 3293473) (lf 7453340364479616499720) (lf 3293473) (lf 3293473))) (node (node (lf 6375858207) (lf 1080949679992946716) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839618) (lf 102261695660090) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603336999258325028) (lf 1035953267077333092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473751) (lf 891795194289373206) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10000343173) (lf 94567060422700) (lf 111057654333478) (lf 10000343173)) (node (lf 7046766601) (lf 1008898682622050344) (lf 7046766601) (lf 7046766601)) (node (lf 6375989323) (lf 1035940071326974024) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488242360368) (lf 137999715434528) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1140957193) (lf 123154363039840) (lf 1140957193) (lf 1140957193)) (node (lf 97318390276241) (lf 1116987273641672748) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775721031) (lf 1117004865827717196) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 134703328591940) (lf 3187075) (lf 3187075))) (node (node (lf 14563860629) (lf 1026906483658915868) (lf 14563860629) (lf 14563860629)) (node (lf 11732417495893935505438) (lf 963869283418030132) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 8486529212276024311894) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375405) (lf 972852293282758664) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 7084360464600666636328) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1116994970625966138) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 1130493675550572552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 1071941381091754010) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 102263641948218) (lf 972870984980430890) (lf 1237127)) (node (lf 90068884532266470469812234) (lf 810742495758942252) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 1035945568885194824) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 1130514568150859812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027202705) (lf 756690505345335324) (lf 14027202705) (lf 14027202705)) (node (lf 1482931) (lf 7822257255745224917044) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061571222) (lf 1117004866230616140) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 1130525566756962392) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 954848888949997596) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581232) (lf 1008905281033994292) (lf 1581232) (lf 1581232)) (node (lf 6510338137) (lf 1035953265466703962) (lf 6510338137) (lf 6510338137)) (node (lf 3277113) (lf 7453367388276404027404) (lf 3277113) (lf 3277113))) (node (node (lf 88253503491431971867082756) (lf 7822284270745919422504) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852101) (lf 8486421113790339317824) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243881) (lf 137998104789004) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359091) (lf 909820588183601184) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155085) (lf 117656804573256) (lf 909831585313407038) (lf 1155085)) (node (lf 95119232770189) (lf 7896071249239915102252) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 1117015860944044104) (lf 132506252353741) (lf 132506252353741)) (node (lf 2040053) (lf 138004682096678) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122309) (lf 810733699665920028) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098977826827436180) (lf 918833285130944564) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 8486511196778003169364) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293461) (lf 6272631650169745866760) (lf 3293461) (lf 3293461))) (node (node (lf 1946329101) (lf 1080949679992815644) (lf 1946329101) (lf 1946329101)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 1026943867457142880) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7453223277486374420500) (lf 3211591) (lf 3211591))) (node (node (lf 125906229436549) (lf 1035920280117641256) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 963875880487796800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098538) (lf 1130514567077117972) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408255) (lf 130849266532384) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p33089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d403d915b22c9459e02c822106a608340da87290fea1c5a8b2c6ad069202ec1a5843322c706d48b0c0ad22bf452438b515ba266395c06080c71be6375c01e915701263bb609e8184956f05c453c8e3d228e05d406b8df294f31ab40b54a758cea19a44dcc05f0619210e07380ad107f1ba437586ed0d7e1b0c36287170e1e1c140db815b0a6604aa41ec1a3227120a638387cf0e5d209609480670e021b1e3fa86d488371fdc37c425784ae085c20d86c70406399c11a8eec8d8f095c33a86690cc60bf473f830d044e04f46eb42578d5a2094363825706911b1e41e820b22aa3a543398669016206ac0d381a31dd2387c71e80e70d8e3b5c87f882884af209489991571c7a455474a86ad14ea2af412a8257107e20f4105807b22c23ba473f9143041a1cac39686c30d8a1c3c3c386ed015a02f405d8e570182031c06791471be6375c76e815b007a112400680971dae102c1fe48299d9213942638aae904b20948aa8e951052210c8ac48458ffa1f7a421c6730cd206ac0d381a31dd2387c71e851b1dae43fc4dc8ec8904b455474a86ad105229e456c825504ae210c4228825041601ec33a866906be0b2472b8345017610cc73f830d041a455c3968e3d0d8a1bb405680cf1dba4584224915b1dd126e627284c7156d20a64dc91331052457c774916180f6017c4128e7f00b2071414c820d0e5a1b14376835f04160b2472b80bb0866113405680cf1db9457e03d913300be20a410591431cfe01640e28299041a1cb436286ed015a02f472b80cf1dba455c05d8e3d0892456e28d8ed6a26b107420249b9905245624d9c057025126b610688f58d961cc2469c4490ae920a63398669016202e40d581a703463ba471e8e570a8214dc28d91471dae43fc20284e511ea2ac40c3841d0ae920963398669137a26d441488250356068c7748e3d0a82146c4d98ed721fe1392412c6ad104a0d22413c7ff0f8f1fe43e3482591a620a470f86ad104a209c105841b0cea198c1a5835f135a05bc00a802101d6081470082fd1cce0bd44d549ad9cae05c471e8187030a039c02280d7025202ec04b82d50e0211ec35f8edd0e2e033c0da48d38d5a26b44da88d302d644d2414c9b90d5a26b48aa8e9504aa095c4128827105226d410581a722ae38f40aa88d31cae061c0c2804522b60d7c0d380d70176025c16a843308f639fc76e820d019e457639880ad0d961bc28adc1a722b31ab41a451578d5a453a8aac6ad04cd082e8a98e568407080c00b820aa2a7062c356818d031e38f48a78e1ea2a30714106514f81de05ba8a6c2b5229702b43a491498fea1ba2363ce3d1cae451c8a180790d5a146c55e8a7504aa23dc0ad8187030a1c3c3898045012e1b0c363840b0dd61e2c1fe80ad06ca033c76084231db9451e0b8817302ea38046f99145808a024a8a1c443087e2b4676490ff1dad124624886b68fb30174568441b883619a433186a68da31b443ec50c18a6215d2568c6ad00ea02c454bc0db152b0d7c1a44a938d121adc547d0c10d49106e35786710cc616ac2d4914315a22a4c54b864b08362a4454a8ed707ee2a341cb851f151d2a4e77686710cd2176c2e48a9295a33bb435785e10be64514325914115a1451602786af228a375c86d91410c9a2b428a2ceed0ce219a41ee8ec90b92434a8a1c6710cc61abc2d585a9009e3bb454c9145228626ec868823f1bad450e8a09142a28b2a6477686af1dba192c1f78adb1bae18dc86d8ea4a2872b4c77686af0bba2b6c325864d21a6090476483dd1bad450633886690b9144fe00c8025040144f602190d08da70ce435b46cf8ff6200436986cf0fa61f0431d82210b7d44ee0fb90fca2731ab40b7513788ae156a89ac1551c7944ce33a8669061944c633486630d5144be356862d01720d22896c64d0ca644ae227862ca253143488751278d061ac2892c0730299448e09b830ca2431a2c2f086a4a23f1a2435c47538ff21d4a88ec11722331a1488c511b8d260ebc264511985be0bf2534c31514d1445e34b867f0a0e1aa288ac1190309444e341849b0a02046425a51118d060b8408f82fca21f19fc35447e38fc6197a34ac67f0d2a1a9a3cdc7fd0f350cd63568333066a0bb413247558fde1d52886c2cf0175442e33886650d61442630583970851441e35a84918c721fec3fe87d2890f121c0598490a20b005401183a0a2070cdc880c1c904c943fe2288373081143f634282faa1f743ec79d83d51e5943ee8798f3d07b23caa87cc72921ef1fd43a443378d5a0cda87ac4570352154e26d8552a1e70fac1e98f30a1e31f3c38350ef85c20bea876c0b7004d43ae0e581cd0cf943a603084510781439e6e890e588a61022871c64b21c3116c05d50df8cd619dc26f50dd886a11d2355c67f0d55436e02e80db048201d286cc3b108e2138e3be87f50f1d1376271866d09b9435e6e5851b1ba1435634281f70b61106e1b6841aa1a7112c2aac06106d60f0a2a8c55501721542868c05d01ba01d2867c05d08960f0a20dc41b0807112420150cd88960f02865c1ff03da009a864c7eb0f671fe43d950c78c1e1ac2862c67b0cda0c32861c67b0cda06840d1830aa1831fa485fc7fd0ff542f624e849f004d42ee1578640a17342e427884f3179142e65e284fb17f142de6018c1d09de2f4a85ac2af04e942ce234846d1995) (ReplayFast.packedGroup 6 0xb6c1278a96a427455c18551a18692069c1864a97a342486c9098dbb04da2a5c3318675243e061417e91bd1bb2243290fc6750cd2487609e830ca43738ac8ab8e0f1c8e063c02b81290e0e1f3c397921aa34346847158e47018e48728abc1a122ad487690c805500ce1b543fa87292437454473652198d5a00ac0168de71bfa03ac0c0816ca343015403d86ad2426485c1a480b90316069c0d58e031c72388406381290e021c1c3fa87cf0daa1bbc0568443087e10e48d08e32a42f01541a5831b0ebe1f3c39791511c49485603f8188a427068c8ab9132a423108c04b47fb8ffa1fec88f520f9c4e17ec7194a9781622a5a86bd0d71b75483655f85411569482e3298628a413039c0975207854a46b2902c6710cd2480e2e6862ca403113c05d51e3888610fc8f151ff81aa46f26fcc0eb107937666fc91ff1bb205cc6ee51ff82fa05d46fb4df99bf238840bc8dde85731894316862f08660ae28fec18b1c8606340c78e2722ae382a12bc25b015a095c39b51fb8fea1cd28fcc1ab017546868d091dca3ef3a2c87f8e86a3eb1ab413581bf22e947ce20291dd081600ac04151f1838a16ec10a51ef80b2454410985bb1d0d47b63f3872ca3d704a470551e98e36479e3f386d8a2a701641119152a3cb110422291e39cea43fc738412f80ae02b48c9812ea3c31ff43b151df86da10c28eed0ff080a37ac20e8ec4a3b703340648dbc985b30a461686191861476673a85bb1d85452e3fb86e0856f452c15b51d79c4a38cc2dd90ff1c5d475685f87b0a3a73b148d18ed8a3a31674422c65f108a1ec28e7c0d9239b011c0494eed9dda46f28e5c07b00b207148d7825b23931cac8e3c7f70e6d471622580baa323464439651c380b246ba8d1c457234547060c68175015a020c8dfc6e90fea1b7a8dec03d012546ee3568bb30c2e2eba35fc02b231a01ac10786d5001e1afc3be83b2a26b112489a51ab8882111476146cba37646bc398918d0d96372c3c191aaa3771ab47128e750bf60d9c5d78d690766055c3c2c7850d9b02b436686f2a31b1ca439886bf0d961b543c1918ca3731bb40565189a3120a5c356918b1c4e3a1c7468dc3088a18d46b58bb102ae1b1605686e90dda1afc36286d50f0246368c6806aa36f1f9c3c051b584fe099a8d9c05900b639c28d8c1bf04d546be0e2820ea35b44cc0d386c2a3570d9c1d9518fa31e1cba8d4c367098e0eda8d3c5bb07654696010826aa347136c2ad51a18056019a8cfce9d21fe3a6a8ced0ff1d8d466e71790ff1c654666033800302510ae615c80ac8e97020415a86e10fee1d2a8cbc0e722ed465622480ba986b1f9c3824c2d986a30b430e8c2aa3271c148c8c7e70dd9463e878812885731bc415c874f8d961d3a8c6c0070765462e03c807b1c4d462606880c91b99461e18d81290eb246163fa87009087015c421518380ce02b48a4d1490da945e6263812ea2ef02b45dcc6ed0d8a1c14094483f8f9e1c4a128c6ad01622a52105c34b0369000641f8e671cfe086c105883f1cce39fc0e0805900022ee412891771d4a09f474a807b053245e48c1820d0e5a1f9c53a86ed017610cc056518384a2000413e8e95053201ec02c81ab1dd2450c8c0c0ad0dda45fe362872d22a145e6128800122ee3a9472b80c7019e375c76e803d22f245f60d39132a2f70af403a51798d5a0d2415e90d0a2ef20fc7338e7f0382094435786ad054a0a241358021107a38f403c917722ea033472b51778d5a09ac00e8bb90866450c05d81ab1dd145d6149917380b226b64d680aca2e308848a8483f907e062c000825104fe3a5403d82811d4a0a440d58ee92286069c70f80571cae033405686ed0d8a1c140d18e3d22df039c09446c78d8e1ca28b5c1950251454e01680669c031fd4394483f8002094414086c38d5a2a52000cdf31cae030403b916b1d2a00040d581a703463ba470f8e3d030e05d407380572286454c41f80ad02521c0438186bf0d861c5c38781b702b6056429b8255134500061288e571be609b43568349069600040b8817514f238f2000c0c122a601dc0da87170e321afc36187010dc202040008003006600ac0948e011bae04f470f516d8fee1c3a8b5cdf304a245ac72b80c122a601dc13686ad04f609ac7338021004a00d441e8e3d02ea020436f86bf0e1a45b41a480b90356069c2048ee91c3e3b5c073851b02b545b641e8e6704a209b41a58df3006a395c060915300ee38f40ba80810dc21b0c38c81b4a2d71abc356828b051e43660e4826a9773094435680b106920b0c1af4ab7881643fc20f841d1d923b0476e805b086e0d8c1e583651dd2114c2ab855b0aba12ec86c478b8fea1df21b2c43700b6066405686e90dda1afc362878f0f0211c429983b084af1fdc375425184ae455474a807b1cae454c55b80b10356069c0d18ee91c3e38f48a1914701ce094406080c7019e37cc6eb8edd007a025c205841d08463b5c760851b06ca056c1fe87130f9e1e2a128c0e700ae01ec356883f015a093c1288bb902b22e7c38685370d7e45a638b81b6907f039c02b883ea2b701ec1488353019a458a55bce570d5a456c55b8a94935b26b43784a978d5a2a5a8add1551d2a39fc14c81c500b2395c8a986ad22b602f41a4834b06be06d406d87171bae1afc11387290419456e8aa8e951cfe0a6402c8e5722a6)) (q (ReplayFast.packedGroup 6 0x47cc2dd8e7697473ab4753856707ae11c25cfc079088e062c5cf8ba31d56146c2fd928097471ab435983250a2a2e8a5cfc6ad173e391a703cddb034e2a5c93086ad018e032405f80cb1c42391c7298e571c8a377c7289243226a390c5cfce4f064a17ec28d8b9e9bb72a5c9319261031601543568e031c12386c03c927d24963844705826b004a0724703821d24fe387c150928322ba032405f8ddb1c194a0e05c80b50b6616ec1e18e12a4ff498c9308e03152e386c05c86ad1c22382c13580250812385c28d8e090392381c10e8267249649f403c818b00aa18b431485b3250645741498e0d0c8e0b047028e190aea159c517515da2ba083a708d263152e386c9258e0924fa49847018079031602e402a82991c22387c31686290b6649fc10787310f521bc405692838192032c70686471c3138469318e0905322a5c70d924b24c2380c03c818b00aa384470b851b0bf6381406380ad0dd61fdc387878725030ffc006817702b5384693e80b900aa43fc2048e1306c20db42dd8e1107a20ecc3c187a90e62089c107527f8456387254bc1a903562a5a93ec6ad037e07141358e0a985b0a8402a80c9015a1ba437687f50fce1d2439682bb041e18bc30a85b3185943e614980b90c5a18a42d9862f041e43e415d527b84d6390a3f0c7f90fc2197a93cc0c9104949de1158ee6a4eb1f9c382916ea4e7015410e802f00cd49c6192833e95ab1ab40df81c515a949be1b583c0a4db12ec2ae8550a4cf00ac933526b818e088c1498824a4d316cc316526782ea0202932ce952472399a931c127226549860d1921aa4bf0a8c74a525d86a20aea92dc3d1076549662b38476904b01548cc87a90e6208340058005104946c68d88e90a333015436e87092331463e8c79150a4af111c8a15255a322084a929ce4f21fe392a928c7cf0ee138fe72192391c7d493e1158eb0a2bf159c056915f037549361a5826d05a1376e9218ddaa49710fc2218e1721fe384a924c0e7248f065403d832502b245bc922cc350e2143663d4873c9cb71ab472d90d91d0148e60e49238a483065c03c9240a4871ab413e8266a4830cfc0ac87730f521c5291fc04704fe0724100523d8dd602b291dc0d705a148e6356827b04d148de8f481b4a46701547208de3018e06d401592330e3948d6338866910b948be02a80bf245d48ce03487cf0db548c605882d0a45f0204034922da3ce1b8a915c6ad05b948a603d8258a42f188c33886690d5e485a911d13901d6062290bc5c70896192a8bfc0fd00c6455c33a8669028a37e418547658ff21d926fbcc350e35141e3e7873a85bb068c1a440fd81fa38a416e823b1c7503f607e8df705ba085c2838e3780ba00fc06d80748a0f36ec2838e3a925f1cf43d486e68f2b035c14082d08a0f08fc16e40fd81f20b743ca8313062e38dc0c2850706be30bc497850d01fa2fba283c0f905ba1e5418b8e37030a0bd4711917f0a0e143c2a88e39229237644d1897d0a6e26228bfc185134237648a4c0d70502473271bc0f90cc619a433984b50d52347407e818513411e5607c86750cc60bf4339879516e6452425a8e37165e13e4586514985ba1e545b9831915ee2dd45a6914909ce1a241ad8b0d067217e4547911ea29314dc2a08b590a0a2cfa3cacb4d16ea198c33486a90a0e143c59f85510a8238e2366c6cd0f29383e331867505f937d6056914900d128fe19c835a946b191c3144a298c2617424ecc51d16b120de61a87388fdb1fbc3f6432b8de202b2194ce2b22ae383a16ec6ad0656276452a82dd06720cec8bf42dd8d5a0cac4ec86630cea488c16e8e211bf2485c17e87ff13a21fe416d876506510b76911832b05ba1ab44ec86630cea485c3ff87f90eca20dc07c82fd22fa274241bc837065628d452a8df522ae04dc6fb8a29027e150428e8e39147e48962ad9187889a15e26face031bf237d2402c7a10f5e20123cbc7f90f2d0b7691186ad05ba0d2c1a48837865628d452a81a30356489471c42dd831e0cac90b87ff0ff21d94356832b13b220dc19482dd05b6461a90bca3514aa485c529911f0a62489629b8541147e28a4910c5050ae5485e52a86630cd21aa4283850f1452489c51f517f86b627aa8bec2db065143de356826a95ab09ac74148618e6a43dc15a432b8656487a3b5c0590d5a454410691b11c4d0cae195876b240e38a2195c6750cd21d8c19548078a0a0532195c32b10c2487c40382bd0596455456a8e271c4a0a648e585b30c322a56312800090c3487c33a86690d5a2b6415e91a0900f201c90f485d8b92173422c8628900f1ab48be8348865719d4334876304da4554356832b10c221747138e2505320714130917f0e711dae35681a315290cae33a866906561d8e8ab830c86570cac6ba851f0a46347c88a89a2865709b491291551c4e093c910832b0ed61de4403876304de09cc7148ddd01ae388490b9132a44f1a4429d86b8a42f455471386ad034e0d241a58e2500b2454439887290f521fd438f8759063a0c6c88f82f5032637dc2b08045037205c4049476384da48948aa8e27049e0cac3b187fd0ea21ab47119133034e0d24712805922a21cc43d486dd235a09047108dbb018e485c03382db005a0bda912d2212447486c715432b8656488619c921f8cea19a4184521ba2ae2a5e33a866906150cae194832b05ba) (ReplayFast.packedGroup 6 0x384622a84089c0f01543568e8b1d96032c7034e0d889e4812703c26b07ae39d40e4829f1cbe02b410e802f0dda479c0354de99be244d476c4de79be644d476e4ddb9d223794746851b226a3a2a616cec91c960d9421d817523b9001e00380689767387c2208e16975329cc741829d1d652e8e2058404973f102c2384ad5a2fe2a5e9078e3c87ff17ec1ff4a738536497a489c4bb01ce04aa3c9d1e70f2521ee0ba891282bf0a6c192800d001e057c1fd82608d8b08f41ee80550d89152e263812e86cb46ac764843d1dad0d0637480ac84b30d441928a7280cb49840c580b900aa2a5c6ed81a700ca18a43178259068238947208e6d1cf6478c03c80c7015a1ba43fa874906ca39ac92e823d1cf90d961a08e41018e4984712807904b2062c02a8a971cf6478c05686e90fea1e3c05c80650c5218bc3238e7d1cee159c1f784768683096405c80650c5a16cc54b926100aa1ab41a083651c72394c03c80c715aa21ec5cf8ea106a243e40df81c50a952e7e05c86290c5a19c433486470b9a3b6487f84351da12b561b28a9724ed21ee0c580ad0dda1f9c39686ad22ba46bc8d8454b84d63a421b2c2590172019431685b324c2062c02a86ad06ca152c71080c708861dc41358025037e10248ae807d1c651dc68c58e27038a4572221c43f0886466a2a5c36504b202e4032862d0b6618a40c5805500f2152c3b8887b22ba10fc221925290f703240658e450c8e39423b8c6ad037e071493d454b80f20d941a082590172019431685b30c52062c02a86710cd21ab406385cd075643fc2a581bf000a071413591f7087e460a2a5c62f22ba083c21c843f0e523b2c3fa86470e92497474e43658682019454b9261044608741158e551c763a8c05c86290c5a19c433486ad0c8e173473285751db643fc91c85671daa3a4c28d832517390d0612c80b900ca18b42d98ddb034e2a5c931818b00aa0ca47238ad51d5e01e40638341249e45721a0c43f08863aac87f8ea684b302e403286291bb6069c54b926324c21ab41a0829f05260a641948e471d5e3a0c74b82672486191c1608eb1030e379c2ba8ead045609621a0c0b900ca18a46ed81a7152e49843568e251c8239b473d829b052a39a47358267248648e432382c11cfa061c6f18e590aea39dc11b825982ea159c47040659bb6069c03281b383660a841518e6c836739fc14f8eb280cb381c6ed81a7152e49840c580550d5a019473f8e3d1cae3acc774914300f202b437487f50daa06cc74a826b039249cc73341b3a4c238f403c818b00aa450c05686eb0fee1cdc38780b901620c940e2825904da451c0ac815d001a000c28d8ed721fe10142048ec908160db48e08ec11be60f4489a83651db901967038ddb034e2a5c93080651cf63abc71c81b31d220c941a08441088a15268ce8ed0868306cc74881c524c238e403c818b0172015405686eb0dda1fdc3f387370f0209842fd8ed121fe1024763836106da16ec92d8ebc8367498471c8079031602e405a80550d5a09ac01281bf039210247308ed1043a11048ae85b30b760f0c76340659c0e376c0d3818b00aa111c1a0835d00ca152403c80ad0dda1f9c3c081b30a9639047368e751cd61acc3b8454b90f6152c111821d1cb521ee0d3835d0d5a06fc0e08ad504d6396c3598e431d161dc61a8851b1825152e223818b00aa01e44d645499bb6069c1ae844724c2062c3568e251c5638847148e270d66088c1a8826b10f606fc61640659bb6069c1a0835d088e49840c5807b00ca38947158e211c520714111835118590d062238e0724c2062c05c8055068245fc71285492316389c90780ad0bf643fc20486ed23ae38bc1b0836d0fce38b43c0925a8a9349840c580b9016a0154356826b248648e401281bf1bba388c03b821d22ba16cc2dd83c31c5d0d062238e070316015403c80ad0dd21fd436a8065068239049398e3e8683111c703818b00aa01e405686ed0fce1e0403281b30dde1f3c3d386e90fea1b5436f8ddb034e498435683410a921dc4359854b0a363a2c133924304da499c6f6477180f21ab47418267248609b49338de68a97381c0c580b9016a19c4334854b09761dc474385c9078d1dc693092432472061c4c181750ac349cc6f045499cda39d473486b30a36490c0c38de302ea260a1a0c4471c0e062c02a8079015a1bb43f3878100ca06cc37787cf0f4e376c0d386710cd20eac2e883411cda39d4359851b0ac215221a0c4470316015403c80ad0dda1f9c39686e90fea1b7c35685bb068209ac1339243247206fc136820f043a499c6f043419d063a2c359851b1add06ce05c80550d5a0fcc204802506c20db41358e851cd20d048fb4065888e381c0c5805500f202b437687e70e5a1e0437587f70f0e1c3c37487f50dbe376c0d380b90ce219a45cf90ff080a10242e8840b06c206cc1b6845f226a1dc45d180651bd605d48f94ba380f239bc6f1803102ea020a032c07900aa16ec8d783b300ca0f448e08de88ee301547208e4b1c920d062dd925a836702e46ed81a7088e062c02a8079015a1bac3fb870f0f0e2e7c204836121fe1bb43f38781036639047288e4b07ae469a0d9ca971bb615d405c81a7088e062c02a8079015a1bac3fb870f0f0e1bbc3e78771173e101420590ff0dd21fd43c786df0d5a2e8c359832506822ecc5d481b30ace))) (q (q (ReplayFast.packedGroup 6 0x3a848ce80ba84b301545d983b107b60f4475d856f1d71001e0cb8bbd00ca015400384330ab6155c25d855d04b20fe476180612346385c073812b0e021fd438b8e4f03760d4470643f9977a29cc0038259064a0fe4356885f00ca10cc19c86750cd22e042da8e6697030ce403286750cd237cc19c86ad1d36392c1ae83511701244e23f86528b6b19c4334862d1bd6173212cc3ab087a10dc1b282591d95057e03791e90375001e539829b032e2ef403c806500aa02b437687e70e0a001c28b8ec32346115c4898e16801b115c22d8ec8800f29cc14d8079032e015405686ed0fce1e0437587f7064a2ef40328517000e156c2ab84bb02be00341d8415f87b60f5c766856f1d9500363878079001a148c0ac400794e60a6c0af8517177a113476583d700f2065c02a80ad0dda1f9c3c086e90fea1b5400385b5228d001e02a800682bf0eac5de86710cd2057c76b845b2405057e539829b00f2065c02a80ad0dda1f9c3c086eb0fee1cdc38786e90fea1e3c1928bbd02be381c032805507ae2ecc1d883f7097609842ad81c508b639fa703c06500aa376c2ad855709760ec41db83db0b6618b476e856f1dc9376e226845b1db92ece02a83d7076249b42384a73832e2ef403c86ad1766114c204802514e609ac6ed4de9a45a02126edc06507e647dc22284371d2a120c7464a7388a6102401286ad04d6019422985570aba10241b68361080a102c1f9805523ee3a1470383d10efa1e043fa87e70f1e1bb423880ad1d1a120c5394bb3832e2ef40328ddb1bd2382c1b2844100c2468c5d991e51c9e49ac706cdeb1d39381e03280550ab6155c25d83b107b60f5c7034e0b9bd20a8c03c8197177a019470581531dd2145c76191a308ae383470b49139226156a774c2a300f2065c02a80ad0dda1f9c39686e90fea1b541d583f51cea476474e8223041e3976002806687eb01e402a80ad07ea39ac37487f50daa0154356826b03923964017822f00cd0fd61b38055015a1bb43f3878100ca1ab42dd9145076e12ec2ad844d04d63a7c0df90f882a701e402a80ad177a019435692392486099c135826d003a06fc0a98deb07ea3b0a6f5c4570ab6155c05d84d11bc3037c2bc43f58dd61fdc36086e90fea1b7c03c80551cba37ac01783f482a701e402a80ad0dd61fdc36086e90fea1b7c6f0802f1cbe39d46f1836702a5397e02a85bb043a45726f0c6eb0fee1b0437487f50dbe01e402a8e5f1bc20d9c015815382a60202705c2a300f2065c02a80ad0dda1f9c3c080651d1639a475e8e872346115c7068e0a9d7b019402a83670b760edc8a284bb1d1a3a96226855a9bd32ef46ed833900ca19d43348de91ccf0d946f9d1a3062137a674a8e7f067206cc0cb807900ca015405686e90fea1b546f48ea5044637cc76491a308ae387c706c55b01ce12ec0974df380ca37cc1ed83d71dca3b74226856f0aad37ce02a86ad00d600ac0178df3236a399a6f4c6e90fea1b5473f927324c9376e032845b032e376c7308de91c1a468c6f68e691d02382c747c223104938367478ec3086a38347624e8f875610f421b8e0d1d95398614a829f1cd537a60328ddb08b6065c03c8055015a1bb43f387810e5a37a474792691cc13a3e22d855b0976065c03c91a31bda48247054ded8d5e18a46f686529cc301543568e711d0e3a6c1358223037e083a6f4c06508b6156c25d80551bd20d9c93483b69c0f3a342b78e8e9bd30eac7068e069bb7116c2ad85570ce219a4314862d0c8e17342688578977b3af428a917521fe3b1c6ed8bbd1dd239ec14e844513592ef605f80cb1bd12ed635786ad08be18d43278bbd0c3a2ed26edcebd0a2a3ba48ba90ff1d8e111474886f11bb645d25d7c5bb175d26b603c80551ca606344d646f180f201543568e7b04d60a840df81c91cc2087410687310f521bc405691e3831a394a8e0c261001605621fad18301020fd40a9c15300212e7e1eb8055173d46c630a8c98973f451c1da83610a662e7c20351ab9d4239428d3c0650d5a39b41a4834b036a39028cec0d708613a8622480df1d4210228cdc6170c3246ec0aa89989d6700047594ddb80ca1ab405e80c9017e032c6ed826b003a02ec2248e9f248637ba8c1c02b010916d62da8ed49d7b019428a917521fe115420284091d8e102c1b0836d1d7a0f448c184831db1462e8f3873889071154204801f090618a28c1c437019618a4316862f0b6611cc27191468d8b032421e86c4a2eb145428b8ed0a28b10d402a83672289451e02a914587ae0eca8a1c78f08e543e6111915c9cdf29d4886425980ca113c31486471bda096405d8061240937b6356826b003a39ba12cce9d1d160ce435786ad01b2393c1ae8ded051609c412c448389061012737c6af0d5a099c13580bb039239ba758c439019601541eb84770a660ed26ffc171016605cc0ba8dff228a37b2750c01f0175094611380650d5a0d2402a8ed901963a841288ed09d433b6403c84351d423a4414c91809d433b6421a83f300f2054435786ad04ce47d47509243057a37c421681870822236a128c455017618a41678250935b071411389ac8907120c05d4ea381ae094273ec07902a2019435786ad1d163aac76582670692032c1358e75037e089c8ba8e9d24860b1415e8187085a23a42ba88e108d6236a737c0d9051d396e356826b004a) (ReplayFast.packedGroup 6 0x355c73786291ab2185c00046eb84a21ab4032834906721bc4759861f9cde18a2007c61f001e0634128844d1ca1003e30f921f001e000403c86eb135a39dc2258e708eff015448d46eb8c3e487c00780010d5a01941a4800702a21dfc73b8e411d4239d41b386eb053a39a491c924304ce39646f18187057a08cc0ba88de8eff003c90f877f0001187e0328a750f0e187c0c682511bd6392a30fc78708be487c00780010cd219d4356806506920c341a5800700f2015455b8e711c82468c2ba8e7b0ace35746ab81bb0c3e458255bc079135b015415080ad0dd21bb43fa87e70daa1cb448dc22700ce001410646f1854201e402a80ad0dda1f9c3968a7300ca1ab41a4834b123626b43788e9094e70154113820d22a2070471f491b80f20154150915e8f0f487c007800100aa0f5c3c380a7031a39042dd8227231a084a3c3c669001e19c41d585d107ae487c00086ad00ca0d241a580070efe390448d84531cea0d9c375829d1cd2490c6f1817524651bae90f8e4100ca003c00080b314ea001c03c8055015a459437581750fee378c3c3924307fe39a248dce4108be15d473d85671aba355c30e8d548eff01e402a82a10b76089c3be400f80ca487c3568349000e01e40a8805508b6113c22c8251001e39dc7288ec5044e217c3be829904b23a3403f817504ce061c15e88de8efb4954056400fa43e116c128844f0aea116435680650692001c0078ec71ce2392c2b38227173a355c51782bd04ce2ae41298e8684a306648f1400f87ae113c90f845b0aea19a433a86ad00ca0d24186834b000e01540078e7b1c82159c0dd81370e36349c3f384bf0db239e4034813f005a37ea007c3d7089e116c90f8a7500aa003c7298251044e05d40378df10daa490c3fa8e910e52158614c9150801f113c90f845b0aea1154356806506920ce40038079001e0a643be85611c9e39f42b38dff044e0af4517456186ce15848a2477d8d5a16cc2dc8625058a099c74945618d5a01941a4834b000e01e43be877f0fea1fdc36a87170f0e0ff4208891b2472490c2b0491b9c86159c0dd400f87ae015405686e90dda1fd43f3878f0f021cb448d9147001e085248dc5b30b72189472a862f24b123be21992050c5243fc3238ed9087e3b2a42fc5b91db51e463fb87868a9310e421a85488ef7089c370c055015a1ba43fa86d500d600148ae46cb8d5a099c16380ba8d87012404a44e38d6635ba0a9c1530b7239ec2638e0882a73b9c2638e1c800f01945de8007017a031c0658e51089a054a003cbbd00ca001c2ad84838cea19a4891447780ca1b0a21dc6470af10fd628284e0876b155c2ad86750cd215e426a830c871f1abc90541578a0a15e200fc4370c5218b431785b3003d054e53a80ba80c70094135401f876a138c23b4007800e2ef422b801f1d4e46b45de8457003e001c725818d08b63acc229843300f2015473882a1044e054c056919123dd007e0038bbd089a007c75691ad003e2ef422680071ca2063422d8eb308a610cc03c80551cee0a842dd822702a645740e28e8c803f001c5de845b1d66007c14e83d708a6115c219807902a2015403186710cd217440ab838f1cea476411386ca871f2ef422d80071d661ab42fd8b8482af001c5de845b1d66007c14e843300f201540ab8155015a1ba437687f50fce1c5c39691f1234d007e5de845b089a1abc00f864f07ae001c759845308ae10cc0a886710cd21ab42e8838f04ce09b41fa8157087616ec5da8e6a88771ab48dd8bb087eb10ec03c805507ea3a7473a82230c6a0ada21dc297054239aa1c7c05500c63a0473482230b76462200fc007177a116c759845308ae1134219807900ca015433886690ba2007c241843b071e490c73482a11d7a47f43c2438f871e06346ef443b8d5e01fc208842d0875120e3568e8b23b23aac13391bb06920b145d8443b8d5a0fe65c68b910c3a2e2a00fc007177a116c7598433016602dc03c806500aa055c0aa83f9003e0e3c9218e831cd20a848b28e42871f001c5de845b1d66114c2198de5071e378a1fcc007177a116c759845308663a2c73a838f8542054a00fc02b06ce104404186e30dc21f9c3fb87810f222eca003cbbd00ca19d43348339000e031c00f8df31c95007e00380c7017e032c6ef80c91c8a0e3c192801f07f244d4728401f977a114c00f43f9875619c433486ad240a17447278e571c8217ec5d7438f9c86490c6ef42599bde490c746401f800e032c05f80c9177a1ab42268ddb1d963a7c6f792431d1a0c942fd8b8501960f7476d400794e60c94003825907f22ef4229840906da43fc75a80650aae0d8400f8405081609340a886af0d5a39c421d85b51d360e3c8ee807f04e20a2c725818702ea23ba1c7c223006201541f1806b0dae1fdc3bd851f071d10ee229840521fe0fcc0a886710cd21ab456885d108764774762807f08fe30b40c3891b233624721fcc259177a0194003845314e60c9414d86af088a10dc42f83f90906482a43dc3db07a23aea42fcbbd08a610241b68065080a01e40a886ad1d822adc6f383d11cae061c43d4259977a019400384530aae15742ad84bb08120db41b08405081643fc539829b032e01e402a80ad0dd21bb43fa87e70dbe1e3c3c082591d6a00c41fc8e9b10be4774138808490bf0f8c23843f988120db400f84050d5e)) (q (ReplayFast.packedGroup 6 0x389a1fac00d00ca0ecc2ad84bb0aae0eac00f81b30cd219cc263915707e9131e1d58365000e015471e8e251c6609642dd836724720edc7118783038208743d48731041d0ece334801f0ce20eac2e881b3001a001c032805507fe131c1f9840900460d841b691391c5a38f471c91d707a2111435983b3119e1e043f386ed015a02fc5c691351bb9131e00f800d00ca131c22e86690ce20eac2e8800700ca38d471e8e251c72037c35985bb119a02ea263c01f000e0ffc0d9800d00ca117406583ab06ca001c71e8e251c6616ec007445d8d5a16d212cc00715a90036003800d05460ffc00f917f00ca1ab40d982591236131c8ab816f0042038413589ad0bf6117487f8ea11d89117622e8b8d08963b0a263ce35089638ba151c00722fe0194356844d1bb6114c71a8ecb02de17ec010826b1d190966334801f0ce20eac2e8800d000e019433982591d423b7471a8e771db216ec8ab86b31c3213942638d4884b3001c1ff801f036619d433492130866001c8bf86ad1c7a3894719920f00fa48e4921826b1c4637740df80bf1cbd00360038259001a0ffc00f81b30545003605b800722fe01940068deb08a62ec42fd8ec28547032c219806500aa1ab4151915702de0084070826b08ba0fcc87f91f71c2601ec8bb445d8866001c8bf805508ba01ec05686ed0fce1c1427185fb0252385a271c0550252387a22ec43300aa29cc03e80ad232647aa151c0cb0866001c8bf80550d5a38bc71e90ff241e38cc91c924304ce01f47118ddd04da02b40178411237e021212cc01f2436001c71e82a307ae0eac065843322fe19c433485d11c4a16ec0a9920f08a638e409784e282a7001c02a92392486388c6ee821d0d7d04be0038e3d1c4a16ec1d586690ce2174415180cb08be10cc02a83ff08ba38e435988cf015a1ba437687f50fce1e3c3c08b9e803f001c03286ad10be2e3400f8e2b1d5a29e40b7801b01d6096400383291c56486402a843308aa116c22c8eab1d5e3a9c1b38bae803f217c00380650d5a007c3bd801f00ca04bc902815300c237ac2a44153803e18a431685b310be2e34003806500aa19d4334920500c237ac36583ff0622455c7128e3b053e08ac3b8412f8756481200fc01f10be2e3400380650cd21ab4339843308aa116c22c83ff0a96054c71a88ef1d96455c0b7807d1c32139407084c71a622e6419e812e8a97001c22d83ff08b210cc42f8b8d00ca01543568bb11c5e01ec14d915702de02b470980e11771054e003845b07fe1154219885f171a019435681531cea29cc7198ed1053e01ec2a54153800e116c1ff843300ca1ab43c2915702de0084135815305360a7c734415386ce01f41eb885f171a015400780ad0dda1f9c3c0815307611e16003845b07fe10cc42f8b8d1c4a0a7c00783fb8b7238ea00fc85f171a001c03286ad003e38ac7568a7902de006c0758259000e0ca4715921922fe0154219845508b611647558eaf07f63a9a00fc85f171a001c03286ad176a007c3bdce350b6b29e40b7801b01d609665d980ba803f217c5c68bb5240a43fc030801f0c5218b42d98259053601ec003806500aa16d41ff8549015a1ba43fa878f0f0a39d476a83ef0ef51e16317885f171a001c8bf83f721ba11cc1f78ee70ace395200fc85f171a2ed4314862f0c5a16cc12c829b00f6001c02a843707ae007c1ff80ad0f0a1ba437687f50fce1e3c3c08eb108e62e8c7684bb5800e116c1ff845908aa10cc12c829b00f6217c03280550d5a02b437687e70e0a30b45de8e3511de455c0b78bb51c3130b6003806500aa1ab4717915702de384c0708128977b001c03280550d5a1e147198ed122ae05bc70b8bb581c245e22a5d15702de385c070854a84b3217c12c4bb381ae06221fdc3fb175f0f5c26380690f170ec43c586d490bf113c51a4789800e01943568e2b0f123a0a12cc259000e019442f92050c5a18a403083ab0b661b2c8fb8e8d1cd23a4c03e8435053e0fbc6f583ff0ef5217e12c800708aa116c22c8baf176229cc1ff829f10bd096605f80cb04b1217e03e8433000e015405686ed0fce1e043c28e3511de217c8ab91a91c312ec600380650d5a38bc3c48e86975f001c03286ad1c4a1e247344a73800e01943568e331d161e268d2816e8f0b001c8bf83f701450ffe0cd819f1c36455c71c40a380fa0f5c02a800f015a16cc37486250fea18bc8a1400f80aa01f43c29144800f487c8d6921f001e032c05f80c70146028405e800700f201948d58e511c9e377c9218a750176390c225844f1c9600041ff87890fce1cb45398e40972316ec6b44b8d8196031c728400f801e2e2e23b921e856f09a413682b6970b015405686ed0fce1cb41119150970316f4568c7e10f7d2ade6bc8d710c3a35aa48dc91b1dba112c76449ad9d1a112c743491b889e116476248ef88b6113c76c401f87ae019402a855b0aae12ec2ae801e87ff0d9c1ff47879aea355c29d8d2c8de30154037400f80ca19d4334921f061a003c21983b50dd648148d188ee8dd7000492b84450882474c750836523463b421dac43308be10dc1da8548801f019453a800f0dd61bc43c38e768de31bac007806514ea1bc40c68e510f0f037c05d46f1a43e003c30f8ab70001187e35680650c3e0d22375c00f0d5a487c0328349000e117c1da85750dd6390473d85671aba) (q (ReplayFast.packedGroup 6 0x487c3348675061a069c53a86710d5e061c03791a3003e1744000806b0bf639a47218de51d0e05d42dd897b014a0fdc216895280df061c03286690cea0c34357806f1c4238e40358ddd10be10b471a85750ace10444a7813d1bb101be90f825100ca036c3348675061a069c53a807d017610cc0378e411ca6390c6ef80590532146c2fd800110be11641948e511c9602b420883670de60ff43ba878c80df487c12880650d5a19a433a830d034e0d2453a867100de0854165800d0b92000455b861704b1085690f86690cea0c340d38a7500ca036c05d818700fa1ab410a85fb0002217c22c8329236604f46ec891704aa459210ace691bca05d446f82291d2501be06d825100fa146c73d8e911be2016414c817501824592032c6ad243e19a433a830d034e0d2453a80071b7636f46e080652472490c8aa8dbf030e36dc21a82bd058a0b0c10d8175017623b446f88e921ae185c22d8dd680cb001c6e080591b76487c6de818d0cd219d418681a714ea01f46e1829907f610d406b821501760004219806f014a37ac00780651b8d01be90f8001000e3704338866921ae01bc0538dc70ba22e42037c0071ba236f46e6857500dd10d60038dbd1b761abc0c38db7086a05d486b80a51b9a10b4208895487f7001c6dd8dbd031a0fea21ac0071b7a03f40c38db702ea25f21ffc7f50e190fee0038dc11b860a642fd82151bad0ede35790d1085904a6071812880eb017403a43b58082436a10ac07d00b2001c356885f1b9a003c21a80ad0dda1f9c39683b5042a06fc0e2826b1b850ed600385b30c5a11646ea85b91b8d0ece5328abf062a2a021c7c1171c1d0d9609980f6835b04d40d64329865239440628dde8653033c0608dee8573113c31442b788b618a2151c4570ba1096630a8d6e841f177488341b38dde02b20a9c0d51dd904be02c9248814f037c8e240a581be113405d40a3842e01d2037c5671aad01ae54b80fc80cb02b437687e70e5a47c2007c0071b7a033c6e6400da46a1892004c7cf0df9001e0048477001a02a404f80a70012001c03286750cd2003c18691571c4a38840c98e39234638bc00f800104b2131c2dd815309760f5c151855a803f116c902400d801a007c03280c7019646ac15c401f801a2e2c007d0ff000e019402a86750cd23a8418691571c4a38bc71a822707ae01bc36a87f50e521dac14c82a11c4e396c71e400d8cea19a40068763018e001c710400d8cea19a40068763014a001c7198e2505260a641508e291c4e38f491c924322aa217c7118ddd04da38d40179273082237a2006cb8b0012001c03280550cea19a418691571c66389403e800d015a10cc1da861f0dd5003637486ed0fea1f9c36a872d0efd0026003806500aa1ab400680091c563a5c194915702de0ae4010802301c2007c75590ff0812101c753843308aa1124229840b0f1209ac5d48eb31d5e01ec0ce800f0159007e0048e6d000e0024194801f031e391a00fc00d00123a5c00383291c561ab4032816f01d637f415c91530daa1fd438086e9052601f40708055015a04ac219843f0976156c757400f80aa1ba437687f50fce1e3c382800f1c3245e476c400f87ae18d42394009801e43fc006800700ca0154004809f01520ffc229855b08120ecc25d836106da455c26a8e2d1c5238bc712887b0062088c3c5806a80130034730800f21fe0fcc0038009233e38bc73880c922ae110a004c00d001e19d433492131cc2007c1f9800700aa38f47148e2523ae111406482230ee2028c204836d1c5a0f44370918d0012083a051c0071c7a11141f991d71c4a43fc33486710ba2112422980a31c6a04bc457401fa1fe001c032805508aa396c204802306da44e47168e291c5e3894713803107a20324111806b0daa1fd439483fb235d003e00781b3001a007c90d800700ca38f412c8e291c6638bc712807d08820adc0cd83ff2346380a15bc2230192001c8bf80550d5a02b437687e70e5a1df41068615037e0ada00fc00f001a06cc90d83ab06ca001c71e8e331c4a007c2dd807d000e38a411180c900aa1df2051c00700aa1ab413581bf22ba083c1ff918d07ae0a8a007c0a3001e003403286ad076e29e40b7801b01d601941c744439d1e384a1dbce61000e01947148e331c5e38940648223076e156c26d8e0307eb066c41243b7800e01946f68e2700fa38a406483ff1c72110c5c240a3801e003403286ad014629e40b7801b01d60e3e1c780bb01b206221d9c19b0322381215cc0c701923912051c00f001a001c7148e33052a01f431685b31c761b1400fc1911c41003e006921b000e116c1ff844f171a116421980b300aa38a47198e351c5e0a5403e80a3001e102c20684110b6638b46ee8049012e09b41a682b8801b001c8bf806500aa1ab400f800d1c560ca4759816f2432008c1d9807b053a17ec75590ff08123a9c219844908a62e347568eaf07ae06746fa43b38f120036006800700ca1ab41d983b721fe1024717802302dd0ede1d9801f03660034032845d000e45fc03280550d5a38bc71e8e251c660964030807d088248e492182670d9637ac7118ddd01760ffc71c81c1043a02fc15f86b322ba185452c43b3803e06cc006800700ca015435683b30ab612ec1fa83f3081200940118361227238f471291d7088a0edc3c187a90e6209ac003805523e2) (ReplayFast.packedGroup 6 0xc3e0e282930ac21cac8e3826104b60c941368fe523fe0634183c1710f510bee183866f061d0976351831c81473f0c817902920560c9414d80a31eae09c412e873b24a20d3439840a39f8640bc0cb902905360c9481580a31e16032417d8fa100be3f741a8833f0b6a1dbc3b68f810eba471c02280e904c209740df800b038609b40139241200a05c41db809b01b20fd417882390635085639d9251067d028e7e1902f205240ac10a80a31fb916d60c685b48f5303348b347a78332210a0afc05502bd1b2e14886ca87eb00641fa474b80ee1d2a3d0c05922b91e7602d918c84b30a6c12c479980b647c23c7c077245d1e3685c90b68253063c09440a780c2029a3c5c18f24d51e2603b91828f0b0a648e5478387da43ca033c05500cd01b602a806c80d30154034415980f20562106c0590419021603b808484bf01ec12f425b80f6096a0adc07902b5020603b80808763016c1d8415d80f20572108c0590421084e02c82128257015c095412d80ae04b21fec07d07f9020e03b808284c301ec130425d80f609723c0c7ef0fc51dfe3f787c08efb1fbc3ce47798fde1ed23a0c7f90e811d763f3875c8e4b1f9c39246fb8fce1bea1a0c7f506811af63fa86bc81a71de406947778ef21dda3a3c7790e8d1dee3d787ac8eeb1ebc3d047738f5e1e623b8c7db0f951dae3ed87c28ec71f6c3db46c98ffa1b223b0c7fd0f891d7e3fe87bc8e8b1dd43e8473d8eea1eaa39bc7a90ec11c9e3d487268e6b1f3c3d347238f9e1d7a38ec7cf0e391b063fb86c08deb1fdc391465f8fca197a364c7df0cbd034e37a80d280231b2400846c18d82004235ec6bd00211ace06380550d651cc6192819705360cfa396c055031a0324111802d02e61aca2b0c0590ac11ca6073805722d51aa60c686a88e2b018486645ab8d0216aa17fc68505fd0cce3568332896b1a0c25a43c380c20f0a2d4c6810b5116c634085b08b5b1a042d645af8d0216ba25cc683097112ce34184b2896f1a0c25b42fd8d0a0bf2180c68506011a9e33f86a686631ab419843c580c20f121e3c061078d0f0603083c080030fcc00047138d0a43ba387c37321d11c360038dd68e0f001c6e84705800e373a380c0071b991bf60038dca8df3001c6e346f3800e3712377c0071b851bb60038dc08dd7001c6de46e9800e36e2370c0071b7518de0038dd48c6740fc31986372082480481c46d9886602ea365c86104b51b16066818d01ca05cc01691530dae1b643fb87e70df21c6c0818525036d1afe30586b08d6748dc033454ba08e01e4192829f038a152a354c07901ca05cc0ac415f8ad60fb40af46638846122a31ac7db0e89187e27d831c8a97098439c87e70a9502b61a88191044603240e2805900f60a548a986d50db21fd43f386e90e6a1c6c3a680ad04b606ec0da925d04da09bc23281711f82473c7e645b582e611ca2a5c72d00b201ac8a845498192454a28dc4250d61141e09e818289c7138c0ba81731e89138e7a781791ef911de14a8476898f1cb43f3841088ef03341a882b484b301ec0cb832504b20562051c351019a0c940cb829501aa028c13691bd02e211ce1fd81b488bb159c81e43fb80f61c7438c87cf0fee1cec38791c081470a5419280cd06a2065c03d825d0e6e1fdc38c813d036a05cc7c0406f80de028c817906320923eb47e480e7032a0a4c02c8221231d028e0518fc72056411c7d58079064a0a7c0e282610e721f9c38283f68147028c22e83fb1f8a3e9c7ac80c31fbe0d440ba8435832e0fdc6fb81b487f7071403d8059052a0fec7a5827104b610d439c445d852a40a47e18fa11eae01ec0cb832501ce09c412e873d0f521c540ac819b82ea3f72051c21503363f140518fa68887183c21440a3832e00f406a829500ba0fdc38087f50e2e1d247ef80cd06a206d40b891bd04da028c15a44418576176c82d419b87f63e3c0cd80cd1f79066e0cd81c500b20a547de8351082210d63f3872d22e1104603d80d50e361ce40da825b02e209b48de43fb838a01ec14a832504c21ce43f3872d00b20a548b843f7832e01648b742159f863e8402b819720520c9406a8295042a05c41db92750e7108567d080e700ae491a037c06f042a3f221fac0250046082488481248793019c018926f20ed01be037902b20523c2c7e182fb1f410ede03d826104ba070c13691cd20090bee0cb80c900aa0c9403d829522de1c0438387050fea1f3c3f386d505f61cec3b7825d055649c217dc05500f646643d4873d1cba0982037c29f00de3be47e38f8f0192088c1fa406f853e016403c819705f60c940e282610e721cdc3f387f70e5a1db48a8806f24e10bee17d9046865301841e442fb853e065c7d38f15044649e212cc26104ab141c38942518f521dca07ec29f00b2065c93880fd22a101ae110806a842b40bc8318f1f1f5a0a4c064822302a7065441240fd8e5a1f9c3b7406f869a01ae1138f1880cb0d341a78fe2800319d433487630001007e29d8aae8003487c33186750cd21ab418681a70692019400092392486455487b8187057a005c09e83b71bb20504354801f00d603f200fc6750cc60bec00f83f71202256418b88da803f241446f83171301000603286690cea0c3400f800101fa061c09e8dd900d7145c4be401f8cd219d41868a7502a6487c0d380db007a1ab48bd83488003))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec05182210d960d4c7de41af8a7e028c1108f4b038a01ec14380cd06a6187c3658fc104da011c15d80a9031e3e3c1838ef908ca1fe406c8fcd0a9205c40d7809b081604fc7e783ed0de21e4c23847f99c6238cc049809702e2152428d8fcc8a9304fc7e7856b07da06f48f486f088cb08847bc86c70a910c1e09e807b0d8a1b2a15dc0cd04420d4c30f8fc1008e071403d86cb04da38cc1838ef905763de449780d91f9a1fe47e942bb819a0a4c02c802d0a921acc36a86db0dba05c41a0871d0e9e024c0dd82bb01b211947e6430784420714066807b06a61b2c1368293060e47fa4d9c1a701750a1e0518fbc82ef136c1e340a38a7e028c0c68177044203341a98293050e06d24d6ce010ac124be1a980450446033414980590126025c0b8915b036a1acc219871b0e3e00c48f391ed0e9e1bc48e182bb075a16cc231892f0846109475b86b0925f42242aa909492370fb42b586f123d206da477c45707811f163e2856091db30d4394472584e61c9243dc2db064d14fe7e1853f2051218606c8299038a0164014803120ca108c04b826d04b61e1439c91c70b66479c91e90d30de20eb4833485f8ad606da421c02d10851f7e3ef843700c2419a421c0cb10530a643fac7f500cd1fde1f687f6904b0dac1d047fd804a0e8a3fcc0bd05220fbc3fbc6f10feb1f4436a47ef8cfe1ac23f1c565098206dc6fb812a8fbf10e436c81ab20dd1f062db85b920e61f0483347cf84da1f3a3b6c5390a6a04ac922815a850f1f4438b40a38a7e088405140c984da025a051c53f038a0a4405180c9050e1db47a747d1838a1f423b6c27100561db2143c0a3019214fc0e282910fbe152c7ca828701b23fc409f8ff307da1f6c37842878a963e541438fd9008e032409f8ff30fde09b404b856111ea1b7403386f100620fb43f147ef838a0a443f3c25b0e721f968f6820c8fc73fc42118fe684ab056412a82608fbf028c29f81c505223df42a487db8daa1f46700820c8f9f061404946c78d8e1582143c0c9052209bc3c5421384261ce2051c2870186028c7a747cb84da146c04b47bd884a025a3bac54b0ee91b9e2a58fb0850f14fc0e2829101463d3c77d827104b6436437382871e9e138c3de8f7c8f8b1cbc391831a8f87152c7a347c188b202ea3dec0330101028e29f80a31df60a1e09e87b681473bec3198f7d01463f641438e4d1c9e1ac23dbc54b1f291dd670a8e170d611d2e70b8e150a363ec22a5c56110521ca229fcfdd0a7e1d2c2a5465f8eea197a3a5c217045a40140208353019a063414887491eae05d40da87192296471c1388081000a096a3a4c0d500e9198e073818d0e921b8a29fcfdd019a14fc785874b00aa03340c6829100f60d4c30f9005008e1edc13687bd006240c433181710126036481c87ab0de21b5436d86dd06821c743a781bb08ca0aea331c35300aa0334148915b036a10cc38d871f0e9e0aec317866323ce1bc2331c7ab0cc51ef602a80cd052201ec03386b30daa1b6c36e817106821c743a7809303760aec06c846520711ede148807b056a1b2c3a680050f6b479c03347af831a05cc01686b28f5b036490847ab87de40fa3d4c36b0749198e81c80d90cc51e2e0e1802f0edb096c8c580668a7f3f7406680650a7e1d2e7ab817506a609c4148807b0e9600143654725806a070c040892f04b514fe7ee80cd031a0a4406a83530e4a04f47d080e70eda09b48ff8171036a1c6438f916d0e9e056c29f82ba8edb039c0668353031a0a4415a874d0e9330d44d947259fba0d4c066818d05223e040b981b50e3e1d3c15a86c584da18ce0c291fe8a7f03341a981b50e3630d402e80570256456c29f903d035618ca351c26d02e247fa30fc07b04de070c36545b58e523e822a5c2391e15131e818844188821ac223bc37106de19f2220c047050e109c04b4351850e1ac2051c29104de00e4037c1c305ea096c0ef87250e710196051806500de418c7e390471eb60a6c1928197038a098439d90d9107e1b9c7f181750182057412c8003061d09760bc83f480df0194051806f1f8a41247ac8fdf032e0d440ba82fb0442097478a802b0d6509761108f591fbe0d447e281750186065c0a081b520ae1c6c3ae825d20b50f260ad830f8a42020a037c0a3052601940e2806f1e9609c4187825a80df0714149806f061f1ce48f682210419084e8f6856080df098412d832504e23d72032c0a300ca01bc831854b1f8d01be03280a300de3f148248f15032e088c0648fdf06a21e2c3968fa71f06011409f905702be415406c8213000a1acc03381710dba0c3c0494213852608343d48e0102e21d241098092861f1d3c109c26d08ed01be051829300ca016403d806f1e3e3f247f2822301921e2c0c686c50ac23eb47c388f500be1b741958433026e04fc37883c920fa0f6c83c406f838a0a4c03782231df63be41a880ad864a1cc413091c70ed901be0e282930ac21cac39788f5238e1c7439186dd04c20c9477c8fbd019202b41a8878b03223de47c7813f0de206ec30f8fce80cb028c03790631f8e411c14d8325032e0714130873b24a2019419f406f814601bc1878fdf209208840668fc5031a0d44149813d1f0605cc0da871b0e3e47b43ae874f0426110418e430f852607141878fc91f7a0d440c880cd0442131c2b0430f84420c3a1fac0e504b1) (ReplayFast.packedGroup 6 0x6a405d412b88ca3d740958f4e88cb00bc0328471027a015c2328fe5053207147c380e508e61b1412d44738e721cec37d871d019a06d4808834b07a511c6232803d061e3eb2232c1c504b204bc07283b7876e04f40958f7c876f04ac7ca430f8a96093e10b8074820301940178299038a01ec02c805702023c7c19282610e72471c61a923d07ee10cc77b805f017606a479a8439088e3ccc51a8f3882030a640e2810102e247fc136803d00ea071414c825b0e7247b410b856083371ca47d641019eba138c19282610e7230d41fb813d1e8d015e0cb818d1fc901560b891ff01263bec02281731de100be0328fc32052015c785802f1eae00ac05f819b1fba06340808055076e037c81c87ab00d21e3c36a86d7049e0ffc8a5830f02b90ede14e9041031a02fc01583b70dae1b6c8a5871d08bb020c222c527036d01560328fc300ae3c2c0178f571fba06340cd80bf0056015403c844501be40e43d580690daa1b5c36d834122961c740418461036d11160328fc300ae3c2c0178f57033602fc7ee818d0056015403c84450daa1b5c36d834122961c742198083036e102c2ae8461091240e2222c101031a066c05f802b00aa01e403383b7042e4104168826d01021b7c37283410e3a111c22281b7207a40cc2ae90f50cc63e82080c18d033600ac1a581010d650ede0338069042e0b64323903f07de40e2081d14b0836040a055c3ff0155070e32486b0820308fc81f402f80ae3c2c73a8e7300ca035c0178217046640140238100805f019406b80571e163f0c73a90291ce63f7406381c304be40bc1db802f0062131c80243b7818e063402a807900ce1b5436d91e7230a1c740db85b500be069c05d843323720a7482082bb21c2117481c425f82b21b540338003000a09620acc32505360ffc8fd8159001609820e1c0d702e205cc7c0804501260a1473a8e730d610566192819702b1055614286b080af019402b8465046a40fa095c29b064a0d3c23840ab82b20c841a4409581b600f403a40579f8640a47ee80571eae019423280c102ea00d41398725010205543718f81186a04f42da405780ca3f0c8148fdd012a40bc0c680db00ba39d4739803d020a40140e180570142033c81c80a5207a02ac09e81431f4240ec07384c102561c0c8e387cb04b502ae7398e75020a40147c080390d8a01ba052c1ab0149015e7398e75020a40140c680db00ba015c055829d208205547c0813d02863e8481d80e70fc6097a0aac1c301ca00e417a80cd0dee1bfc1ff87270d52093c0ef4105807a036c120810185020b540af80968157015c0c680db00ba02ac7c0813d02863e8481d80e7020a1f8c21981008157063407280cd0dee106c1ff871902b614740db4057831a036c02e807902e205cc8ff91491f0209b4802813d0286070c7d0903b01ce015c055829d2082055412fd03d037f06ac870415581ce0634260856502561c0c38591c70e7a097c0aa854680af015c12d8739238e30d491e812b08661304080c101017504160c6807900ae465a04ac29b064a0d3c04a8f5702ea03042384095869e0c9414d80db076e02547c0813d1f42039c9204095807a0c9407286a9020a09643889005037e001437d824101290ede1a78325053605c41db873b24a21cc2238c18d08e506be01981ae88cb0ed480243d384821e521c1c09705ae057e30386b0820b070c14d80e500720964351806e820306ac81e409582020a04178820080d718c48e186210e8a1cca032c0951f8e411c815829900ca057c78c806b0a963eac7f180c7020a3d6c01587f4820b031c14c810501b241ac42187f71f0a04fc8364105818e06340d3805f00f20a6402c810520ce1b641a086d500ce1bc443083d720d50416063818d00f20a6402c838320d6218415d806720e61b5408283408707031c0c68079053201643ef9180860f013c1d04105853202a4223886120de019c08286d50b6638048e142bb834e017c900415f812a40ac0af822920e1057e04a8fe32056411c7e380650a963eac0af80bd01823d6c09e8fc7007a411c2a58fab034e017483887c10f9e1e120afd02b1f8e152c7d58fe3031a01e414c8059027a3e140b982bb03060c1c0a0906d01660374039906b11b215ac1ef83d3036e4194833871706d60d040af83c0860f069c02e81c5053241c436c87c10f410aee0d3805d01aa0a6402c86d923010ad60db8083050f452c38c4271808201d20d7c27300dd057e21b843920ce136c83740cd80720bd408040a388ee0e9204ac53f014608847e280651fbe06341a981af1e2a02547ac80c9805605d4359409585260884066818d06a6054c7d3872d1f06032482a80c3012903260af813f20ad025606680d9012a05c40da86b30e3e00c43a7904b056a108c064409581b2024c04a826d08460ad4825874d00621ed20d7cfdf1f8a09c47e28fdf019a0a4c1108353035e1ca47d3818d02ea06d438d86fb0e32452c0ba813d1f0603940198103810614ac08142719eb20354149822106a606bc3948fa7034e01740c680cd00f2016409e8f8302e606d438b86d9068106be0c680cd0e1246143a78717056a06d4136817102ea47fc7ac4177860a0c0c33e410588ae05da061c07900b200a402280470092019c7c1900b20961b5c07281c105ea106c37a86c1020a0e0c0f040a38a7e07140d782710186)) (q (ReplayFast.packedGroup 6 0x23d41068211054216cc2dc905d209e116405d81ab20b23f7c0ac80cd0fc63e0c0a1905682b33c5406d845900aa0b0431541539e2a036c7e2834b057a3f7c02a91ff031a06d438d8185186a1ca409e8fa6815301940018f15005e02a407ec21b01f902a6001904900ca3c547e2802f02a63d64054900b048205640328003005e3f1482480a920163d641a58fdf02ea10d41878fa682b33f7c0ba834f086a235c2838fa682a73c548248fc506b602a41e9900a815302a41a78fde81fb0ed480540e381ca0332054c29f0382083439790f10e460fdc18d8fa705ea01ae09e8f8280af217c82a4003805e0194001805700d603f4113806b01ae26b436a927300ce1bc47e0802900620a0404b8fcb08463f341f78fd280d7089c035818d0152038c7a740a980d6035c0cc818d0152062c14c81291fea017c09690e1014a115c7fc8ff11fd216ec1eb879d238501ae113806b0d8e019c378803100563d7c3e18f6f07ba0fc41f78f651eda3dac1b584d70e2901ae11386c700d504b602f89b280d7089c93980670de200a401880d700d60a0404b8007025a422c7698440825b0fbc223829902a61d2a035c0d7088e097202bc00300ae0194017806b01fb089c7a580e3805620a2035cfc900d606447de406b9f923ef411380d7053207141a785610e561cbc47a91c70e3a1b7412d81b500ce09b40b880290125015e001802f00ca01ac06b80df00ae038c7ae8fe520f605d4113854b01fa246c7d68f87027e41f2080c02b07c61064034922d0105038e02b8299038a0c94130822701c501ae001802f044e015c032802f00060a640e2807b00b201ac0718261064a3d7401580670daa1b5c36d8e010682452c38e91c308663f940ba8083036e102c2ae846120f6123432390810b6e41fa071c29900f6016439c91c723ce47b491e80670de2470c219803100560eb42d98f5f0aaa3d92035c065005e000c03580070532040475480e301fa3e1c022838281fb00b4414406b869601ac07e8f5d01923f92035c34b053204047f287af1f0e038c03541018532071403d8059064a097c13081710e72471c8a491e723da48f493980670de2470c2198031075a16cc8098555202d038e13682810f164042035cea9000e0114049809702e21acc3588031084e41da001c02f00ca000c0718ef9025a04047c7815901523ef40c98fd101b6069c02e82991fa643840528fd51f9a16dc035415981b61172080c101025b086c1da8fc0820304040c78fbc8203036c02e829900f601640808fbd0ac21cbc47a90f10e3a0cac09681b70a723f440d581588203036c14c81c502e2082c7a582551f7a05f47bc803f0ac209cc3958fc1238e0904080425582e2082c7a5834b1f7a05f47bc841102863f3a105c299038a47fc081c26d0fcd038e07180b10166036c06b80df1dde3bec799817504163bdc0ae818d05321f440818717086e10e40db8f291e6a15742a9420b831a0a640e280e704aa0c841a4818d076d038e071815d01c63bec0c6820b1dee111e0d3805f02b1082e2a5815d84523cda080c10105a1038e14c80e300fe05741058725088e0a6439283b50452407a223c30f08e23f62187c241027a060e0c188e6841701fc223415d853204a40ae8725061e082c0d5846504523ed2232c3b501ce0a6403d8fd9203a1ca43d3876d230a45a2105c29902ba1c94187821700ba082a1dbc34b08ca06d2105c1290532071403d8059017610cc1a0923d0e2e471c12d826d076e0b441058f94861f0ed412ec54b1f39057603f817509c63e5401f830e81c70574071825d01c63d3c238c18d08b9111e09e84e281c7069c02e8299038a01ec02c80bb086611c410b8447031a038c19581b302e2436438e81b5249a096a238c05d034e02ec219829908ba06340cc8ff521c2029422b8ff91fe23fa42dd91c30e661d1431086311fed117602e81a702b105760ae87c304bb086c1da8f5282bb04a40ae825d08ba385470b810504ad1176223805d053201ec1db81ab08ba1e9c073876d036e1196476871a88bb3b44767821b020a4072223ce4d1c9e04141fdc21b1fb10ede14c807b00b202ec219919684bb0a640e2817100aa4524136825b0e7230d4394825784363e720aec12900ba0a6403d80590a9605648c081ab1f6602e422384391f6e1b9c323874b0915056605d8433020504a60c681951f29040e14c81c500f645ca080c26d04b5038e02e807b23fe02ec136843304ad000e0178299038a01ec02c806501c6036c06b80df1df23c7c77d8eef00ae3ccc192817507f609541308159036e000c8e386df247a118404140e3805e04047e48ef91f7a06441db8f4b01c63e3c081834f036a097438d410382fa04f47bc40e3876e3d2c7de805902ba3de4019817d0252038c081870282bb3ef40c881431f9e0d3c0ae84118ac21cbc878871d0e4604b40dd84f1063909ce14c81c504e6096c39c91ed049e15821dbcfbd03220a640e2834f082209768f6856102bb08a47e94101805e0a640e280650202015c095815d1e3e3bec192825902b20fec00186df08b9057614c872502ba0ed4808415d838a097409783b6825701fc14c81c502ea138c77d8fe5064a098439c8c3507ee04f47ca4101805e0a640e2807b00b2040402b812b1e3e3bec192812f07f6098477b81b70e76471c02f883f247a057421985351e6a) (q (ReplayFast.packedGroup 6 0x18140da85270a4a223c1cb889884ab04dc108c69f09c9082e34f830a836f0b2c32641b5836a230a073c1b7119e1a24442820b0d4a17cc2fc88c7106a1814442820b111e039c108424f84aa16aa073c50b01cd08460a9880b042209542d5824f0b51095634082518ce21ac2127c68100fa013c1d0836d1d9a1ac2109c6770b5616a4027836f0741084625a84b90cee127424f839d0b56079c013420b82a6139c27c84f31132228c0f0c49b096906de0a981b709ce221427c8899072e12e20dbc8cf0d121a94442860b02a617cc2fc88c7106a11fc32982cb10e20c5442981f7060106d62d881d50b5215ec03e807700f607cc42082770c0606c63b0873e82a7054c457415b82b61a920d7c3970b5d01be03788c282a7148c28f815283371a7c09b830a833313e4442415382a622620cbc6850d61060e461815d8c2e18020adc5ed1109056634f81370a02137a0a9c119103d04be2c6802682570b2c1af412983de062a082c6810d7d040e09084b681fb16342c5802681cf14ac44c40e580fa01ec30040e39132147c45740cf823212d2061c6350ed102b629088ae81530b141af40a78d021ac2050d12711310276162864e812b0b6c19640858c16230c460806f80fa01ec2bf860280db2b442df406b836a0a1c0404065880a477c20440578d0a1a0410340558656094419f40398c8e113c3134037834203bc0b3402f8c1e10ba016c67d21d6009c2c582088017031401b84190109002633086b0800b0ddc1ba867c8007000c00280091e2a031c7ef4009800a000c0328fdf019e41540608f591d1202f401e80551d161ac2002c003000a031c7de8003000a02fc0638f4f0006001406580c7000e02f40328009008a39340548ff08013000c002802f00ca002411380cb018e071404e80a1017a01647be8ff101ca00b43db81a70576029c7fc8fe90b76470c3c2872b04da1b041b18fe700924842004c005005e089c00180050196027405080bd005e0194004800b01ca025401681c500b200e40238049202241dc17a806f04da01ac0b88057019901ae75480070a36026202bc6f70dfe106c35e87270dae07841c0806c8073015475480070d61002e0e2800b1f0d00d622583c280130714005907a800b000c03280051df200247188e33017a00f47de80cf01523f32004cf4b01823ef2002c003005e0194002800900d6015c01c813d006902ae24d84b280d700240358dc90dfa011405e8efb019e3ccc054c0550d6101ae02280a9027a01aa054c0bd049d01ae05e80450f6e033c373877500ab0a143de40098012015c05084e3015200e401a830f00aa03047a980e30fa21bda02acf4f035e3f6201cc039018208a47b7403984523fda01ac7c301821eda004c09f014202f401a8ef101ca002477d80cf1e6605742a58ef700be069c15d80a5014e3ce479a8f290b76470c395916d0a2a056a01ac0bd007a093c05081c5020618ca002c003005e001401a8055015600e402bceef01823bea02ac035000a00bc0e280030142015478f8efb064a098407e873a80ab011405e8039049e152c09e8fac807307140508325025e098439d9251027a039c7ca4035805e071400180a1025600d47a78f5d036202b201ac065005e000c050800502e2452401c8f03043600d201cc0a1017a015413681c504b61ce48f6812b02e204f402b8560800b00bc0e28003013a028405e8065000a01ac06181051f0e3f9407280cf20f60ed4808821b007a071402c803900de033413686f7012e380435e842323860d8483b85b3219e0d8c83c4105838a0c9412c826101ca1cec7be80fda4a2039e1a78730818702a4072825901573d740608fe481533df40608f44812b0714005406b9e3e0fd4778400582e20014271914900d605cc1fd406b84363dfa02bc1c500d6015c0e2914923fe09b412d8739186a066c1fb825680af3d7402b8f4680d7071478f8ef700af0c941fb883704c100160e2800b000900d60e28f1f00170c94109826080133bc40b98efa800b3e1c0b98fe4800700bc03280031f8a00240028227001600d47ac802b00ce1b5c36d914b0e3a020c7ef818d088900d600582271f8a3a2c74480d71fbe00d49398067201600c4220904a806b063403c80590daa1b6c8f391850e3a1ca40db8fa700be069c096843323720a8482e82bb21c241542b3905880173f140b8800b006a3d62005c2271f8a3a2c74480d70186055404940058012000c7e2802f00ca412414f8227032e00147ac802b00ce1b5436b83ff1c02452c106800b006a0f22002c29f044e015c805914902e23f7c1a786b3036a00143f2871a80af07043ed92728013000c01780651e2a02a407e8f1500ba3f1404a8f59001200d4035813d02863f7c0948fa720ae039c39487e3230a416438b80a500ad01ae7e28f59030600d60ba8fde80130904805905b01563e9c0358035038201e402c80e505ea05e407186f70dfe002435e87270dca0d840f080830b2a1664205904b00860e8a055c241201600d40e0905b00f2016407387290e061c2436088f506c2083410882a10b6616e482e904f08b20f0a04ac0ab012a3c52055cfc502a602ac0c68fde81573c547458e89020a402c0ac81a7033201ac07280cd01561bda0cccfdf02e601aa0c5c2df21f9056678a905b1d163a24082900b0382036c02e8fa701ce1ca438187090836) (ReplayFast.packedGroup 6 0x128c09c82109183013c1d248b986260c5452948af86322352451c31517dd226622a864e911f185468c483f907e343a442c3af0b7921c630b85e705b121862db86a50d1a2d123c9c7931929217e09384ca90a7139c88748438c2e2a4a420c4eb192d20fe18a8bea906f0c545fd480b9016309a41ac31517fd20a60fe85ae903f0c546d2480b862a36a23fdc31913a51fe630c84468fef0c5445e47f59b220c5460c47e7862a30523f2c5b905b11f8e4a385e712891f7e18b89ea8f3b17a4310479989ea13dc2748c648e731fb4352432589ea13dc58840c18ba60c92019c0c100651cde347873883a314040e8472788be1e72319c3dd0e4d0f6e1ed8736886b1a0c31941018baa10d2062c0c502010a7614e87988f1f00ac3c747898ba60caa0d2c0bf0f11001e00390e681eb069407a4749807a1d223edc047041101e603c807b01291f46152835c8f9f077413b47cd85ce0c2228ac1db0a291f2e152835e8f871a4435a47c18faa18ea3dec6790b9907060e0821b04191ede0d585568f6b147c296852b12991ebe349868d0d2236ba3d5c0df0aed17de2f485f68f4317a42ee85f31b391e761eb87448f2b1e4c8d88c928f27186430b8c8c8f071a742c485c68bbf177c2ed85f513fd177e50185df19211cb639690fa8e671cb479e87831e7d1cb6399872c8f1717dc64485f513f917de2fb85f314951e161c6838913e51e062e985e90bce3242213cc89084e320a033cf611e4e00ac03344d989b244da3bac5a10edb154c31d4757839208123a7c67d08ee1d362c8802685b31a2454786b481030dac38a4067817e020403340f581ea05ba168c2d10c120b62192c57d0656186419242b58092024a019c033056901ae060806a8e97017c03084dd016e02d42ab47458e8a0f8c1f4909a8e8b420c1f79086856b05f415a473b8b5219dc25b472787aa1c9a00dc01b0026142c09246cd8b1216a223ac6cd08e91ce630c85bc87b30f641f28f208e6f1cdc84283f1210d1cde1f383e921390f6e1e883dd07b64242399c3db07ae0f7485441d18d3e07421e6cf31079a3c9a398c6090d611cbe0c781ba8003000437e472d8e5a0fb41f7909c8e5b42641f8909a8e4f0f3c79147258b1216aa32ec6770cd6138210cc2191e1d173e2be859a8b97173c33585ca8caf197432b84c8836b126c0da471f8d121ad238ec60f012210c2388c36707f91c2e0ee85a08e1318142d44703892a446a37fc565040d1bee19c83108def018402f849b09c1086610c8f1a8de3004c00e860b0c1e08220a9c15321f91b9e02f82df06191b9630685b08dc7018436fc5890b99197e349865f22351b7633b867b03a50d8e1b183cd07611b66059862c8d9706441a791628d8b12841bd867c8d831a1486346bd830e0624075816e8d670c545a046a98fd61a8e3d9859a8d2f1ab435846638d161a92319c49b0c631a7c33e4627893a0e8a310c3890c3f15fc2cd4601870e17b42cd45b78d121a92022c187030a011404b41998b5616a4027819880ef185c2bf80770bf916d630a85850bf916661ac856b854a18ea2b2c60d0d61154e3bc87d68a071e6c26541b1836209d2064c18d0191004639b801082b7140c0ad4549a17e1ada29fc6130d6d14e63b187568a6b13f40f041759ef605d47a1451b8afe167228ac5eb0b39141e12985fe89c700ac03344db8ee21da226bc30109a30ed41af44c7805601a49168788891b1e0440044738c0a1ac2238c049012d119650d8a07070e27d20e8c137093612cc26f84e108ae15520e7c1cf03a219f2230c67d03a20cda22ec0d704fa025a223c68f0d6d111622c83c6888309ec0e48268886f10dc78d8227205910de11d822104723c3a21ac5ed0bce323a213c5db0bc21754643441f8ff61fa220cc5e1215e410c2dd909c882315fc2cf43ff8c760fee36887f0810348b404043f781e605ba1fac04f004d0f4e2c7869d0cf90f260598628876f13441d6c457078d0ea62ff839f86720934198438386860b9c1984381812206221bbc48b0ae90cb6196835e86c3143c355432d814a15e2195c57d0b390c962df830f8ebe1ec214fc57d23a1096628785728227045c17e40e7823e0bf2071c6990d4d02b607581668143185c35b406f80de22bc050851d1171028607388cb115e142412c40858af215cc1af80a506b501be07388cb221e2214037866d0cd212cc042889880df02b403788410c1e039c465867f22621ac203bc59b0ef21f22037c0ad0142038c026837f01f2202c1cb839111820a7c4298113004e0b8c03b873f0ec201ba03bc07700f609dc0ea90fc853f01dc03d81dd04ee1d0c3aa877905ee196c2cf40ad815a223a143c6050ca509ce1cf8019075109863e687472169097e06c809684bb012420f819986da0e820c1c66b0b55054e33c85ae8143054c07140858a56223c0508607010a182c46388c30f9223042bf87790bd20e242cd415b8d2e443a0a9c4b50cda039c88788ca81cf054c0ad889901ce139c25a849b110a13cc451415b8332039e07388c103061fac467868902b5060e07388c10f8e01ba050c8af0a3e0282073c15301ce1fac056888f04ba1f1c0c180a684bb0974457839704b1060e467807d00f618140c188c684bb19cc25b80e284b3147c44c425785c20bf20dac397096d039e467868901ce22e444284fb0d4a17cc2fc88c7106a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc25f8ad492ab255472d4ea986860d6a753c66d225136861b68406992b14846634c85992a179c2f98c84992b36842f68c949cf30d0c08c84b70cda1f3273ac60b0d2d3976336867b06860c224ecc9d9169925f6294897c921b24342978b1e92ab14a429389549cb7331c29789888ae31ab473c409d813a15c47398e5a985714dc6154cb98a4e147465c49b783ba076c4db4571813a397470c85709cbb397473a8ea19d42148428e8cca9d43356c2938cbe8cb7196c17b4e9f8d3a164433e4e9d9aca14746c14e9b8a8214dc69d4e979d12356c291898c9d131474294898096332c642908b469cbb39d4202809d1cba02747448e75080e0de41b68e8b08a93a5633b866d0ba13a4e28e8b4a938f0c644e34e9184ca0cda747cb490a3a2d52746ce8d120e148c5a34e8d8a3a14a44824e89813a3a24739840706da0de47458e8c9d0b3a1428e852719813a367398405080e008c05c81691b9d3a2e08c84b69d1339d4202809d1cba39d4743c3151d053a1666685211ab93a0e7418bdb0a42301a741c51d0a4e2f62740cbc70bda13ec2ce8e7fa1921a924dac1dd136939f608c873a9cf7249c28e89289cf30b9c21a4e778bda2f2273ac09d1ce71a0c738c6070d2d1d563aa877905ee376c2cf40858a160212737c529104139b62c681e70b551b3630286cc9cd704740134e698d3619f272ec4490ae3142c2b84ddb86fe03e425b4dd196ba14a4488495192a22564293898c92a314bc2948cca9147228c293852912a1234e4698bdb0a5e24a2469c5270a522482451ccc30a5e261241fc83f199a14bc4c7483f8a4e14a44ad445588aa2c64297890688ab149c294890086f7228c597409d91a620fc04e8cf51bde1474680409d91a620fc203837b06f2374441f88d3013a2cbc203802504ca376a04ec8d3107e101c1bd8379080a11542248b2f0c1202745f783151ba338e468e483f9cba181c6e8883e9ccf0b2c1224e6199e614846534e5f8c0a192a72ec83f1cb7101c1bc837b1c7139662908cae9c7319fc35682e70d3219f26e5c6051b96101a41fc83f1cb2181c71c4e59907e1014203844908aa009472c826507053966304809c9caf395c28e852312c1395e677852912bd39465f3851d17d120fe5d1883e9c8714845eb483f9c8620fa6eac521195920fe4698e5107e620fc2bf8e5717ce2fd45f98be90a6e37545f68e5b0c26396272dc5fd104e1c7a72cd0ff0b95395e18a8e5599f21474682483f91a620fc728ce431ca1394e5938b158a422c52728c8d3135937566ea88271c79393e28f8d729c9b12546974e4b8c121a5a5d1c605174539160ee81db135d38a62968e4491a738a43038e4b11a61012725ce290c0e38924bec51d12f9391e28f85251aad391628f852512ed38a66e88e291c8715d470cc4491c31390628f852b198138b628f8e2c9c7f0db44604e3d8c3a1a3c35a4e299c7238a271dc51f1ac938e634b86611be538d61a18dcc9c6717b45824e2d8a562c5a714ce291c5a38c6292851f1ab538be6088313146d38b6292851f062a301a715c52b197d38a628f8525168d389e18c89c89c4b147c2958525196d388e28f85251ab9388628f8d7a9c3f0c5460f4e1d8a3e2d4a70dc31913ad386623f84049c2f0c544f34e158cc219942e34e138a5e2a6a707c52b12b1383629589549c1709341c149bd83b626f2478c52d11e138263f8876b0b79195e1e786569c0f161430e8884825f16c42d5839b025d381616583589c0714a45944dff89f62c026fec2e71bf71a741864df78a4a26326fac525120d37ce1a187cc9be31a7c09b84de9bdf11fc2ba4deda21a0d7a6f5c47f0c9537a616680ba9bcf17b43104de58a5e32926f1c52f1629377e29589509bbb14ac4904ddb862a0e0c5f74dd9862a24aa6ebc315150537562c2861d0bf914fe29f864a9ba319fc34b4dcf85ce0d0c1994dcd8d3a1f326e5c37b06da16a26e4cdc71b92252429389609b9314a42978ca29b8f14ac292852d129d37164b5852f1959370e5eb852f1245370618a8b149b7f175433149e5862e2792649c315192522be18a88ae9b7b17b45734dbb8d1a30123efc3150fbd28461898a1097bf0c545ef49dd862e27726dcc3191385226622488989b6f0ce41ac4bdd862a2f72630c4ed09f231826bcc6ad05ce0f4a696c4550c59324e1898a42991b0c4c47547f78fee21aa523c5f90bc2291a63dc6830d2d311e2f385ed161d30d62f385ed128930b62048449086122e645c8c2e985714ec6944c198bce17a464b41038732040a5dec7c90ef2187a5dcc4f91625271618c89c493c70c5c4f149f1862a0c5c4f84bb58032081a5d9c31518252ec618a8c08975f17a46394ba98942009a5d1c6ad014d2e7e18a8be69733117c2ba4b91843616fa5c6c6690d6126b64d68b26971713dc27c8c80970b13dc27c8c7a94ab0c5c52a4ad58bb6198a568c31518552ade27b84f918f92abe2f986a4952f18642ed8a92951f0684077816894f30c545f64a738bce18ea532c4550c51294e28e8b50946b0c5461149eb8faa18e24d9c68f0c321ad24d6c51d165124be27386aa91db23b468d491b868e0c2a47ac24904f6091a476c6191a25239e30b861d191d235630b861d1b11233e30b861d1a29159e27884fb188d11d62b384748e67128c33e472d8e5a1cca465c5411a69231e30e82d89187) (ReplayFast.packedGroup 6 0x33cc7409113168e2ce42a0887116b639cc58c4fe7a2263b5a37dce9f004d132e3cd90bf0932150426586b9024e1bea77cc1231ddf044c14a8f5a9daf2ce42798b069d033a0414a812316bd3b3e1c884b69d030a546834cf3852a038c6798b5c9cbb013c1d18e33804a081267ac805099533ce0918fc4852b147414a474f8d361d3a5d9c31514fd2e7e12687c71f291d568898b3e8caf049c17d42958eaa3ab432b40d1852a03448a648c79c6616dc3f587b31bce2c1232bc7550cae044c0718b9f19e62ecc46384e70232397425a48c7868637cc34e88c7157a35a40ee857d0baa36fc864859c918f1a2418b8cf51f8e077400f88c7157533d62ea85e7146638146b54bb38cae2ecc07181130cae1d545cf8cf3158235d469881dd0d1a3f1c2ea8e351add33ce77c8b4d16a63bc44388b4f1ce63b5a5cfc7550cae044c7ab8f7d1be61a7467a8ecf0d1233cc00f8b9f157533ce0ee8fc70baa14946794b9f8c3a175416c47558eaa444c32b8113173e3df23aac11301c61d541d94bb389e213ec62c47558eaa07745d986570d120c54606857f1d012e7e2928b9e9d9f13c427b8ce097671d545d986568eab195c08980e30d5a1d547678683109a3be45a68eef166e3b5c7f381031fe21fa485f8e3d16960bbe1e98e9f05dd3fc671988609fcf1a243368fe710023f7491345038a061fa27f3c4930efa132c09390c49d9f044c7be475582262d4a32bc51d1f8a038c32b84bb1d9d195e7f38fc501c6044c5a88abf1ae634bc0ee857f0a761a4408c8ff10ffe20043aa87b30efa104428d837f097231cc27386569fe335cc35c8e3d067237346b647558ffe20043aa87e09fd30f3c2644fe781c635ea7f2c1e503ea009a7f1c31516253f7e18a8b529fbb0ce43e64fd9862a2cd27e8c69f22453f167e28fd09fab181c2184fd38a3e2afa413c8270bfd3f460718e548fcf1f9c5aa4fcf862a2caa7e6c5251a1d3e1e7c390b49f97298418a8a7c977b2ef47ca4fc9874a10a27e3c6a52192146a7e2c0e31c613f0e3cd87e8937b07744de4fc18a3e354a711c313147515262a487d28edb17ac159876d0a351d462bf84950d921ec43a88411095a0bda683ce231a0d059601081649eff15fc3ff88030f661d043e386d1082209e42fe8f7f0c792aa655c851f15513ef6603851f17d1363604681889153147c45448d591aa36346cb475589261d524dac1db13693ede2928d1e9f6b149459a4fb38c32408a7d8c6b51f5b475428d49bd937a29c27d5c51d1ac51dd62f487749eff01fc1bf83f31efd3e9e28e8525154d007e29b801e9f43046428684b49f3b14745604ec58a6e3b127cac57f0bfd3e3e0ee82771f0f3e1428d44618d5a11847484f858e8e1eea78ac5251e293e0e2928f829efb14947be4f838a3a33c27c0c51d19e53dfe22f842a9efb14745934f798a3a2bba6b8cd61157a35c42d08f6f8ef23aba7b6c5d706553dae23b83a29ecb137c27084570aad3d8e2d4804f04013d8625090ca9ebf128433e4449889210127aec3f306fe10a27adcb290a3e2d1a7acccf7055e2a9a7abc51d0a4a33ea7a9c68f18bd3d3e157863a999b341c2958ccc9d6314ac6644d8d8c2a363273cce791cea328a1d4c7d50fa61f1c85f86b50d7619541d4415d8faa1f4c3e390bf02ba0e7c7584f4b964614ac5994ccb999614942938cac999734142958cca9e8f3ae41fd8ad49e8b1fc43b585be9e8716242d64f398c0a1c92712c6050b61328e7128ca2935b38b44d64cef802e00941d04ca39946149c28e8ca09947328c2908cee9e6b30e42938c4a9e6707e42d84f298b1a079c2d749fb862e27ea78fcd0709f6315a785cf0b17d137fe28e8a18864b0c945888b5d09ea2cca192cf1f064a37fa78fcb0709f22ca2785c4fb1785338e292851f180d277e18a831713bd1e6602e805f0299159e67187990ace3c2a78ac51d19ed338e6718f1f1e29338e6718d0509e6312a78fc4ed09f2316a78dc3c10b953c5663f84eb1a753c2e67584ef18a93a9e08c850d1d4e12d277dc4f116053be65a884f1166d3bde2c286150bfd39e673c82e185c2048e09182fc9de33bbc5a98533168939e673a8e791dd13bbe29d8537166d3bb628e8b049dd33b5c58c4ee781ae0b5276ecedd0be617d44e04edd93a617e45874edb8be62c2a70dcb710be62c3257ece1b15f93b6630b82d89daf149c28e8b1685df0bbc013816582ca3a4276ac51d157d0bbe17682ef004d3b4e23690ba985b30b421744738d0211ca768c6170e3d3b3e8898d2e9d9b161430e83a9088d3b2e34486190bb6441a764c11903113b1e34e85890b913b1629d8bf69d871a741844413882e104c7b14e799cf239d476147c38a821f0a761cea11d7b1a648944e87889e123a73cce79072e0e747438383068604640c4845d06ad39e673c8ebc9d83185c3f587e90f8e42fc0ae85130e3d3af673a8e869d77150438f4eb98c32176c31c4eb78b9a172475ac45907810cd60d583349d67182c1cb85b09d63185c2fe86550d6d3abe1578743242a09e2756c3430d3e1f32755ceab0a4a14a44b34eab9a0214b44c44e4799ea391a73ac6811ce933d6292851d19e9391e7238d009cb71ab401382ed0e9d35fe1d787369a6f1a846c78ac71afe364c0ee85e70fea0d0c17d87cd026e1a7469b8d870ebf15f43c487b10ec642fc3af87f11366)) (q (ReplayFast.packedGroup 6 0x15dc298855b09b2116c74a82d70f9601d41848245067207542088a81118d1f2e0a3872d024e327c63288e70f9511e623c85729cef37543554e738a160a5272cc68f1a8d39065a88521164538ae1f9860285df1ab41774d719ae207742908abe9c432bec5bb8a6f16222d445ac8b7a917322e45b94e1f83ba076c4dd4a8195021ec42658d4c9c172bec0ee8a889baf403480d85fb2045375614a850b013935c655281dd164535861b583c488bb11745bb45fd8afe17f2606c2e101392e7e2eb8dac89971a442654b158bda17bc2f38a0095031e0430b851b23aa1aea463cadd1b6a30dc3c08abc84c309846bd409d9d5202723bac84307fe06c619c87d0813b0b9c0d8809d04de44746b0851f181909be5f7911d173d027604e851f04de06c404e81131fbe0c54463426f813a2a040d8809d0226147c5778c1303ba1a243ba8fc6813b09bc0d881131ae206c4413809d062a2c5204ec1b1104e0c5414a809d0112023473886650cc211fc30381b1166a21243448dd51b7e2cb432587cd0c460d1c05d4dd58c0e1fac3f487c7217e3b3459684cb0b9a2c9487f83bd1f9135c60898bf515d629f434481dd1f8e17b45e14827862a2c9a3bac5ed178d09be0d8811304de1dd441383150a3e2d3a413c8850eeb2fc428f877484df06c4089826f104e35846b883151ba90e7e1cf8f949bab179c5388843069a0ffa6b8c3150bce0abc1ff8e1c904f2e7c4138fd884df1dd428f8bef04de29f26b0c51f062a2d3264ac69d0b912e7e18a8b2e910b0c54598487199ee148465548278bce16dc3f886d10fd61f1c2bf88710c2e18ec2fe85131eb11dd66098c0d181e185c2f38a930b6e0ce43f58b9f0661125e24b849517ed0ffe30b83ff0b6d09be5f38bf117ea05742f386890c2e16dc7e3863b04de3b021c6c38d104d06c617381b08edb2d4428f8b3289ab14ac59743358a3e2d32188c615110906c60d883110eda2b12188c1b10eda14fc19a82950622325423f851f1af631cc6bb83830712185c2f484d3849a2ef2188c2951a4a33e4188845f08fe348462a86170ee90c4614a85750af2134c26a8343062127ae3d989ea8eeb17a439f43359972393c65c82950d5a0cd423f8607032e027428f807f157e2d440ee8c73071210443dd874704f20a94329433599723f4c65c83350d8b34dc28f8cb91af62d446bb81dd055e185c63983890ee90cd67e9833508be34dc28f8d7b1aee31cc15786170f3a154c31e43359a6e147c34f868502ca1ab44588d7b1aee185c19a8a3705fa43f48818fe503021b1423b842a9a6f147c6084cb9852a2aac6928d1d17e633e464a847f1972348264ac295192a15e265ccb5918a93256282829496b317a4157861702ba18ea540c51f15012ac65588c0c8edb056c14a473f82ba18e219ac1d90ed906c60d880e31589096612c851f1cb109667208cfa83630a5412c81b108fe181c2ba82770ab602dc229842d052a11fc303857504ee0224871427782c60cd20d8c53f04ee10940d8873f0a82147c3488d210c2e1ad43ff87c71c163e520d8cabf1aee185c0898b5103ba0e0c1a1824d06ba3e5415281b08f971a4467a86b484ef09dc29fce4f1a3909de14a86ad084a1f2c3038197013a1ab4303819708fe022429f82770e7f147c67542778a7e1a4428f807f1556226c13b8b328a7f01fc55f88b11a5e2d44348827784ee058c871857486673e1413c427783ba0ccc19b8339049a09dc39f90bf0a7d1f2e21287cb0a3e09866088abf1a5e35dc15786910c2e44745a881dd1efe1adc19c8331049a09847ca47cb99d62aac5f98d210d2233e42a08e8103aa077487e8b32884b3884692409d8c0e11fc216809d08a6019212cc295084a058c12c43a98f9618ea0aec6170752144c0ae4abd9ede146a558cabd1ae207540ee82ff1699096612c850f08f3156c23c8578884b0a5435687ef030e10945584b198166156a562cac50a3e3752562ce2b19f12ac62878578904f0e2462147c9892e12646754481890211e405d429585ce39e414a80e30f92360c4138b55062a3aa460a482782460a543e48e791f8233f23e4c2951cf21f2428e8d608f932ac47568ab1052a209c73c851d197239cc6b187c91a5237cc6b384f10d3a30ac6af85db1db12ac617387c9052a39e428e88271812048c18a8e8e904f0a5473c8f828f930a540718e791d390a56173829488bb17a4588429596320a5422e8b591aae038c6c88e791a6e39cc64a445d96b2444c2bf82951bae0e0c1268df30d0e1a7422e8ab115722b3456285410c3a209c35a445d96b2375c7778b19052a0e0c6f9869d0cda09341a187c9023212dc0c48357009211723e4c1dd0afe39cc46a85ff0f921de4080851a9baf2c6414a80e30fea2d648898eef16320a546eb8eef1632387c14a81dd062a39da77cc49d1d6d39de85c86891cee3f1a70fceef16320a5470f4eef96b2444c777474d8b1e1d32777c29501c62d646ad8b191596077469d8d991d361a4477784e7023212d425c866d06fe10443d890bf1fba1ae2777c0e3052a356c58c8d3b09322b2c6cc8e9b0d22077463f8eef0d7238f419c8dcd1b153bbe3ff88010f661df428d8fe908213a0630b82af1efe1ad25accea916b133ce2c885cc96b33f1458c8295062a3ef258cc2951dde2c640918b5896333bbc67982951df23f9c77782951df2) (q (ReplayFast.packedGroup 6 0x368618a89c093c3149460e49df8a4a27124e3c9c715da0c5c4f049c593be27145754d0797e60cec5ca4cb99eae341a078c30d01e219f2649c0b10691318619d8c2e986f2b941298b72977f36cc1298bbe821f043c17e406380c648ec61b47338d3e1cca172c9ab062a26ba171c2e305ca009a61bc0630c0a1a045ff87ad0c9d2e2e1748b8a97ff2bf435847ad80921eb25dcc133028d2ece7e1911a80c7018c14086050d022d62244c44f09112e2e175802696b31ac43268afda25e487a031c0911b42018a4e3c315138d2af629d8d2e94bf297c3584a8182c2061252fd21f24560612031c60500c60a243a4868100021ac2031c0630232296e3a48185086b05144f2813502dd018e024809100c60e82170c43505c127c62928527195d2796077814484a309442d5492fa43e1ac2453c8bf116614cc45346f78dee27c452d8313186d231e34f84a305d619f2429c4990a82446a27ad0bd004e044425a4325864a0c5427a47558eaa2e2c78f4827826e37c426e84a107851f3639f8bf28f870244216478f826e0bea3b0c67b061113d63b08bd317e613d460e47619e1613e427b8bc88eab327c69284f51b311cfe5108313166510de28f8ba0847710dc11f823b04523c2237bcafd16f51b168d083088d47177c5008c8f0bc6326a29fcf3f0f1e3dca230c31713d910d664989e518390b865ae89cb06322bc2137c33b0ff1098602f80b506920bea0b2c54f027613920aec68b1a91048e57d8b770566275204ecfd917e900b6754809d09ce0a54673809d09ce09bc0b2802d02460b843aa831517fe13cc5e74123813a139c016826f05ce048c35588c6805b0274273826f02ca00b4170815d04c20e7c279831514c50e7e18a8a5e84c329fc2798a7a805b15fc04e84e704de0594173802d0d562ad454c826115ba2b6c34885e90a82185c39f86b507be1a8c3ff41658d060b9c0b2829482bb0b9c1cf815d062a10465a084f3161d057618a8c6102ba2cdc2798b04873f38ac17786890822077428d87b1217e1d841cf8bd109e630021cfc617073e0282208caed09e62b9a177cbd509e63012016c295013a139c137868305ce00b40b2c49b0d3e118437b8a80805b10d414a809d09ce09bc173802d1baa09847108db51a9a07742a08119096a12e40c4818506fe108c0b184110aee1ec42ad84d9217e116c71e8e951b5900b6016843504de0b9c1578dd504c238840ee816516b2185c6328f7f0f85059664f85e902322af2016c09d09ce00b43558c32805b0274137853f086a0a54273868305ce059435686170d8a14d424d869f0d56048437b8e0b17a60bbc01685e90c4a409a362c09d0a7e185c21a82e71baa09847058bd3180617a434885411f6114fe27386ab186d10d6170826f813a10d429f826f223a1b1427c831516191b1627c8bce8a7f14fc34f84350d8a393c429809c8d8b1a7c04e84e7221e347221ac53f013a1b1421a87cd223a1a8428f83b28f9b44747e5443585ce1f3488e8ab309f210d418a882702ba2c12413c315177110d628f84348f9b1a7c88e88270f9a22164428bf08f9b0b9c72d85e715d62fd40ee86890a361ec43e690bf06720282362c53f0d3e027427386c5125e3f4c34f8852925f443c55546c5925e027488e853f0d3e0b9c42986c4925f027429f869f09ce0b9c8878cb88a7f027488e892f1baa14fc1bd84ed106a0cd2497c09d223a0b9c4978e411f9613b45d98a629c83390428f84ed166e0c545fb4e41904e39044428e5b82ba3f62720c57f15d62fd45f88be503ba1a242f386170a8216748ea86b4904f209c5f3492f813a0b9c720892f04c2147c5554e419baa44741738e410a3e09820aec2af0c2e05745394e4184c234945998bf31a4233ac0ee86910a823a026eac92f0139339e23f857899c310b4032840121c91d5658684f30ea9318658984f322262d1256ccfe317a92ace27c8ab18a3e31c23e5c7ff0f66187a354cc6118a213cc6734601978613cc5f2447988f213e42768c5888f333842798c48886b2f9c27c8bc684ef1a6c2e4409d8d5a027434184350d6209dc3088dd5052a1ab42bc81c306bd09de73986ad052a1a0c35885790ae6108413b84b3093611e221ac09d086a19ec6ea80ce886b375404e84350f961a0c14a8e710d5a14d424d869f02423dac25944cb8afe180221ace41086a02746ea86a91cb6078425a84b90cda0dfc73b87eb0fd21ecc30f870b15662ac42658ad89cef16dc35283151b75396e08c809c9503058c5404d4f8d121a346a74e41886a1aa4606c3151c551aa66ea8435181a1aa404e4a6d969e148459046a9988e1aa45b88af714da2d345ba82af0b6e1fc43f486d114e618645b5869d023207842658b3e8d53311c2bf811903c212e4430837f0d5138ae2f685e717a1375e1268e2a886b027488984351baa1f2a6b8cb1f18f714845a647cb852a15cc2bc82770b2711f42ad44359baa303404e8683052a1ab473b82e702ca1f2c29a849b0d3e10d409084b308c21bdc23b8e5b0b26058c0168625039e2a042038c7b15ae2dcc6d88db31b5607747d94c7b9bae35c47204a81890215e23e5c7cb013a184463d47cb9cee30346ea809d0f96231e56b8b731b6230bc0ee811909723abc60c837f0ef21c2a3e5c09d05ce39dc6ea829504c2046425a84b9030a0624249866d06fe0e6421181630112) (ReplayFast.packedGroup 6 0x220407188bd1cb620c402f805d002600740298293109e0c5443582fb06860ce445f885b05b60d042dc8249048e22dc15e869d0dc608221a0c79909ce220407188bd0d1a0184352813115261fa426286130b761b2445b857b1c310a4e3cc80e30976017c02e8145023e1442029c05f00ba051402f82fb01c622f40308f9300a60c544278117023e205a029c06100be017477a80c7110212ec72d8809016e02d4029886b068622fc2ac8faf0326150c0dd871b0e2e479c8f6834124e615841498f9b1f4a11047d4488180be01847cf805d1de639cc44048939152224a739c3dd1f45396e72d80e31179396e18b884f05be447407388168dcf1a743734e57881a17f240bc8930a5a205a70cc69d0ba1101620286071c320192720d119040d030634780c0805f02440174e299c52395a0d7c60b035d2a063068a8080630f8c0188068970b0b0c05d4a5f8c1a1a5a4f8c1f30e491cce309863889cb01341d0447b8a1612d220fc50b0ae50946316864a82c32e1462884fb1a0104c620f85b6806b02e4314400784a2001c3028681006a1a5c52f816104c204c20b0c60508fe192c3668d2d085104c6302800704a200d423f8e411cda0e4c01386050ca60b342bc864b021214142ba90e308b605840988e5b0c5a11d62c48eb686a30f6c79283511e7d04e609c84e10786137a1b2c13906190b765c58732806b09443028035072e39f201ac00704a227c452f82610c0a001c16e85a90b1619e433b8e6d04a23904013810906ca042430285a902c203bc739858b0cd619dc366860509ca10a423d80350aae11d2272d0ff21ca13926f8c1330619082e09b8df10cf6082a16ec00704a239043028e6d0726009c0848185000e094472086051cda0e4c013810901de0b74739c511029139c6605851d182d0b7600382511c8218147368393004e03cc07789f114be0b741054e5b8cda19bc07b4e418c0a0e6c7994a5f8c0a1a04165910b0d62194c2d4842302a527c612886811ce1094630280070d0227c40f9825093e3001c52f812b0c0a39b44f88e431b961a0434b82611c8139662c48bbe9c83142c27a4bbf8d3a3ada06ac0d5012d297e3408605000e27c45df829504c239b47218dcb004e044452f4bbf85962efa6e5c58b072a16a24f8c00713e22d6666686cc93e31a04302800713e239347208dcb16b11bbe3778bd90a562f9a727c25310f52d665ac86b104820002720c2cb1c8139362d885ab0b160e824f8c605000e1a04799804913e12e8e3968ba297ff2ffc2884e438c0a0e747994e41836e2efc3298e2b88fa18b2705c6790cd60c2a6fcc58d03ce074a6d0c1350691096e344825a9ab7050c1244ccd8c0a1c942c48b1903f220925ffc13702892efe03e8653016203641c74ba39e6a14942958c3c96331a742e64ae9893e05ba55ec3490346061a540c58d03d616aa003c0070c0a1a044f8cba313e1284674d8abd1ab527c63588189030e042414c921e93c70b9c7e849dd8d3e3d7a0aec7af02b9270e135828c9133226418c83150a4e270a44cc5270e1920f641e83191b4120f6573831713b51e9e3e687a70a561f265088b228f4f14ac5f0474f88be4302386c9dd15d11c1e7178b508a0f1614283470193c62bba37ec9df05c11be616f83d28de7094c13a46018c0213b427c8bc48ddf147c72146ed89361d3a375d2070de51ba61ca849d096d1b864f88ccc88eb19dc12a44338a4a288a203ca7d0a4a2a0a13bc2771e350e3e3589223030d072e33c81cb1ec50a660d1816e82a7061c0c48df9243d01ee1b6802680c7101c2c5836d0b5d003e18b89f4800f001c3028681071e1ac2003c153000e018c34086050d62487c33885af009206bc374400780c61a0430286b10e920d6c751923f0dde01ec023862f0dd602a41af8201012e0094318840b0dda00043708059053244d42048007031a1c04007843308e9054e3028153049d120e1a28f6482a7011c03187490c0a1a04358848301520d7c1008153004a15d487280008dd33a8c054809689071a0430286b10e921ba438284830acd1ba633a8fd10a2118c6010883d243d122633d82fc80c72e8c03143cf8a1612e2087c6770b5d018e0878119021e018c25b849f030a1d240c0816f03420512148c68105221a043998f6084bb02c458c425b8f5e39620a9c47f04bd043e12e80630c0a1a0412d8153008e043c53a86b084b7018c30285b104b6018c3028047040216342d443c388ae0f0a14ecbbf15b90a4616f863084bb009412d80190c0a018c2c585af0402044c33a819684b7018c36687490c0a1a04136809104ba1ac433885af080e09fc1408bff0dfa1bbc32786f30e1a0a4401a85fb0dda1be40e2829d2392096a1a8c3cf1e590aee3e48e4d19f1097604880630d9a1814340858b0b5e0a0412e83510d6219cc33482bb06fa2ffc327847d061a04dc1e343518122328a12ec6050d02097215dc8990809097633a86b080fb194c244864c80c72e8c02487490c0a1a04031872504ba021c0f5835100fa29d490b8395004e02ec0888a8084bb1eb4705407d84ba012430281710d020244043827f05020d441d091050ca6193453a86fd243e1bbc41e86f306d601f415d81bf0dc2476c14886f90dd21c1c375843d0f4d1b1634e86c4821f432c171810e9c431a745c5867c9c1748ec32949e193c22fca6eac3131405)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6419c80a10ffe200c3d987c70da21c5a0e3c40d0c71026e34e885c80ab24a402a869d0256026c4c285a310b9026e34a898d0256262c34481d50bce0d7c15282a90c761f4c49e90bf0da60ff202ac9290762261c0ea862f0c32015419c806d0ff226143ff860d03f2182c2d387c7131218944a7809b082616d202ac61912520d6415282bd11f2038c4c680550bb6246419182531311060e4948183042a241c47081c706bd0c862f3838909f216848648aae838f071c0fb898503aa0a94165898b01c6263415482a7130e179c53987d50f6616742bd8c94854f18643c482938aa629ca0e3c61303ee26140ea893d038e0a9c4c38695131a1a24095898b067e1adc19c8695131a071c3098321155e0d5c14987f08643139c27c84f312c225c408f81e0854f0ec40e3832b0f661f541d44215830624a447082a7042a262c02982cb06ce06dc329844f01760374124421592320b6c0ea88e1064226341548417130a079c0fc82150672014c17d8133004e162c6e585a912c20e4c6e342158d121adc3ff8753042a0bdc54984ab01f2139c1b4896103c225c220bc2a90d1207542f3841706721adc19f893c882f0754154893d07fb179c344833f0d6a1e3c4b8854112ed0cfe3ff880110061ecc3f686d10b421a941ef8638864319fc5c686a6854f1ab402a87ef13190156494832103aa0d0c1c182e7049a38144c58dcd130e18642ed819b12e206cc4c28055064506ce2ed875e80ab176c30c8819102a07cc47c82a7056206cc75c8369152e0b640cf843900a9082e85e84b28367206440a87d70fa61fb485f8ad50ff226cc2738531033e082c19f897124a2150c0d9432383aa18ec3ea87b30e821e244c281f304ea23e20c1c92911c20c8c4c68183130a04ac4c585e707fa0a9415e818b120e23e44c584170faa0aa431d441783ba1ecc28d898887fb0d7c49443b18256262a1b4c4f31279034621c819f01a10d9e1a2835683072384191898d00a6034c4c582a9030639b42d585b10cf216242c5913b130e189448385db204e0bd47c6804d004e03a418643638ed6200a191c323130a060c35343238646399c4c543238d2a261c2e9861906460a9415e863b11f21f543d9878903ba062c48343238d2a261c19188031b6e1fe2191c6190ba615f43b1876b0da2166c39b8639079624f2154c61713110a6e0fb818a842b17cc49e41c78bae17b44c386951319034e1658f39225901b63fc91d50f11016e31785b30c4a161410b86170d120c64367881701423b440cf806d0c761f543eb87dd0f8e1dfc07285b50bfe16f42df843f0536016c25f822701a6094c19f876f24a246dc0d983b106c611bc8569093227a3d02069c29b033e071c3f08519097e0d9c02d843f0abe151c3d287a30e6a1cf48db879103661c841d883fd08de14bc20b81b901a501b634486170b0a1b3c0508ed1033e205c18c82ad055208842df87bf0efe1f1c3eb85b50bfe3ae421f8563038e01b425e83690a32151c3d18791081e0ff20e3c323038e085491448178b0a185c34483ff0d4a08847a248138c2e1a241ad83390142200c36883a88fef013c03d43b1887a0d9c1d8472980be01743fb47178c72395c30f45b980be16e2262c809102613143cc809500a61c5c394885909ce110440b472980be1ca240bc061244e20043f685cd10a24484423471780be1c5c2dcc5b904c11c5e02988170e2e04642948822902f0c5c29d84e700c2017c17d84410672489c09888010fda173440b8831224220aa418c8c510660b2c6ad481789ce17cc4154813898a1e6402f805d028a1a842888053023214a4409480980be01740a245b985ce0c3204ac09509ce1e6204ac095098b038c029851d116109a60718876812b0254262826900a61a7c433853b10f1131618a826900a61a7c2dc884a84d3025402f8269062a1a7417d885110b20ce409885e1108d09a602f869d05f621bc43c833902621784432409590121a7c2628269012a014c40b884f062e20c2427c8b31116126434e88cd17664482418c0530d3a1f9419c81311056178428e88ac90570174441882d152e09241658886902f147444f480980a6025434f84f109f621fa3fbc11902891f9602f82fa898b1a7c262471780a61b8e292889c84d3014c34f884b016e02d42ac88590a761b8c030903500ba3cbc02f834b003a089c41587c505f641441a188f504d11b8e029869f1096216429d80b7016a156404a84f100be01743718f0d0e2e04c4394c33905f51b8e371869d10a11c5e1ee88468dc716ec3f24095812a038c42b45b98a7621622b5c3d1211d13162628052812b1a7c04a44c5914e14ec29b889e812b02dc05a855900a6038c46888a5111202541d7869d1191025629d834b00c2017c02e8faf1e5e40d411382fb063a0ce41a18759244e218c8c28e010ffe1ca42b087650129130602985251091014e02988a10d3e130433d89b88983014c450806100be1384280889285271b442b5405380a622dc03084411631014e149805f05f60ce472d883100ba091c0ea805301c622f426288b50afa17542ce87b10ec622fc85f87f1223e13046df44c581c6396c41881f70fee213a220c05f068319e4335830c8527017c17d833900ba396c418824900a612ec07188bd016e02d416588bf0ab222ec2d980b700c218bc30c8a970c561304261909e80a7) (ReplayFast.packedGroup 6 0x36bc6da86151b65218e2278862887310e417145bf8b0a18742df49618326064409849318b2209aa48dc61713d6187a17bc2db05ed0a4616f82909233038c55a465b83ba1ecc3a9865b0b3908a619d9226843708a410d47858bd2179c64f44658f0a11945064917800a0f0248ac021004a33bc09783a488cb11943c2838513f91e163c28464919b094c77b40c59ee642a484880c51e7d03b60768ba889bb15342bb844b09b917fe09b869f1199136e27983af1c12448217fc11f096a19ec24e849f1fca0bfa193c5ff09b60c9a37dc2df042a1bea0b4c0eb02d1241e00283c491fb28142f78c8a8f430c545af44df8d36448c3c7813713c619ec26f84e11926115c8fc473d8e7a2ce2115ca111b3108a6114822a820304043d088fd0bda17846cd48fd8f4223f46d2421b8456089c10d8f0491fb16543d08b9e8667224c2f68e7e846f0ccc2ce421f81fa16b210ec21f208a409c10e8f40843f087c7888237201103be1a18dcf01de0c2a47ac49b093a2efa468c13505ce246a464c609058a194a459c399096d10e621c818a82370b7c08d82fe8d0f1a3434586890d0e22cc6ae8d311ade23245a981370a0a0c5c51c88cda18a13847e883bd171601c40a648c98d121a341b48d30918b163c1de85c68297012c020814a917f183c14748bd8a5a24ea45dc52b197522de695853b1aa90fde17383f6916b19b433d830a8acb1a042b245c3875e170a456c6090c1e122a454cb6b0bb62dc2453c49b05b9078628081e0914b18542ee8638914318342d7489f82120e0244ec2bd06bd224e2f685a0902f39bc0294761902e14b43b047c3804e42f476747819c62395235ac60f0f85109e50886b4883b19e433583088807107412f80190805040621381010f02326a444c4f109ee2f92440c061017521fe06f920090ef072413d826490d70a9412248638c8e123a0e7c1cf04d521760d5855a90b7017406d80ba88ef001438a43f588ee0fd2043c0870311202e4058b68898f04ec34f84de874f385c4e64331809e0e9a11fc0bf098d08f60268124846b010c03a423186da0e92115c22b200e08fc77e422b846608d47874225866e068c198421f843e08ac78341678a4a14a446e40f381e6059a10cc219046208f41128219046208f47804859937e39144f34231843208c411b821f1e1108961128efc90af1a447a9485187ae0f2c793484f874a0db42164199833209ca425c52d0a5e329a423c49b1cd1211631487829077047c88c48338cde19e42e3474587ba1d120bac1751eed05e67a68fbb02f23dea11ec22b047a08dc801462d8c5a1932069c60501a51ef631485ca8ca319bc3de42d18ca20b4432548318b9a19e4184412f8c1604ba415c60b0b5120a62f6868d1031145647e89310a2a235a411cbe90a52248a407c86b0a52203a40cce7f0c3d150e2f68542902f37dc4b548158a5214944b147fd8ffa148c28f89148ffb245c2968b928ad315a45ce8529122d15a6291851d12310fce4c185291ab901de218842d06fe0fcc03b455f8abe15a488347ef9cf614a42918c068fdb04641c047dd8c1a0e7441441eb8b1a07ac0d747c192fa26242918d568f7f1a0452f47a58a3e34ba3d1c52516651dbe480852b12051d862948d048ebf2bac28f8aee8e8305ec8be473d968211b45814735a1921e22390cb3b0bda2c0a38bc9cb16aa076453346f9936e2b0c0eb8a3a8da721142cd46c39be600da02ac055131d198633086670619108e58083151785032e21186c28107452c0414031819600c2367c03d029d18f609b81488c37147c63945b5989a179c62945b38e92053a2d1cfad0141071e30a81c70b6916661298f868ac7005c3fe43118c1a16aa16ec397096508be16e8026844717741884219844608647824223845e088c10e900e845f401c117902c8aa7126c2a3c69f026e1382274c69119ea1ae206ac4950d22489c29d84e919e900f601e80d482b3126c0ac45439bce13e473f453d8a6a13f402684b28a3318344f844bf88fe10a2255c66d0ec1123622583c688a306a42ad44478be23692034c02b00d110fe00a802307450dce06d835e865311441b9832888730b7c02582fc836f18140db440d9a22142c6c243fd8c3614f435a43b1826e05321d4c40d154a0ff41d8840d154a0ea454685ed0bc22a7c55086050d9a16245df8dcb19990ec620683b115490ea634f83a913621034552883b151a17b42f085f3153e2a845518f3903f2105e1b88b8b1fa1104e0278208875310341d4440f8c461722206c6ab081a143454d440d8d5614942878a9c85c70b8c013810b05f90ff655185f315190ec64d885e315421a744d886a707532a942fc8a8c86e3163c1de85cc86d30b7c7e843598c0a07dc73690d50b560bfc1b8804d0216009a19fc48d0d710aa633d866f09bd085634286f883071864195806d0f660ce43ea859880ab2384494818300aa0854095898b130e18641af82a5057a23e419f894f0c1626144c485d305521f0219fc989130e0d7c1528619067e28fc223433f8ffe200c3e386d10b6a103c31e4323823e0c0210ac8e1125204ac10a809b8b12026a10ac8e11252060c02a8695131a262c4c285e70d12262430b82150c1e23e415487d50ffe29cc0d880a085531ecc3e3851b1f2a077412989070e26246210ac98b1312185c4c689850bce1a244a78611057a)) (q (ReplayFast.packedGroup 6 0x86a100c5010e9506f6141880f05a9015e009801d040229d4009801d00ae1bfa0dcc05f0cc1027e0de809f0371203e2398204901b43242e7466f8c2a3d3a2dcc495095d09a6306912684c3024445f421180c2017c86282108227017c02e81170289025604a811304d21e64130866f223a44442dc466f8e261b9c2738319223a4444403866f1021201e40388970a5a2072403d1210fd61ecc403880d0a5a20ba403c1d503ee3db444a852d103519be296887c8b732084260c52d113509a63cc806104d216e42628553098116e628588490a3e2132134c09502260c54134850b1136147c45842698226025418a8061098a154c3c04113816a017c17d90c5088238e41a440958b72025434e886e812b09a404a866f0226203a134c05f00ba09a4403886684d3219413485e100be13cc17d887906722a4c30e88728bcb185431c45d98afa174c2cd456b8ad617646ce85f1192117662f285d9191115ae5018a4b0bae29421eac3d51e7a15ac84d4727870e0cca1eac72707aa3cc239dc60b072e1cea38bc9c106322b9a37cc5050aed05d637c871682e705cc0ba417d8dee284452b83151d8905e66428da3183236c20b9c17902fa05cc7a44a579de22bac5a34a49868a0d6a3c5c6830ace3b822fbc7470de5111e2238b150f16321c2fc8a48888f17dc64d844714ad17de2fb878b0bd6280a5c6cd95156e340a5bac3a50742182c3924b738a4a3e025b8cd550a3e33fa5b5cd950a3a35da5b1cc790a3a31b25a6cb4d15ce276c18b8bd2969b2d3418a8dd4969b2c4418c89c0967f09742bb465da18605a2117c69f09c21974339867b045d2b6e18b8a2485670aac1598ada963f2c7c4b449dda17a12da117c9dd045d2cbe3468fc686f310e41bc8214963f1ed42978caa963724cc48847c98f922f824f7c4ed09ee28924ddca5713760abc4f74b0d8a4e14bc02a4af795ee2f42327c4850c9d2bde64d8195862a2c3a0c6c1951f3206347c84195832a063c7df492991aa363a197c92912ae14a466440f383460cbc0794aeb96be150459c4ae38a6e14cc6334a47a12641342fd908a833b291c86f4193832606747cb4ad583b2076c5384acd8a5e14ac49b4ac39b8a14b47074aa5959e2b6c56e806d15a5123e06f848e92fb26244be4aa388fe194c21680d7056b10b415a84289267323449945d1922e17420d7c2dd0cee06ba32fc4ef093214cc32f4aa18a4631a254fc49b03c214042a98847153b0dac2594a9b83e60b04712828701960a3a263c54f098d299e2f785f91795279e4f385ed13b5297e5e385ed1811291e1e1865c89c7078c0f88026847b441411e40bf817e138a51fc5e9134924a6293852f13151176623845c9047208c2968525125128e65ee8b1a93e3292c612831316cd1c3638689eb862a36e24f2cd8b1b2238f46cc49d9862a306a40fcc23103e2d924e8cbcb16120c5464449bd867645f24d8cc35132925de24c8541099124be303864a921b14041e28eb5120f19e433785c8918b14bc4bb48a98d1a1a246984851942235ea423c10d1cd516fe34785be81df0bac07743d587aa2142388c683108d00b62ca802c887b10f438844d98cca1362431c0df10c51a1e2ae868690bf09f4773469b8d36231225fc607097d01a605f80688aa714042a943718d360dc20aec6a102b914f624d853c81b306848a740cb81b2032a376c6830dd903c617580f090ab03ac4f2469785e226f20aec68902b9059634f81648d2b0ba474f45558bda291a29ac36b06ea12da26fcc5918ea14ec63440818e1e020421644d98cd619e4338890689770a9422f864088b71a5c14a433585920d7a128c49310be22d20adc15b13b106a62c482b70b8d056e0d48b7304a2056c59f425196ea06a45b9869509762c34486825116e218945b583ad0c3217741d790a0835306a419a8b2e865b0cb41ad41a98a16243422d814d03520ec4912890c88b7116c08e850b09b243442bc44d989b2116c09e850b121a14c4128885500e6386c26f82fb0af224bc24544df961a2dd442a8af70a6a13cc59f869f0936138426f8555096514d6098834f1ff5136628591871219116e2858b75121a14c41288b710a6a12d40a48b3f0352156c26c845b1d2a2dac454861913620b624dfc119029d140e28186a4819f142c06749b98e1e110a4dbc3cb137d24364869221167d243663d8b1f10aa243457b857506b624be1a28480921b2dd41288b990d220d845b9892f0fd242fc4868541169924365ba890d0d7124be5ba869104a22dc458684f3155d24365ba8b7106720cec5718dcd1d962daa34bc60f0d2d20c60d1816a84a309446b8479f878a4272128c2511bdd1356341815e84a3094423f8b1f09aa1a0c4db879f035624ba3cfc79f0b2609423cfc2510ade126c067825108fe2432128c9b70c961e7c5b989b70a622154309845b0af2139c5ba86890e3e20043be82511372153c0d58b4d167e126426483ab0d3a20c24dcc6531372438a4e5c50b0af126e688682cd0fbd1e7e0ad8695167e1aac2848b2f092a2c342b784e7136e14c45b58693075e446c3cf876b0c962dac586856f136e184c4df89b916c526fe2be85d70b7926e672f845b04a126de3038d70936313cc586498d9f3a2b3245cc1dd065514e62ce853905ed1f7e45c87df13a20c6457b4989931236b430e8db09313185c30c8daa92fb) (ReplayFast.packedGroup 6 0x512089c535016a103c2da84e90e42044c27384ed08ba1c7a089c0b5081e13a429a87210d660eac57780b50a6a103c27486b302261c8229ac0b5081e16d418a853509ce11743004535816a103c18a86510a6a0eac52f445d8d3a245422e440f8596092412280410d3a24541b380730e9a103c05d45e78b92172c2c788ee8b6b179c27486b30e421e343b38dbd0b691e3658385ed16a91d9e278811387561a845a485ed02251c7e58085ed16551ace58985ed16d119465fd85ed1789179e35083150f1a14d42da85ed178a0eac5e345b58d421e345fd83ab1811040e08c81028a6b2f542f68c2689d31a7448a84e8883b14b46fa40b58d42040405a841d1fa21e3c4838651068a0efc1e480ba816b107405a85e70bda1a841b48af6883b1a8420e810089d31a1416f811b06120c343a6813511350eae24c869d09d2150433c83aa883b107405a85e70bda21f222ec81d08f612cc08e874d177e0dac58c441d88ba02d42f686a10fc6107471a80b50bce17b407a8ab10b69117605a86a10d66447429a845c8d6702d42f389b08a6b303405a441d915a02d42f385ed18fa1a843b3841d0a5226c220ecc7d18c61074629881d0d3a245408c8e8b031201243a68bbf0a6a17322ffc9d916b513263598c00883b125429d84f10d3a0eac33c841d061a0ce409380d487571a2434e8b190b920eac30984c9100a1c7a05ac6a1020202d444b86a1088e14142ff48738e9a2c6205ac873016a26542918d62926f0b241ab48738be602d443946fb8d3a2454342811b0df513a62a0849906120c3419c812709d124d6296851f12f124561758df0816b02d445649139842447443740b58d42111c05a8da71a821a3488e8b65122638d41ad835f17560ce41a282c905b602ec6b184990a820cfc2bd8bbf07762c62489c0b5223a22fe51a8b64816b17cc44b80b5189a207406740b58be602d244bc8bf112d23fe2928d0c917f22fc7d548f58a4a342245fc5f30a3a31aa45ec5270a4a3292061c6f3018621ea41bc837167522c66ec8908915b1a84080489ba2b22c640028bbe823707d408d489798ee17cc6c04895902a14b44c24891984221be18a8b6090cb11fc13086b51c7e1c72408c9430a5a3142407cb010a3e2c1204ac09510de24ea260c4c1101d1f3e11281688c37186c4a344c5960e14a447f447388e614b4262447388e624da17fc50b05fd1e1630389128ee313f4055476989be14dc2a08c5a8ba70e04432432d8ba63132100c32d0ae506e60dc82008ecf322c3c28c9c8c6b061406c81488c3714b462a4603902224da0a3c189030a1d2406c81468b3f186c62a44158afe1d9c3b487790c6a1dc42cf87cf082a180a446c1190312061401e8434911714a449f48878a52251a441c529123d21fe2f18c8290fb148c6384879859202ea439c93f0a4631aa089c11318e521be290893490cf219c29785291879219e49e85271269219625a84b9093a0e8c426c0490311212608c850b031215e43d684b8908f148463644bb89761c72081c1030e5120e628e8c72905f14d4328482d9dda2c1a410cc7909e2317a40ec67711e9174633b867b0ba1206e0d1818481eb033c08c850b0ae603d40c248178bde17544ff4811928e13b449c480f959a30e2009c01313b908be009822e86f3004c1bc480980262a7a271c01309c5201e00988468873004c21c432d80260cb23fbc0131bd10bfe00982fe843f004c10f45ff802617fa3f2c013122903b600980ec8e9b004c3a644178026105a37dc0130df51f0e009919487eb004c1fa479980261fda3a5c01310fd1ca600987c28dff004c71040fd802603f2105c01304151bc60098b8486b3004c1ac42e380260b8a376c0130dd901ee009807a8523004c14844f5802613d2240c01309011b9e0098b8a8dc7004c6f6412f802604ba042c013010906fe00981be814b004c05246618026432a05dc0130175009e00980268bef004c85e4195832a2f422e9c52d127d13162948c4a898314b4295893480bb447402e44738a5a149449e4441895a196a007c00f16010e364fd8b06814f029c5e042238d0a0b7c48b4211867245f2100c9370a4631220e1c05d179506f633f90c68373147c45e40af815e146a0c1c60f01220a32089c315160902de18a8b0a816b147c63540af8bee1eea053c31515fd025629785231875018606b82d680bf31541c68c8880bb0c545844057862a056a029c391096500762e981828027038c009401b8b0a088a009c05f00ba053402b805310720174123801303ee1a0453a801b0e52226c29586611121006e02b805310720174123801303ee205c00d88088027014c0de809500ae20e415e805d048e004c00e82090226208402f805d028a047c26040538f32139c0298095022606f402b911903161b9c3f2811f0672201c416888b11060b2c54b888680a702dc05a80a700a614142ad857480a7080402984e714ea018428887e5088206e41088339163214c435886e3026202bc0de8057012a29d416584730aaa20b2057c6e3026213143058100814f06f404a8a75016e02bc02e8013003a070c16582bd048e122c10486f1014d070e0de8a75016e02bc0dc86b1038622b416a44c58a4e1494446420184021312330c6f10d6106f61af809480af017411d821714ea02bc02e8013003a015c0cb81bd0435015e10b805d00ae))) (q (q (ReplayFast.packedGroup 6 0xdac2888ba288b3017434e825508e910162c4839d07550dbe02e8f4300ca0954227836b1089095602e8f430d3a0194202836f06d606a412a444f87822112202c05d03363d0c35785890d02231c2028b750dce1bb2202c05d1e86010c1ce819b026e017430586511b91066e02e819b0b121a7464a84590dbd066e02e87250b1216a40328405033613521d0d13f1d6d066e0cd86290d35066e02786e70742066c3db8158880b01742c485a90d3a0e4c75b805d0b1216a4392804f07261b9c09b8dfa860f13ec5c642c79fa23ada03ec05d00ca01f2065c44b089e1e0a03ec589192a0f24743406580fa032c4e580648197017403e8065019618146e58e431cda0b162fb828b900e11ea0b2c5230a5e32ea065c07d08fe1a8402e800700ca032c43f81650a5e27cc2f18c3e82cb23642f18940819711f424286051b961a742c480bb1d6e126c27e84c680cb1a8402e80070c0a032c54d805d00fa1a8400380cb00ca1f8c0b240658d3a1b342c48b590726019475b40cb8d420174003807d080a0b14437805d0c0a084c54086810d9a16241838d7904d60b1c14380cb05150b1e02e86cd06d61e0c16386470bde06fc2ba45efa43e1592162c68109d21e142f782c515fa057a2f7c785058a11fc27486810d9a3ce4311839302be215490f44058d420174003807d080a17bc437487f8bf21784472852f141d21be26085f90bc2212c4724709890a11f409645ef80ba01f435080070fc6101634e86cd065a3ce42c48605060e13a43c28aa30c464524202416589821ed42f08e6080cb3ce430281650ca6452434f85890bde0c1c0328aa282cb162434f85ef0c0a11fc2428213060e02ec1de81648dfb1a8437e4347826a0d1c17d435982122ee217fc88917f213b45f441398d3e04e203ec05d10de1a84003886705fe21fc02e886f00fa1a8400383590bc21c24445c31508a91c264968529182d0d6616f8358860f181438483070b5501f630282cb066a01f2258c4b10cf921fe02e86a1000e0bfc43788670bf217845198521141d21f634080fd07ea1c22437c05d0c0a1a84003873b1c510e7e1cf8a7a887307b421c473b9b960e5c39d85a90b1a201a2eac501114d06762c5819c85ff017430286cd1e720bfc43784d58b121a742ea84d490df017436683930d3a162475b82ff85fe017242ac6050d5a10241a48287085a0a0491845d59b963ada26ac04f0d3a105e1d0832d86d61b7a17fc6cd1e72013c05ac69d082d0266672851f1a5101762ea832d00ba135405a809905fe2154350886f0bc227422f6c6830232142c07a84b90af2392c3d681888bab026405a84d500ba0cb42f685d505fe02de05b8bcc90bb14ac4a946eb862a2cb2196c6eb065a217488e887c90bb0cb404c80b50dd6244a196c6eb10ba1784196487d8bc202d40e1485d81321bac4c8852d1a11215661085e117951bae2f680990baa2154375911d161521562f680990baa313c29689408fc713a43038d2d15451bae2f68099016a175418a8bcc80af015c614405d8fc6217442a86eb0bc21f8c02e86eb0bc21f8c445485d8dd6178463b48558dd617843f180b517951bae3f18099016a1bac41d88908dd71f8c04c86ea902f0c5459e47e3813217542f68c790bda175404c80b5179a0c54585911d0a52250238bccf10a46258a00ac015012d1bae47a8d7c816b02d409584d48dc714ac67e464396aa0c5c51d4555944e0c5c59d44d58132044e2aa88170aaa21fc4fe40e78292053401f90d0813302d407380990226191c1af411381ce190c1a280b50dc6026422585ca813302d4073869d0c860d143718623013215e42ba85050bcd02660738643016a0d1437186230c96181c05983430132232408986a109aa01142e583bf0a220364359c149029a045403a44d5816a039c32183450dc6188c32586070686372404cc9cb01ce292404c4173828a08d425b4099816a039c089869d0c861b8c311921709aa026408e810d02d71d342e440998dc620ec04c8189030a1d2442a8298813302cc46480991192080c0b581730a4e1474294894c8c870d6c07345ef8c460efc2e345b58a4a14ac505445d936a27220bac0010dd505ce0ba817311c217bc4c243ab8d0617dc37f4353949a0c5c5b442d1942a13c450c4223868e02ea073c6b305be039c089871705a20d4c35983ab016a1a743118223163216443f143ab82261c5c168835307561aca1a9c55106a50eae16f86850d3a172c2e480050b2210e21a9c6a10a220eac2da8ede85a30b4438b86b306a602d431182df0d3a217418443538d660b7c342869d016a0d4c08f850b08f60c0425c8ce70ce6127c2b183f486a7044c359845d05a202d40898def0aea0c6413986430c8e11940cb8e4906a63a62168c717016a044c34e82d08fc7163c21c478d8ece12d42598391100d1d9e24e85f7100e0e6425c47218b2219dc2c788070969199634e8eb71632127454e45b58b6a1da42fc85ed185628ea1d5c3ab0cca17bc38fcc5d09da3132332c9f709da27d2168c5cb120e172433886650b1e245c38a80b305a11c5e1b486b28b6b23f42fc85b48d67044c22e8319062a1c5c2f689cc8ca304540a245b58bda293229ac52f0a42257a274c6071bd5103e29e840e88bb299c4f343ab8bf217b427c8a1a82270eac089440f874602aa1d5c69d026e105c03882470096) (ReplayFast.packedGroup 6 0x2c02301c6a112ba13cc301489599d213cc629488989f613cc69a471f9202148448244f789ee2c942788b28889f113c38f487f95be1494570486f921e148c5a7485d8a3e249a0f5c1eb0ece0b7242cc0e70af12156495852d17d51f3e2bf86d2866f1f3c19b46618496198409746278312022c1c080cf0a16189c25c484b83aa12ea090c9710a46349a088c121022203f238ec71d00f61ad2423ce4510b2076452e44bb89760982421c605154613a41258e1081a3185c1ff88431da2034431c48299952149c68045e588da17923f2c46d19851b762fb82630db91b8e371894c8f0f18544db88a4833b16240ce456b8a1626fa089c1130ad51be63488976825f092c09746c38b223252357c47f1fa9179e2a786f88497162c12545e3893a3b3a2f0c6af21ee0a3226dc5e109b5144e00b87e488ef13cc414405b8bc6016a00dc69300350de60c18dd7005d0c362918b16834f14945f7400382520a6c001812b034d06861c483871711000e001869d05be44747e8830d223220ec09f81a10af215cc15c85e6860f1a84183400380ba1a7416f8309061a0ce488e8fd10236069c0c591191c6a20ec36181e5027e04f4133865d0e0a0de423b88430262000c29885130ae61e1a23bc68510761c1405181d5108a17e419a8093085611dc1a8465d80ba20c440a41a785be1a74184830d034e197438983488cbb44640f282df0d3a0c2418681a722b2447437d865d1d220d22422c05d1932322c5978c66902b205463384ed18ad20c640986a8902b13cc27c8cec8fc73edc6c943f387e61474291898e8f07147429489788913047c244847a8edf417c3e290428e8b0cec421473b9f0633f2398cd1f0a5a268a2dac5b51432149c503472596ae1494596471184c6074a376c52319411b8e28e894e8c6718cc425885c8dbf1dbc2968de28d371a6c70689668d3714b42978ca88947128c58f44f789ee13b459c4651948213c451541a1834225a42948d0283431494296898a81d3053c074814c830306840c0814486ef0ddc3284537916e14dc4654665917a1b8c66146519bca258a319c84b12c9068e4ce852d1a3103ce40b8bfc815b03cc0d180ad05f918a660f852517e917e62fc896d0a56256a2fcc52d0a5e32ba2facdc30a5a37721bbc52d1bbd0a461bb852d0521121640a889519f9059e2428167143117ce29085271aa917be3048a9a8bbf2a342908a908bb709742ba45d18e8a18cc79083e11e550786280849b00a6201c0f045a58a16339a26ac52d0a3e25fa258c5050401128e296852b12ad1216296852511c111d63338730889f13cc27c8ce4883b286c29688e2882f0c5c58444058d02169425842c7807a062215fcfa71551092e1c9882a84170afc039824a8397011c02581888373162436f836b1d6d04e620e8e03120503be33c830c80fb128c09c4065872a101202ec0ef00fa019402e829b01360b1c2ed8eda81df06e407785f30bb6072c02e820b072e0e5472c8c3f0be6176c423420b80ba019403e81cb01de176c2f981b9065a113c61f8527082e31e40fc81e70a16082a227c69d0b123b1c5df86df079200d41dd80ba865b182c39d41b98396019402e81a98196074207bc49f035103be032832d05e2072c02e80f70bc203bc1cb8c41037201942f081cb010a149c63e40ef80ca0cb417881cb00fa017420b81f903ce17dc74580ef037103de19680650396017407b82f103720e5c66980850a4e362207bc065065a072c03e805d082e07e40f385f71d162b44077c0ef0c16021419740ef882e079c0fc85f71b9616a437381a9100e19ac09980ef01ee20c470544178b5a19dc2c5858d100e12da0e5c1cb082e17cc2ed832d189d072e20b832d0bb617cc0e5441780ca0cb420b844f0bc20194558444f80ca147c6b544179a2a1784629432d80ca026c02e42c796da1784587425584aa340c2938caa84ab149475841ff86d608ba0e5c51f18d906e63508af70bc20cb20d4c1f903ce009a065c69f0dbe0efc3148ec680fb019412a805d00ca01f406581a90a16162433241a980ba09542c48159056e32520abc51f0a5632f2065c0cb223a055c2f981b882af032c88e81570bf206e20abc0cb223a0194474852d143d032e06585f90bea01945878317019502961ad8573014a15e2065c06504aa032c02e81cb0c1a44fc0328edd00fa06a41af82d50166037c0ab844e8397032c02e85890b52013c34e81cb1502105c027805d072607fa0e5c5890d3a44fc0e582c686ef281c29788dc852314ac46d40cb80ba1c943578589062201f403286811dba032c14881a9862a06a2148c35f06b60b5405983c901b61a7422c81450ba205da0d4c2910be627b2065c7250c163d0c34e84e506d61e0c0d483c90aea032c1bb44598a0a0ec203ec06500fa095221cc13d218902c605882d487430c5c5b6436f81be0b52196cad116d90b465208525143d095612a86a10bbe28042f18c8e84ab17e42f985e1149d08564f782d080fb01f402e85890c1a16a434e832d00ba162403e831103fa2a040ffc69d0337009c3738df080fb01740cd86af0c1601f412a81ed03fe447421c82150bee372212ac07d00ba09542c4869d07410a464ed85f517a1095602e819b00fa169c30586af0b120a4489f8ca30e22154c48680aa80fb01740cd860b00fa1a847a1836f016608d412a8459072a)) (q (ReplayFast.packedGroup 6 0x12056c0ad0d49013e3b4812d045a013a096c7951e3103269068adc809f1da447340398c221e4a018d091211a0fbc792400b809a0e92002c00b000a134401c40058316002c00e812b0009007617e835a800b0be4085804b00160d2c34280a906be0d6c00286ab029a007401886ab0ace15e4384856680630c1435582f10e0a00c408981ed10f9007618282cf009e10ec2e486710039013e18285670e0a0074311812c803b172c3618798800b002c1af8005009e1914696801c809f1a14005835f009e02a40cb8005009613a432585750c0a0edc0de80c8832f11fc32486b108920002002c00b01520d7c02782f900961a140d281bb0c4619140cb870f1d6a17140008004832f48140cb41bb8b96192c2ba860508ae081401283c0834b192432386b10b961c3c000404f81c6144201cc301007e04ac1b9401d8002065a005c037031606941b0803903aa07dc005804f003a000c43841798d52352c4208d1c809f267c2968d1a803b007429686ec8073013c005817900723aaa0bcc18b009e1aac00581fb02f218dc360869a80d30f141ea404f831601a402781bb037a002c1ad82fd0216198434d41bd9c660e920ddc069001607ec13981bb02f218dc36041bb80d207ec13986a70cd206f2034c00b0d0a06ec1af835b05fa0be403482d50166037c408805d0c6e0f541e3869d122d01a603481bb801621c428781a580163aaa0c6d0911e7e0d441f1848d215105961f18715215102b63f8876b02c9002e005803789a2062a005c18b006e002c05681fb03ee063401cc03906bd06360fd805d0d420d2c178856700633cfc880803081930f5426040ad801607ec01b86a10a220d7c0fb82d501be176a005c03700ba0bc400580ad0492032432e80e995662252064c217069621dc3b740ad801607bc0f281f5006e000c10b805d0c6e1a841a582f10a2215741af835b22920bf4880810b027e03a4139836d1ac2065c2108575056e243c754831b015a1d74391871b0db603241eb8611031903a619a8003042e03a20c9c90f148e0f4448340e98d4214441ad82fd027e017431b834b05e20d1431280e903260f72074c0e90635064e21582e3080202ea074c7230db61d7438d855d0ade1f0c48681930191002e01b81bb00160d7c03480399bc20b52005c1bb029e012c01b805d0d420d2c17885671e7e002c3ab8031a0be410c11387c4801700dc02e86a10ace3cfc074814f06960bc40f4800b06ae41d411c834304d61dba005c26d006e017435085671e7e012c17c86370d0a452413d8f7320be002c1d2827301460db41b5840b214608fc34e85fb0e5a00e4857400b8ace3dcc79f803121221b5c8a5800b034a42a42058486837700dc0ea805d09ce0d7c1ad833905fa012c034820505aa009406f81cd074a0f141ea861115262112034c35f00ba01a201bc037031503260dd890e818f288429688ea806f174401b835b09a20bf40858661158500de2e8834b0d0a09dc10b81f503ca07bc247833506be0d6c04983b505fa0be408580c7029a3aa41828577006e0ae4080897d1ffe3dd47a080c91fad0ae63de91410b1e0f22063c34b06b60bf42ae82f1042e0c7c3ae871b0ba204fc15c810112fa18947ff8fb91e82031c39742b986b60bf4085835f0f7a0ae4387837500021bea15cc5cb0572186a3ded0ed07821ef230dc2b70ae906ee05f81bb1ea1123e2e8876087931e642e643039e7e02fc7b9427789a20d7c1ad82fd009617442238069040a0b5401280b301be0e941e083d50c35073610282d5004a073405983c904ed01a631b83028063159c28890911ee63cfc018806921520f6c225848e86e70dcc03a4799800a43b448b436d8f320db40f683a491cf3c0c78385fb1dfd1da61198227201240042fd900489bf1da426f8ae319010c0e141819685fb0bf418181448f2b3c742fd8f128c231e5447345d186c238a20ddc0c703750f562e883d487bb18440cb404f809a013c18043d7817e0f5c1f783dd1ecd0f5e48383d71ee1243e79b8f170bf63d021e6c3db0799243685890610bf64292483d0a1212e17ec82949058c2e1242481c60b224d240630b86151a910df633c837c91cf239c64e4577856e0ae42bb48fd84a62aaa47ac52d0a3e2602474c52d132d119e2338cda803b344c685801d1a3d21c64d0852d1a391e4e3c98c988ddb264c4d1801d13310c1e55b830718a51a1e67b852312d1055e0ab887082cb025434388e902ca23bc3768e070a46256a477ccb10a46252a12fc47104be2cfa2f9c5f31976147466248e98a4214bc4c1896f1c0e25ea0b2c16512a52316293852111891bb66608c3b1c0e32ea29ac5350dda2522470c96d0a4633ea46ece1311e51c7e5fb852312490c3638f852f06191a1e34686870a4614844a548a7914e2f64291892091b7236c482851f1205236e2968523164d236646f851f11b9232e491852317cd17f63d987c70c3e3d742fe46278232189a38bc9350e2d23264c385231aa91bfe4708523145d0f4e1e9874d0dfd231e345868d17f90d361a6863a8c6b00b431a4829905214ac2928cc690bb14b442e484b86fe212a055c501015522f63508006916f2fc428f8c0e915b14ac1c38bc2914f14bc2908926914b22945eb852717d12296292852b17b51cee39d8f831f81226e6a985231309225e44b84f909e62c9244bcb0309da) (q (ReplayFast.packedGroup 6 0xdc0c5868107ca010c12a425999460fc401b818b00ba1a04350800700860c4435287f10da2055e21d815704b218641e641ff94f22cb2021ccef0a0a04dc1d88149008607fc2724461917a0fc222cc9c50a5627ac3774305914a0c544d6415788b2055c1a686ee84d309a490f881b0691097e88981190a1612e41ce818904be1834182444b822a213221dc8b7062a29b221ac9e9062e2bd2210c88b11a50fe685c831507cd0fc601b818b061b229c18a830c821f043c259424f8a02093a11fc23f0dc50dbe2308af8864b20d40ad43118d1a1a2c40b88c684ab1a8419241bb8bea0c5436f4161862e2972088c9c509da271a02dc677022212da01bc03709ce1a841af805b000e06ec0b0860d057a0b0c2d8823508421efc1ce839509ea008412a4161806e139c1af805b0d42001c0dd805d02a21a84183816110261d520ddc579037615ca127c49b02b2154c1e18095872a12ca02dc03700b6093c04a8a4908f1093e02d835f0a12135202dcdc9006e0d7c0c5805d049e1aa440a805b05960c42187c30f0af1016e01b818b049e2054354805d00b63ce4188c81301d1016e02d80370316139c1278a490af2164c2b9424f833a112411e85ac82a304643678ec88197032c27884fb18cd032e21d8c80806f00dc1af80cb02a2183415e82c30f7e16c411a824e84ab0fc4188424f823210d488a4151806e054406582951119019622a806482a300dc06586a1000e140c1af4015802a1af2065c0cb0c1a093a065c6a1006e001c0a8869d1e86032c0dc421d800e0dbc2ba811709fa07b61ad83450ab505463508037000e0d7c152818b00ba07b4164821d06b63aa41a280bb008a054412a854d0aea112c461829884ab0d6c19c8ea90d42001c0ae86a50fd61fc43b286d104b204c4549853105c615d4295845f07f219048be8b2083db1a8401b800706be0a9402e81ed043b095441483ff0dc107b61af86a1006e001c1b785750a6215e402e835b08d60ce4098821b043a14ac509403789ae0d7c79c82a500ba1a8401b81ed09ae0d7c284cf390a07107c4e581bb81be06ea0f6c4d71e720d7c152805d0d3607b425144fd826e11242828e370299135e1af80ad09aa0a9402e86a1006e062c1af80ad09aa0b2c1eb44d583a22924247414f97fe053a215c42b0b690eae35682630755134614883170dbd115617481d287af115418b83d6891f107c75289ca88f3126c280869f026e3d92235c143058d005e00b802119de087a22cc15704b22a5c1e6419d826e14140ce44498a0a18f204ac8c5012910ee2798d3c88570c5c4d6442189ce0ec42b3440f9b9e2a3c17d43f18c1a163407e808b13850fbe2948b5687db036c11a80750a16047425c409591de13cc04a43eb8a62446a1f4ce07133d0f9e76b84fb1df50f963008315112d087631282e3043a288a02dc6330bf20a44251805b0d350ace15989ba87c71a3428143df80060f2413d831903c90ace1598c3305660f7a1f0ca170a4a28ba1efc2ad15110f7618c87ee87b728ec29488e287b3147446f43d78dfe14742938a0887932364291852d142d0dce521852911d50c1623d86770b550bf63c1889a85bf1424355400381c6000a118c69304610b36240842c80074474001429b823e0ae2001c0030572000c2448e9684d733442938d8284af11a43f24231875e0bf2113ccd10a5e265a02fc26b00bd08961828da283cb089c2978521130104a62eb8d8a823738ec687400382520a6c00140ad8f6a14d2001c003107607940568607223a046c112809304620b341b940938126035c1b94225a23a38a2056c83b06d2447402e8dc9015a11e426084f90a46180a056c15d015a1a6a0f2c83b00060b7c88e83c90e26095c0f2822487930da4002805d0792447438b815d0316075430086a9102a03a42d1833b0ff90f463508566879320ec88e83c8879b398428f88ba87930f2412b871303ca0b7c11243c985be0014362800500ba1ff413d83a5065e1d1419d8a971ad2148c4cc43c78c323d3a197c8e10a5a0cba1dbc45f0bf90e9626a8686870b0e142968523154d0e16479851f11ed0df65bf852516f90dce36c864e844b3a440b4826504490db61bf85d886a31644388432f8a3e260a15accb50a5633aa118c47f086208c415a431f888a1234325430f837615ca182cbad04a62b3a180cd210a3e35da17ec57d0b7a0c3c2ce422b85c6149449488d504561f8a17ccd1d11fa2e52171c2e3119e23b2178c67b06f902ce059862a85c7348c4478d1e84ef13ac687426b84d609dc68742b991ea33e4291896a84f721744654277870a0e24668426b870e0e246564197a166065a11fc5230a5232da11cc8e91a1d08ae30c8d86844f25642918cbe840b128c319806d0bf107ee4be8a9483ef46b4120863683eb284411588510a66354201bc955065e25441ff883e800b00dc002401d88da15b2002c01d039a116400241ef89fa1dc41b5840e83db0ffc2fc41e99442149452141cd907638a20dec4470c6d06ee226848a822f02cc16a40318e5a209408b803107e20f941f58f22834b0d441ed83d9079905964cb85231ac9045e018811707ce0f7c79e41179e4e0fb48474005800a135c0b24005822e0012018c031034a0f841f18f3e834b3cec1f490a8832f326c621846b18fd0596002801d822e0072096d09106a2059479f40059076) (ReplayFast.packedGroup 6 0x189c27989c50d4a0e244064067814e015c0b8826d00ba165410b862707ca071c3078091070204540c3810909821fac3f887b30ed61b4414981d505fe0c3c1a3814300ce144c03d82cd02c6270a1a3c1152122144c03d83470599071e05380570b2a189c1f2805d09b613043f587b30b9e14d429581fe80af0c44053805d00ae271c41e84f30d4a1fac3d98379070e15f41d781c707ba14b44e243dd8a16014c3cf4387886a0c5418c89ce86f304940ea854280af0c3402b8454861f165c1c4809d03fe0c3c44242ff832a2b6405b861910d629ca149c1f105260e244494293813a22143c486eb08c107c60ca8789016d015e02b805183e2014202bc0a70a16014c1e2805d058a078c12282470c4a0a940d3837f050a0a4c27984770832015a149c3250c3e1ecc3ea84c9120229ca142c195016e00e414985d8834f12cc21c84b8814f029c0d38fd10cea199c86341a7814e069c8898ca284a33f442678246834f029c0e8830282b305642a984570f6e1e3a053c0a70dfa069c35080a705c2271c278805d06221a943f4879b217e1bdc913853b06720944745837f10321f7a0d3c0a7034d071e4578514834f0f741ec40a78622017435080a705fe071c14282c106f209840ea8fc702b60c540d387f486f3029c17f805d0d421654145c51104e6136c8484285838e029c02e846b0609071e18180a78996029c16084d2814f0464188805d07f21a943f587f10fd21ecc3e3876b0da20a2c2bf851b0c3e07541bf8379050a02dc0ca81c7014d0a161bf83870b2e12dc24986c905e6056c1428b208a871a943f587b306561c9c29a405180e2014229acbdf1639143e5f78319143914262a187de8a0714ac0a344f79f8e1f7a0e6c6890d1a301418c8a2c82cf44740e6413982ce0c5c09c44ed94aa056a263c505026e1e3c4f190c5098e0d22270d12509da138227ac55302b20efc2ab44ed877e02ea1a3c347026a2af417d44e580ba1e5c3d9800307ca139426d859b0c3e19640ad831505ea12bc5f744e58b42136e2728389070e370426d44e589ca0c544568bc089cb2bfc2958b0089b70e241c38bd687ef135408c85d3028237ec1fb911489af19d48ac8ec289ab046409a881b05f5021e08c808689a7000c1fc8119062201741458fc7103207541bf82431d1612e40a090c4851701741fc84c105161fa2260ce7710c10a2e260815a84bb142c029869d122a1a0c39084e30516134c35682e704ba1d9c33e44d3869204d46fd814d099f01c4373428b9d8612ac174828a89971fbc18a8e8c80a3023c08e839900a113063cd90bf062a0fe418886a1179e30c43fa83251852126e913853b075e0ce432b84ce8917000c186446b86220bfc35287eb0fe21ecc368846b0e4a122c19585cf0a4a07541bf84bb16b511ae3f587b30fd20c542358525182e2fe42be832b092a0bcc364446b8fe21b443f587b317da11ac5f8448b96622cb4235c32b1096173a230cbed03662f9222ac8db062a09ea181c823062a04e217fc2ff062a13da0e9c66d0cd612cc0e9837f09a5050e0a18380825b1cb409687ad06050ede30b80a1120a0edc3ff44519efa3d6a224c2531f1d0f061e0871508ae15d201ac0350e96299435a40098cd2002208ac1151b19085610a831709ed0db60128bb4808b0db42594015808a00540b7443b8e6a198a110c8db062e0f22060c22101810fbe1f7890a882b3de457844138c2617f21ecc6ff0a520f62201c4030a3a148c4c544039ab214a44bf43f187e2147429188f887e32ae429488f6879b158c20941258316049418642918bea0c6414841ef83de154a1e5cbcd15ce22e41cf430f9d720f2c39b42698afa1de43bf8b9106550496134812503160f5a176ca3d062e2d5a134c217024a0d2c586823e824b021409283cd062e0a420d0c4fd06bd049600b812b024a09a41bb812b024a09a41e6889d1d5201741ad83390342139c1af82c9061d068617685f9094613040ee86890b6e0c8419987eb070e06843b2865b0e822522134c9cb083e142c226826908a205321e6c18b0dbd0eae2be8d7e824b062c34f850508920ec41af803f0a06245409243518c3203aa176c8dd0a5623c2142c78709962c72134c0dd091509960f1835084bb164412e407d804601f212fc59108a9014e24e805282fb05f4170425d85da1c4212cc1dd0829095633f878a828f1c343e440eb8d1a136a032c2850087061c0c480eb053100de2948908802f062c01b8017033a146412a80650086051c1864255806e005c0ce818b0a3211620a3c1190a16051a10fc25d0f5501962c488a1072a1f7435683ab00c9067600b803703161a840ce81930e1a149c17088490619067601b80170326062c22c41939e72055e122824701b60b5a00bc3f1002e055c01b825f023239e41344157831600dc00b83f1109203be74183151dd1010e350889905c1005e00b8043006e062c1f28255033a16b2027c66b122a03f200bc0430dca00dc0c58305002e118402780ee824f38b418a86ee81df062c01b831100ba00dc35287f10da2062c0ab404f826e141489284dd091615e200bc461031600dc02189c50b5a005c33c8fd1138e125418286a107e2062c01b85ad0cd603bc099821f022a062401e86791fa2271c2c583c5024e0b4c3ef805d0c4a1bdc1f185310a8215d42018265009e064c4fc404384b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b443cd82f3082a002c02e80b714ae0bfc88d804a816f02dc26440c5801601743b187b30fe21f54352868d099202dc5fc851d17ed02de18a873d2176298a055c03f001601740ea802306221a943f587f10f661b442e780b700962a1c0ee8af480970c545ab8a6b1da62db2011c1190d3a008c1cc89150e52097c0168266807f00fc055911d009502ae01f80a2811f196404740a38dde049c18a8e52811f0c540ee82f5095e29f201fc00b0b2a00fc285808f00060c8c08f8e5d0971023e01f800b0b2a018409280610a160f3425984b90cf6127440381c90956431419b8da080c30464163856a807f20ec077402382323a2c25c90c50282062403082428017008c005818b0d0a017404780a3000a00fa051c15f0f0a0ed431b403f801601740c58369018a000c88e803f03aa02ac05140c580060732051cfc70a1e147c0518c6e8157000c30080a586320f22051c3210a5a267a047c00b000a002c88e803f00971a841ef403f80461224005402382ce002e005805d0b2a008c44e835f1d520d6c1a2803f0d3a012c052835f05860d6c30780850de212042ba8457037e114c67088330b8e3854221808f0ce2028a025c00b004622741ad834506be3aa42ca836d05060a0404280350d7a134201fc00b004622741ad834506be3aa402e8595007e012c052c1250c4e0194026c2730d7a1d2431b86b11d7e398c6e9823308c9012e0058023113a0d6c1a2833906be017405284fd0de21204273815d0aea1a9429884530fd604c422187b306fe187c276403f8016008c1ad834506720d7c754889d015216540ea836d05060a0404280350d7a081201ac481118210c2011c00b0046012c1af8ead006a01941ad4035801600fc0258023006a0d6c1af8ead068a1bc41df804d051a022c05a404d92622c62025c0350286002c011803f00ba1a842ca8041042a144421580458c1e0132020c6830fda3b2408c808b06be09f412f85f700261d2421f83a30c6e20bc1e94035804600fc0a1800b0d4216540178035016a0104025814e806b16540058143007e008c017836d0152085402282c3050202ac08a8207006a1b0a055c595005e05c4054805d0d420cc424382710a220312017c6831d92046488a808b050209fc720863106ce0e0c57486948047050c01f8023027200bc092807b81560e6405a402f8a0204dc0a580b48047050c09c803f0286002c054805d0d4216540aa81250c1e01ec0e3802f004604fc0478399185904fe34e86e70611008e34e86830046178c1c8849d1af205b409f8551035a0c2c378840107760bc2017c6830d6219cc0de802f0fb1071e307828f05121d2431b83570d061a741a189311df2073a03dc05300f5055601f859502860db403d84e7001602a402e822f080501ee34e81c6807f050c005803f00f608ec3c7834308560376048804280f700fc0a1800b0152017435085670a22055411d80dd00f6057435282c3039610ac3f486b3070242fc3cd813d0436086211dc03f028604e20aac6a1007e14442b3814304da01742ca836d118204e40b88045076a0a040c6853e80f70374152814300ba002c0ae803f042a1a943f886d10c82117c215818301220e0408a84bb0d6a061c084807b1492098c0b740dd828600fc130842a808b0d7c005403f83a21a0c0a1800b00ba00fc76487490c6e05541af403f8286002c054805d02ba0374152803f008a1a943f490bf0f36072c10c8317161e2d045bc8853169d086652c8a2b1402126c52041cb8742293a022c3e7062e194201fc15d007e1a943f886d114e6011430c861509d901161f78317051500fe0ae84e707ce032c01f8619054e15f453982f30faa1f843d984930089037606e8143024a183c147874904320f6206ec68300ba037414183b50c6e1ac206ec59502860db4005836701ba1fb41ae911503960d0c1d18ae91d1503760a1815d03aa01741eb860f04aa1a943f587b30b420dfc11d874904e20374218428b91ca14a451e423b84760f6212ac14307ce0c5c1ec422f8f821dd41f94163826e1a7c03e8f650942009a0a1c89d0015015e09b8fd1218a0aa42a383c307722202026cee31dc21ac201fc889104100be01f88b2801701742ca8057005e058c09b81430a0a20f412a89c509f20e2477090910292002c0268025077a08ba12ac53d0169058e01789c70d1a015c3508143107a058c12885091389094634e850b00a6071e3908eb682c720f4279868d0d4216540a3852b0e4e27140ea86270249050e01786a105c2277c01786a105c222643f684ca814f01cc05d81351bf644cc23a402f80ae1a7448a802f06e2138c128402f80ae1a7448a8595014e050c3138163022a1d3458c870f0f5200ba0b1c0a70286165431383e500ba130427287ea8287029c02b845504ba122a053c0570d3a245402e86a109960fe4053860f0122050c28882551dc6431a0a1c69d103a3a2c081808119e5029e35084cb07f2015c02e85950516019e34e8915103a046426a8e8b09ae158c03383f7048d019e34184e3105e0fd202bc0a700ae04dc2828859014e015c09b8505224a1374413854f0175015e05386a10622015c03381430bda2714284883c8287019c1c389c7014e015c304805d107a0c7c27983af213a142c22a4067814e015c16086090ca611f431640578622029c02e859500ae019c4e38387107a) (ReplayFast.packedGroup 6 0x2c06f8ebd1daa2b2a06fc00b01be0522093cd990a3a35ea06fc02d02ce444c081815503ea000c08c84b706fe037c09387ff13ca14745d08d7b182208a469741678956368486241559f421354255802d0691037e5bd815b16de30dc06f414980163a9c75040ad8c3e056a02ac0bb02dd008e5a58f47169d002e011800500460154005801f89ce0802005c02300aa1654005801f02aa01740b385b70fd60e1446d87b30cb60774385851b095a02b40bd82a5029205fc4b3417b80ba0d741b38339090205be860813082cf1654011801f00aa0554197415fa18a13820aac9cb083e00ec22681ec80ab007c02a80a587b20c5c746405580aa007c71440558b2a00ec011801f014a085c1a58155024201542798aa082ab14a428e84f112dd037e30e8bbc814b1654005803b003e008c0528e8d00ba16dc3f5834b01be0d0c6e78a8f116a049c1f840df80ba16dc3f587650f66085c1f8856903ba049c32d832b092619ec06f8055119205ec1088ec281bf01742db87e9217e14a428e814112dd02961f9801f8046002c02e801f014a02141af820106b613f42738339068a02ec2ba85310262055205dc0df017611f416a415582aa2cd45a289d716260e243468ad50665055618b8697140a288c516838902a9029600f80a509ce057c0b0831708a105861f0851d0a3e28620afc1190b663b22052c01f001601740af80a50b6e1fac15f84510f660c5c385865b07c212b46ff40a582be007c0528317086629120afc01f00160362076c85f06ad036608c81851d921d240a2829501b1007e011800b00ba007c076835f04020d6c19a8ea9054a139c19c83450d7a005403f84810aea14c4098815102922b0428f8aac829307740a441519c3a2cd20a4c279046e1d0c32a873881db007c011815109ce0f4434f8137011e0ec40a4807105f603b4241415182a21a2400f800b08a20afc02e81dd1f8e391a0a8ccb9003f002c01180850196139c00f40cb82a21e34010c0210295007e095808501961a2408c911300ba057c0b0814b004204cc00982fb06fe0ce440c8131003e2b1a0b0cec922260064038808d0896177c44684871c6a01a20afc085019601742db87eb2226052c099849f05f6049c19c8a570261053e764888d012e0d0c49b40cb8232444c742811502960084009837f131a032c0a7851d16be34f464081dd02ab1a34199414f91522d4c63a81dd0665052e08c818514920a540b741278f66196c6ed870a8047008c1b48126825b05844d741278046131c01185950076044609680b799c63942052cfb516bd023e1748fd0807700ec03dc07b03a100ee0f781588047008c01d911d04f600ec011911d0006029201dc83b0047008c01d89c70222017400589c50d1a1a943f587b3011e049c2d083891079023e005805d0d1a0c6435287eb0f66271441e83890a3e1174449403f862a07fc04e8a61078e221201dc03b004600fc0a5875f001601741f284c10fd61e5c3d9808f016e0e24220839e816f02dc02e83e5001629f40ee8fc717dd023e04785a0829701741f284c10fd60c540a7880f00ba0f9426087f10da21fac3d9814a829f181c23f84e90826056a0a5c315001601740a5862102b5052e18a8885013a29847a781438c2e056a01dc023007600fa096c31508a100ee350851107ca085c02e904300ba0f9426087eb0f661a84288800b060600b4133905f038a158439586f500760c5405b840706fa04b432d8253095a2fba01dc15b10fe094c28d861f0076077a0a0c05d244e14ec19c865707c504b635287eb0f662064385815a816f1a246dd408f811e166a011c023007e169405b4023825a271c3468023007e002c02e883d09e6050412883dd075e0e1a0a0c6a50fe21b4435082e1018a1fba096c2170016008c01f80b70a161e34128815703aa07240a0812d05de050c38f412d80a60f14188800b00ba1a94821905f0fd615843d98e0103e2168436a837f034e04b20a0c03f0a16075402983c50046017418a814b0822053c1bf8140829f12cc0d384ab034a0ce4585806d16250506005805d0b421ecc3ea8140829721bc21d890b0a462d2a0a1c4f3032a06cc5e64141862a056c208814109e62cf43378a6282830e7c1578284827f440c1a440b78996008e005805d0d42008c2f683f9016e271c346813f024e13da09fc5ed0d420b8418a83190a3a272205bc03f004617b41fc800b00ba085c08183110d4a1fac3d9813f016e0cac73840b787f20c4435287f10ed61fac3d986a1079602dc57a8aed063615f41d780eb0eb217041508e01038102de0ee8a870afa02da09fc3150bda0fe418886a50fd21e6c09f83150bda0fe41bf8e8b092620b40a1851d167205045ab4143966e2d2c0a0ca57223504fe35287eb0f66173c7498b56820704642f1869d103a2efc48a85910205008e08c800b00ba008c09f856b0e92062209fc9c7107a13cc34686a50fe21b442ca86a104060b8406281270aa205f481241278b2a211a062c3150632274c76989aa804700fc00580ab07f2002c01f80ab004502de0ee82f3150e29fc541865f076502ae08c850b0c69008e01f86830016017406280230b421674195837f0caa3a2c35287f10da202ac0f8804b1ce102ae33d90c51d8604d422d8348804700fc005805d03aa02ac011837f0b2e0c4474586a509261fac3f887e90fc2)) (q (ReplayFast.packedGroup 6 0x2e426383610042002c03c82650a5a2b1430784810142269443889a900ae25d434883b68143045438e40799a4a348462a85e919d61a44562860f01c100b6005802101720d84016801080af28fc4a3402d958a00b415c40118022015c05c8021001601b616083610b2a01b456240778a560ad466a8b23171e12543d7810680db219415c405780ee004405c83610006002c02b806d17a62c445c38c9f1922326c16d868f0afa09bc3ff87b30fc2129c2ec406d802201dc02b800b01720d8401083890a3e0c042128d6d18222e8406f826e80af02e41b08595020200840058bf31a4a345c6908c55172a0cec347861902d601b42488ceb03aa117c282820b0bce015a03bc01100ee1824160864d0492188c05340778d3a245405c84c700220084005807900ee03ec1b0852d0a56251c0508c4281f70d842f4852b0a5a336c4d280a18c1e024408a808110e501de00580210172004403c836100ee2f4c5c38c9f19360cec263836118ca327c348852b1886183c1db8c9680ef002c01080b9002201e41b084c7000601dc57d8b7716f62b945a1833b0d2214ac591860f076e056a03bc00b004202e4008807907120d84263869d0a5a02846a68d51056a352c4ba860f00ed0286295852d0712125427580fb0faa1ffc09486910312062c5dd8b83176e185c1a680a08317183c16d87cf0da630bc438857b0676024435b80811451062666c8b8f05b61f3a094c4eb092a0e246da89a919be36cc1c0879d01f204a43dc40fb8f661e5c2d082f5095d01e61b084c70b2a34946908d0700f2017c30783611a4a131c675869118aa17a468380e1876e347203ccceb0d2231542f48d1d0f960282008c0b906c20084001800b0eda002c01080b90022038407d8361098e01e40c48bd3170e327c6328c9110ae0b6c19d84950afa0cfc29585311bde310a0c4c5d702ab147c6b6407980f22e1c64f8c6519222a6442b82db092a077414f4079800601e45cd8d511232351c16d825b03ba15f414f84a90a7101e61c484950f5e01e45698a77020f15f416d86d281f70d846928d1718aa2aac5ca85d70d1e077416d829f098e0aea070c3610006131c07f8f4b01f6038415a852b19be0ea466c8107171d03fe27487850c461fdc09a82fb035637ba070c0fb01c20e245c38c9f18ca2a640838c9681c303ec28f8ba101f60b6c0708c031aa2246415a8d4b067613a42bf82530c260c9a070c2db092a038456e8ad70d221f3a070c2db03ba1c2c3d887bb217e1d1c07084e90f0a184c15282750de60a743488c610d6d03862958cdf01c2336207dcbf31a4a2aac5ca82f91a3a0cec16d857f064e21ec309825909d232b203cc51f02a9004605c83610006002c0088afb16ee29bc5bd8ae50676000c1b08b110bd22bec2638b430d22050c0bf4011801602e41b08021098e062c0088c6518062e6c55a85e903ba16646a540118016008405c818b06c2062421b800b004202e41b084250d22004454c8033192d004616d800b004202e41b08495084a1a442ae8003042e0e242f484eb0da614ac28f85810b0600441d9403383ba0b6c3a840118d2212540ee870b0f621ee43dd90bf23c21dcc3bb874700f212bc07f80fb00220cec15786b906aa09e42a2803280230c7443a801083170d84180418997e6348462a8aab172a17a40ee85991a3905fe2a48f4e812f0b2c001869d0152399c1248915012d05be0ee823082db0244040909c820f077408340b381c602ca0b5c3ab02d31dac3bf816790061f5c046411d89c6047203bc0911236117c03b414985ea16e209fc49507d504a63b984ae81031c3c040842e823b091412380710e9a05ac75b85cd10c60dac4dc410785b603863488750811b186404640dfa3aa176205cc0e3004202ce0058780811b0d343fc407381660b5a010c0210a160804010850b00e6339c0058021011a01ca055c135029902361b085ed03c901ce010800b00e602ac028850b00a61b9c3c6808f03c616541b0825d0c4a25f408083c5214242bc123803d08f6023409e81d31f72130c6a540ab8016008403983610b2a189c0f240738042002c06f85950156040c1b0850b01c2047402986e7021a000c080815703aa041c1248073027a069c17d837f0672168455287b123c204a405c8169027d04a619c862b044605b44be840902de3f5c28b90a6820f142c3c6808f043e0b5a081c50b0f1a023c12840df8016037c01040e188f602ac0ab90c5095604d4547847b0cf604fa06fc36103ca02ae0558060819b098c1c1409780e208243a68025177d023608e86e7243a091a01cc0390d7618ec64e4047832e36542338c9a807b078c36e81668043002c0108ebd1d2d00a6462823e804300843f681488043000c2ca80df1d9200a401087da8053046401485e301be3b2404686e70016085c1a5831d0eb6106c0958ea7222605c42ca855103ea052c07081331bf6040481280cd1f1500a606f8ec90052011c0a7402981be04640c28ec9007a0604005821706960c743ad841b02563a9c8898171094a165412182c9012e11c40148e8b15d215440fa8e35020240947c582f5020d037e06f800b02fe040c28e818882073af48898103025231fa0c4cebd222631cc2eb81031ad905fe75e800b1d4105f65d08b51089235ca0b7cba116a2393c6b9415597422d446978d6d05b60774349829e81bf) (q (ReplayFast.packedGroup 6 0x7629385250c5e026c071805b003a02b40378d190baa335a037c4fb00ba44843f8806f0da21792056c01d09f60174236815d0d4a1fc4368863900de1854056406f803a14746ba401d89f60174294851d08da16dc7a387f10da218e43208297003a2dcc2ea85f2803b1a2427d85b70fd242fc1fe87f30ef601bc29b8abb115604c400e82b10d95016e28e8d7b0a3a18bc04d805f1ada11b42ee86190c721f543a985270a3a1e047448cbf036a0e5c02d860b01f216bc2b881d505ee2e8202fc51d08da096c0fa805f1ad9031e2db87f10da22a5c30c83390fa218fa05ec053035e03dc16e40a1801602f406380a109ea3e0a063c0bd001607447c140bd81c6002c05e869d122a3e0c060c14b05f902f623680bd1a7e35146a184fb1e8d02f631781010a3a11b43d78d670a76441c30c8d5e81732cac1898bea816702e40b040b196aa388c60a40af80161cea056c51d1add017e30c820e806b0b6c19d83268067149c50640218c160e3a008c4850017004488e80e300160a6c010402b80ea086a010d1190023038c005802b16f600440198595006a017c3138b33004202c45888b33071227542f88b77024602bc3ea87b3015902be0a1863a804300ac00580e3162200d42ca803300be189c599838900222dec1af835b015213f419c8b7716861a44010815a80bf002c071802b122202f405780e300160044019802b00be24442d28088815f038c0058011006600ac5bd891113aa2ddc0608b6f0a5e2c8c08180bc80bf244404280bc806b002c0718011005627540198595040629bc0ec805f015e2bec15580350bda1db2057c00b01c600444ea8a6f03b22c442f8835f1d520a9457280af02b5017e00580e3002200ac4ea8a6f03b2165410180331222017c57d82ab0a5e2c8c01a85a5017900d6169803480bf002c071802b1222004401985950166017c05ec52d166502ce071802b001600cc00889d514de07642ca820300ee2ddc156852f006a2c8c27e84810bb60b5202fc5a503de017a058c503010718242f6809108fe045442786ae805700cc015801101c602c400580830bda02ca041c00b0022038c01580b10b2a00cc041862701671f3428f8e2e8163002c00880e3005624cc2918e2e811314bc0a340839c3e165410182d3056600d2020c52d0f9900d6223900e805700cc071801100161654754802b015202141af835b068a00d4223808300820a0435e408383b6288428f8a36806b00cc015835b068a038c005801106be02140548595088e020c020836d22920a0c01a8ac28083398c73290c70081020e0ed80c6805700cc754834b0aba038c008800b0b2a080c70f80b106be0d6c52480f5017615d401582cf037e24bc00a402b82e2111c08b82d51fb6010442d80bd0112027c2058f051eaa1c640158082816300cc00881a10022002c071803300be0ae203bc0b106cd017e28589cb01ce04d4247404180be09cc80a403381c6004400580410066037c4ea40338022038c0598ea901f6002c0718041002200cc88980ed03d217c4094403381c60104008859501c2002c00880e3008203ec08385f1019a011c03b800b01c604a45658ba71a76341434880331b2104a62928c54819b038c00880cc820f002c00880e3019a011c0f440fb8082002c00880e301da0dcc2f8888681db290c2f88c7e81c302a422340cd8b2a111a020c04101c6033400882e10016294a066c04101c60044059c2e1001602ca020c04101c6004400580e10f02011e05480d8808303b402380cd0016038c5ae87a316ba04642938381164500be0178040819b038c00580471ba102ce28e8e2e808f038c023801105c2002c07d801101c6011c17080ed01c204642938381028d011e07680e101663b2488a87ed0116011c2fb80cd020d011e08c80e30022002c2ca84b70ac6011c2438e411f120bd48104107a1862ba207dc9e10a4a1cfa076c0b30016038c00880ed13aa29bc0ec8b7716ba0ab42ca820316f6374488981191d922d0c0c2853b0e9240948078181022e1562076c0e30016165400882031c3e03b416982b3201d03b600880fb07060d0c08380ed1d91041e1a1840e81f70044070811914b63b22070c00b01c63a5a06fc5f11621037606e8ca2818317ac347861904d21f5c31d822d018102e605b831308a1029e19c865681430d1409d82fa80ff0bac1b240779b321494692405786b60cd41a28014805b1f543ff808c8043185c35b85e90f95004605c8011096204ac00580210172004402b8ea9113a0d84005821706960c743ae871b0eb61e44001802d0b2a04041a5855d0a5a147c295809f00ee29242408575075a3fb421e8ff708a621e41af40778b2a017c03b402d8b2a04046928d171a42315430c802c80af165403f809700ad01fe524869d026e14140af407986be045443c874d090215d415b82a280db227419a801480af2924754836100ae147c15c806d175e0c02036c89d00061af455f807f02f9015e1b08d2118aa17a400183611666227455581dd1d522e541af82a5015e3472016cd1716662aac0b78cea8023002c01080b9005a01b400880b90042131c005836100ae147c2ca8101084a35b41808c731a5e05ac60840578b2a04045f98d251a2e348462a816b19d5004600880b91b9a37f401680570c120b04384865280af0044173802d1b9a0ce434e891511a2) (ReplayFast.packedGroup 6 0xdc00e8013001631dc5838315012e2f22025c04b006e007400980e318fa2c1c18a8bc90136017c04781d101c1017e04d8c7918fa320402f84e70ace02f4065886680bf186402e84df05b1012e01b8013001631da01bc0370096017c00980e3000e0564239405f806e012c00980e300be001c262405f803a0c5407180370096017c00980071105012e0258037003a004c292809f0845012e02580370026026c056852503a2315a056c04b006e026c00e80130a4a02b40e88c52815b14940e880ad189d012e01b801d0026012a056c68900ba18642af80cc8097012c2928c570a4e02b4622404b813614745b18c5900ba13c429d82d90c3231c201dca69150900de00e801300162c2418a8bcb0256002c009801d16120c545e58c8b00ba321c2928c4d00763174278853b05b218640608c82803b004c0718c7f0026038c41c401381c6002c009801d006e012c05a8643000e02dc0ac8138816f007401b804b01ce004c05b80b481cf13cc56d83e6816f002c321802905da002c321802901ea017435287e90f3602dc18b8b5f1672214c5a340b78016190c01480f500ba1a943f4879b144a29144298a2e816b290418b8b5a8097012c0718013003a00dc2ff800b0fce001c181804b01c6007400580370fce004c07785fe8097039c0258097816a017e01480b68097012c01b800b01ce00746c2805d012e34cc6be84f30b6e1fa43cd805e81cf00dc00e80130016360404d8d89159201740738ead03a22e9418386630fd61f1c6c789290a0d039e6cb809b1b12017469c84f30cc61fa43cd88531ab103161b783150ff501be096831905c900de00e80c500de00dc07380e3000e029400e40e7801600ec29280d394360c5c59540c580de007427d805d0026034c2db87f10da2039c062836e81cf0074009806f006e01dc23c80f681a7296418b8b7880df01bc07380e3000e034c265801c81d7092c01340d380de00dc07380b581a602d405b40e780de026c01b801303a23c52037c037003a01bc29280e6815f302418a8b4880df04ac01b8013001600ec47f4037803a03ac01b80e3000e01bc0524037815e002c037801d006e03e61d38319062e2bca01bc0eb008e0f6c18b803680df03ac00e80e300de00a400380b70606038c075806f005202dc00e80ef800e0cb4210406f803a002c077851d00dd03be09580eb803a004c07580ef01ef14941688317166103be00980eb01b2100a075c01d002603ac04d805d09f6353c35287e9217e002c6d38d41028212646b140eb80260074075805d09f6353c35287e90f36149c07780ad1e2903be6698cb319ba214c65e40eb80ba13ec6a786a50fd21e6c0058da71b3635044298d62816f0b2c0db912b050d007600e80e3002636540058d83000e3a5a014c69d03721b32011c6911c7a0d8c703401d8016038c0098b6b1d12001c74e40138026007418b8217014a0364228401d8026038c3c0821701c6036474b4013804600740058013005202dc3f380ed03a2044205bc62f003a004c014804b013602dc04780e1826e32e47148ca3022a2dc406684e702c60d1417d40cd80ba16dc1fd80e0816f18bc01481a90097002c01d873a8053002c00e801300521f9c1fc805d0982027c075804b0b1202dc182404b8fe21b441fc862f06220c1473a80cd0096305a075c7a10c5103363f490bf0fe21b443b5808d0c323d1c54b89b310d221b45fc8b7f08de118c0cf833d01d5027e06680ee80530074009862f013e026c07180290ace03da075d1b901d6170c8f68587041903de07a8aaf0fe21b4465c8b7101c3017430c8a97036218ea014c62f013e026c009801d01c2067401481f9029d038607a860b017a0e5c75984e71e5207e455785f70fe23a2c3b581211192006c3e0409f802600740058d33013e1cec060c69d122a002c060409f8016361434684f3155e1fa43cd8d7d00bf214c6a94013803a038c0058d830026017c076809e80bf002c6c1862f00be1a742c48ec703262efc00681e703f2092c66580e112a1017e6cc8c1d1596002c6c18d8b0bba18647a787d3217e017a009c01d01c6002c6c180130c5e026c04fc1d10f01004e00e80e30c5e002c6c1809b1b1634ec1d780e30c5e002c6c1809b1b160d2c6cc8619063a1d7438d801309ce159c05e80cb12a1004e04d834b002614443b08171013e3fac2228ffc80273a5c7508119022a182c1cb8f29002503d6346868b1a6903b60c980b583f202d202fcd3b1b321a440fa84271366184c7638d8a803b0074011c16101b20f6200ec46d003a149402f84fb0046039c02e80ed013a16dc7a387f103fe1b443998ec681db1754889842081cf002c01d80a081c304642fb86e9002612d4373840481bf162405bc24b177d02b630583971e523acc0fc80130496201a011c0ad00be13ec02e85270a4a11b431784c10fe21b4431c86131d8e02dc29a8f4700463b4c5f140b7819a00fc05b40cd8c160e5c7948eb303f217dc74584ca815b017c28e800b00dd02867e78bea80df2ec4747405f81c6002c294852500be02840378ccb22262542050c9972226343a02fc0e300bd01be30587811d120e5c75981191e5207e4009405f80b6049c02f869d0b1206e458c8bbf10560dd46658e8b12a1016e0058e9c80472a2c18a8a70803b0284236862f01c6026c28e801d14a613ec5a9862f0045)))) (q (q (ReplayFast.packedGroup 6 0x183c0488081022a002c1b0889d13a200843138051042e21cc01f4019801a004c44e83610082002c02b80191161015e005823880a3113c13b403f8016202c40f805f0c3200844e88101001a183c01f86ad0c4a3bac358403f801600fc0508495003d00fe5b38c251a1e2eb424a803e80830034009889d04ba0034009850b0f1a078c028800b113a0d8401089d1103e091c405803d08f604f417d833902ca22442798a968027003400980410c1e024404080e300ae1444030869d0b9a24542c7811c80c3002c010801513a213bc307810102da0ebc02fc8911b39015e3f6800c80ab02bc6b2404181220af41ae8381030e0d0c0848298807f0ebc30c85dd0d2209bc19d87ff10021d943be877f137a21ec266854b0b85008641b8d42802b1f9c6c1401380160bf2007c00b11450036007800d0026131a006c013001a003c00a803f004201042f684588083004c0068021061900fe0068013002a01bc06289c70d1a0174350800f169a13cc55787f10da2008438684690a56190485d89c5055a018429788d68043004c0068015001603e400780210082271428f80298e020c5471340218026003400a800b01f20cb41104015801e0054009800d0d42008430280071cda210c0ce81f9007d008600a8013001a003c00581c3005228e402a85ed00410156005800d002600e651c852f116100a600680130016005400780ff112211fc41b84f300ba13043f4879b005217b42ba813f014100a60058013002a003400788b10b4a006200ac015001a00a4009800f0072010405140298026003400780150072010406f802900a7147c1f2805d09821fa485f87f10da2014c18a8151169e02345a540539826303c24b8c0b17ee007c5e34041812e018201cc015002600340078039024a07e40f3803f837600ee28582c50bee025201cc01500260034007801d08a900a61f2805d09821fc43688885007e02745f68bc317ca0d4432c801e803b142c05e4015803a0052010c52b014100760068013003a002c050851f015d007e34684f3155e1fa43cd83af152e029c266401d9092003a00ac00b001a004c41b81c309e622c400a852f14710056005800d002622c400a80198a5a028200ac00d00ba002c00988370d1a22fc35287f10da200ec007850b04a2014c44883c5213a410c2dd83af1e9e2f2a009c00f0026068400a801f0032004c006800f0d42001c268807306bd00660078015003e00a400686a1000e00746f78605012600641cd90e5097d007e00a86810026003c006805d00ee007c100835f06b6139c08b833910b60b5405d80d70aea0e3c0108531033a04c489f85a700be0f041ea401f801a004c007808504410056009800f001a0174005835304020d7c1ad8a4909ce0ce402a4013801e12c409580131d52003402e801f06b60cd452480150d02182c35f910b03ee16aa00fc00f001a004c042805d003e00e440a883101d100e604d815d010a017435287e9217e17e431980410945007e007801f001e004c04d800d010a3aa401c4041818e1d3c4d9403982ba017435287eb0f8e00e439881a3008214b448e89a7119a23ea020caad172e2334691403982ba017435287f10da21dac0bd82a5007214b4020894513360fa44b940418c760ffc30c899880730b8c31d83a4802704ac005800f010a3aa40098377149201b2009c00b001e0214009869d1492245403c87168027002c006800f010a113c02e855d02ba1a943f887e90da242fc3cd820106be0d6c52482a5067212042ba80990a62447c01c840d0e06367a006c04100ae00340078361002601843d34013801a003c1b0805700260104044809782320e5c1e740898f9a147c3834041801a015c007801306c22c6c0448b1b065a010202bc013001a003c04f8057043a0d7a03ec0db046901ce4e5850b07da02ac05d401d9bde11fc30286af085a0e4c8724013801e0034009800b013e2d9c5678a4b03ae3aa45d68da3044a0d7c1ad82a50672030a009c00b06c227c2006c013003a0034076800f003a038c006808f0a0a202403e8ac5011e14141d8807180e203aa006c01d001a025c00780e3000e210c561400d812e007407180130d0201cc34e8ec70326162400681f903ce03c4013824b158901ce04b801d0026038c18080e300e602b60aa8d1680e7038c03987a519d501ce0718ac501c6167c05a80e30c1602b405b87af075e177421282af0c3205fc1a78fef00e63f8205bcd3717e502d60718a99155613ac1d78add0766032437c8805136502b6194848d1ac210a204bc00f05be007428580bd00c2079200ec013001e131c00e809f0016046a01bc52b19a100760078849001600dc0718997003a002c0718997001e169404b4037801600dc11c809f86c2003a01bc00b001e0b7c4cb803704a2025a01bc00f00160b7c009850b1b4a2b3c61282af1912265c6a18d9d02020ebc01b80978a5e334201bc21700a61e341e29069206e055c120914903923cc47b490530d8e02fa009c00f0962003c00982cb006e00a40db8e2b050d004e01b80e30136015c0098ac506b6038c34081fb0d7d004e754835b01c6004a02bc00f01c6021415c4037801e002c1b08085023500762968d0e8027015c4be8a951205003e0098037003a003c1c6405f940a0c5c589400f803a004c01b8525001e00dc06c80a48097105c4fe40378096) (ReplayFast.packedGroup 5 0x34c68740118172286a007c0110026131c007401580160592008c89d0019003e0068013002a003c0f9801700220244047801e802300540068013001e07cc00b80110a32093c181401183e60af400d8243011e01c2007c00b0026003c88980110cc9003e00780118026023c0f080150d4200340058011003a00643f3401d81220af4756804306b90046009808f03c2004200ac00d0026005428c9117049e332c04781f3003a024400fc5e10ac9007688b8519049e1d8200cc52500310056005801504d6004c00586ab09fe199200dc69f00fd005600991170016360c03d8fcc8027003400982c1002a006c0f985ef04c2005a00dc00d0026005402e80e30016006c010880b13a213cc30482c10b6e1fa485f80af1d76184c326401b802602a400640158026038c006801b002a004c071800d00160074668852b0a5e343c2f68996803b038c005808302c9005600a8013001a038c00dc0070bdd0056071805a8027085c006826d002607cc28c889d002a017400b83111d660f9435287eb0fe21fa43e3876b0da242fc00e801f00360c9407986150b7e0394046805901a1007e00680130a3200540f980171d6622740298884803b003400981f3002a005c759889d0a32014c04e401b801a22740098519002a0c4402e81f3002e3acc1f286a50fd242fc3f886d10ed6006c02981fe8037017400d8619011a1254296863b003e0a94130891e802b003400a8361002600745bb8301113a0d8461985191b5a18340f9850b021e36c41ce83950b0a00ec3738df9049a098c6da897d006a2eea00ec00d002a22741b080130a3207cc00e802318ca0ad46a58ceb1a8e300c6a885dd0a5a00b44ba87c70306093477b402386c210941b089890c4a0d84306859f015a096c2ee83af006e16bc6b08039203205e4275858500462ccc25e82f3170100de12d857b09b216f480c876b0efe059c01b403984b60dfc6b085dd075e406401b802d0f2e00e40b48e068073056c0a48d1c806f2bec6178bf305e6161424a8b80803b003400a889d06c2004c30681f30a160074087839d007600f406781e4802b038c00a800d002600dc0f980171995006e211801b06f500de07180150a22159c00680130a3218941158ee502090056071800d002607cc75980171d41004e0068015113a0d8401c80130016006401b852b147100e600a800d00260d8444e8627001600e40058226802b004c00580150cc900660508d0e802b004c00580151b02149c66740158026003401f84871d7a002c44e89d1002a095c0338018807f002c00988a2803300844e8810100be0ebc84d83ad215614cc02a40138032003400983810212)) (q (ReplayFast.packedGroup 4 0x1834003869d0b1206e42d440078022007400c800d000e183400780231502007c28885670042121c726835f005a01f41408153000e1834010821300463934340817104da0d640a6803101fa1a8c0bb853f05020d72010c24b113e008200fca81004618346e5801f004e0434099808702e50066006801d1d4e0d6c75480dc8023004400e800f0016006488b800b2226149400940259aca2d2418b8a30803715546a14011801e002c008801d001e00340058025005e004c292801a805f002c33f8a490cca00ae3078091071d0096012801d001e003475e8047088e00ba012c00f00160094008c0f9016227c475e85250021009600e8171001e0034136800b0696038c00b811300660094288856700263fec015818d21221d241c58f7300d625840c781911a8603546c1402b808a09ca012c00b001e003400e80e3006602a43f68ec90056121c3a480250ac601a2019c04b191100ae005800f003a0034764808b010e1fb4103802b006628ea01cc51d005100de4e287cc805300a4383402d8c1a16a42c5802c806b0e4c1cd819a805b18342d485b10cd607f40cd4023950218340fe85b10b5601243358df313850086540802703fa04ba00ec01d1c51007e33b87dd0bed00760078ebd014a3a5a00dc6431b05006632191171b05005e1a98da88027) (q (ReplayFast.packedGroup 3 0x4004800d0a1607ac0148521028d002607c89f080030034008860d0d020d6c1a2835f1d52003c00486bd0d6200ac3a4828100c60002004c00d0022001c007860d0d020d7c161835b010a008c00f8a81009e01d40048213047a06640a2817502ed0046005800f001a001c1b080171d5202140d0801b06b60d7c01980510022183c0328376802302a4223800b00260d6c1a2833900221af404882810099004600885410049004609888e8800f001c006801115020074889860d026e0d042d4869f006a328a003c00f0032001c01c82e0801318340048034803f2a0401640198d32443c003800f0a1a02ca003c00d0022) (ReplayFast.packedGroup 2 0x488e8001000e000c00280090522002400380e31585002641d8000800f001c004800102161982004d1190001001e00080e3000e000c0059119023e107400a831910a9001e0028001800e0d840078001001200dc28f80288013002c0038361001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33089 : (runProg 6 (evenMask 217) (s33089,get4 s33089 0) p33089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h69 h76 h80 h83 h87 h91 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s33089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R Z7489 u83 83),(R u1 Z3 1)⟩,⟨Z911,(R Z5135 u100 100),Z911,Z911⟩,⟨Z1898,Z5622,Z1898,Z1898⟩,⟨(R (R Z2743 u54 54) u61 61),Z6168,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z4486 u100 100),Z7786,Z268⟩,⟨Z1114,(R Z5239 u109 109),Z1114,Z1114⟩,⟨Z2071,(R (R Z5692 u100 100) u127 127),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6452,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4941,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5353 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2272 76),(R Z5770 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3422,Z6795,Z3422,Z3422⟩⟩,⟨⟨Z683,(R Z5034 u109 109),Z683,Z683⟩,⟨Z1715,(R Z5517 u117 117),Z1715,Z1715⟩,⟨(R u57 Z2515 57),Z5840,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7101 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R Z7559 u116 116),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),Z5155,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1962,Z5638,Z1962,Z1962⟩,⟨Z2848,(R Z6236 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),Z4594,(R Z7832 u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5263,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5709 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6524,Z3071,Z3071⟩⟩,⟨⟨Z484,Z4980,Z484,Z484⟩,⟨Z1447,Z5370,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5786,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3475,Z6856,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),(R Z5052 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),(R Z5564 u109 109),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5857 u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3722,(R Z7221 u83 83),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4235,(R Z7622 u83 83),(R u65 Z64 65)⟩,⟨Z1008,Z5175,Z1008,Z1008⟩,⟨(R u7 Z1993 7),(R Z5660 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6300 u80 80) u83 83),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4675,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1221,(R (R Z5291 u109 109) u127 127),Z1221,Z1221⟩,⟨Z2196,(R (R Z5731 u109 109) u127 127),Z2196,Z2196⟩,⟨Z3319,Z6628,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z581 76),(R Z4997 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1577,Z5387,Z1577,Z1577⟩,⟨Z2413,Z5804,Z2413,Z2413⟩,⟨Z3528,(R Z6883 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R Z5076 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R Z5587 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2637,(R Z5980 u83 83),Z2637,Z2637⟩,⟨Z3787,Z7314,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4407 u117 117),(R Z7685 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z5198,Z1049,Z1049⟩,⟨Z2032,(R (R Z5676 u100 100) u117 117),Z2032,Z2032⟩,⟨(R u121 Z2949 121),Z6392,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4914,Z387,Z387⟩,⟨(R u121 Z1268 121),Z5333,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,(R Z5753 u109 109),Z2239,Z2239⟩,⟨Z3373,(R Z6694 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z626,Z5014,Z626,Z626⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨(R u46 Z2458 46),(R (R Z5824 u109 109) u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3586,(R Z7014 u116 116),Z3586,Z3586⟩⟩,⟨⟨Z888,Z5118,Z888,Z888⟩,⟨Z1830,Z5606,Z1830,Z1830⟩,⟨Z2674,Z6048,Z2674,Z2674⟩,⟨Z3835,(R Z7437 u80 80),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3947,(R Z7500 u83 83),(R u1 Z13 1)⟩,⟨Z915,(R Z5140 u109 109),Z915,Z915⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z5626 u109 109),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2813 126),(R Z6184 u83 83),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z288,(R Z4506 u100 100),Z7803,Z288⟩,⟨(R Z1124 u94 94),Z5245,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2078 u100 100),(R Z5696 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3019 57),Z6470,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4946,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u91 (R Z1389 u83 83) 91) u92 92),(R Z5357 u100 100),(R (R u91 (R Z1389 u83 83) 91) u92 92),(R (R u91 (R Z1389 u83 83) 91) u92 92)⟩,⟨Z2280,Z5774,Z2280,Z2280⟩,⟨Z3428,(R Z6807 u83 83),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5038 u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1726,Z5532,Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z5844,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7165 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z4123,(R Z7572 u83 83),Z35⟩,⟨(R u28 Z979 28),(R Z5161 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1971 u110 110),(R Z5643 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6252,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4622 u109 109),(R Z7844 u116 116),(R u7 Z315 7)⟩,⟨Z1189,Z5270,Z1189,Z1189⟩,⟨(R u46 Z2143 46),(R Z5713 u117 117),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6578,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4984,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5375,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5790 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,Z6863,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R Z5056 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),(R Z5571 u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2607 u116 116),(R Z5862 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,Z7241,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4274,Z7654,(R u65 Z68 65)⟩,⟨(R (R (R Z1021 u83 83) u92 92) u116 116),Z5180,(R (R (R Z1021 u83 83) u92 92) u116 116),(R (R (R Z1021 u83 83) u92 92) u116 116)⟩,⟨(R u71 Z2007 71),(R (R Z5664 u100 100) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2920,(R Z6320 u80 80),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z340 7),Z4702,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1225,Z5295,Z1225,Z1225⟩,⟨Z2210,Z5735,Z2210,Z2210⟩,⟨Z3325,Z6652,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z5002,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5391 u109 109),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2425,(R Z5810 u127 127),Z2425,Z2425⟩,⟨Z3545,Z6918,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),(R Z5080 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,(R Z5591 u100 100),Z1817,Z1817⟩,⟨(R (R Z2661 u83 83) u116 116),Z6006,(R (R Z2661 u83 83) u116 116),(R (R Z2661 u83 83) u116 116)⟩,⟨Z3805,Z7364,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4441,(R Z7716 u116 116),(R Z163 u12 12)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5202,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2042,(R (R Z5680 u100 100) u109 109),Z2042,Z2042⟩,⟨(R u121 Z2954 121),(R Z6404 u83 83),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4918,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5341,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2243,Z5758,Z2243,Z2243⟩,⟨Z3382,Z6708,Z3382,Z3382⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5018,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u1 Z1677 1),(R Z5407 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u46 Z2465 46),(R (R Z5828 u109 109) u117 117),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3594,(R Z7020 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z895,Z5122,Z895,Z895⟩,⟨Z1834,Z5610,Z1834,Z1834⟩,⟨Z2678,Z6072,Z2678,Z2678⟩,⟨Z3858,(R Z7468 u80 80),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4074 u100 100),Z7533,(R u1 Z18 1)⟩,⟨(R Z941 u27 27),Z5146,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1928,(R Z5630 u109 109),Z1928,Z1928⟩,⟨(R Z2821 u117 117),Z6204,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z293,Z4546,(R Z7813 u116 116),Z293⟩,⟨(R u7 Z1132 7),(R (R Z5250 u100 100) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),(R Z5700 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3030 57),Z6484,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,Z4950,Z473,Z473⟩,⟨(R u91 (R Z1393 u83 83) 91),(R Z5361 u100 100),(R u91 (R Z1393 u83 83) 91),(R u91 (R Z1393 u83 83) 91)⟩,⟨(R Z2289 u100 100),(R Z5778 u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3445,(R Z6817 u83 83),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),Z5042,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z5541 u127 127),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z5848 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,Z7187,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4162,(R Z7606 u83 83),(R u1 Z39 1)⟩,⟨Z983,(R Z5166 u109 109),Z983,Z983⟩,⟨(R Z1976 u110 110),(R (R Z5649 u117 117) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2884,Z6270,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z320 71),(R Z4642 u109 109),(R Z7852 u116 116),(R u71 Z320 71)⟩,⟨Z1198,Z5278,Z1198,Z1198⟩,⟨Z2164,(R Z5717 u109 109),Z2164,Z2164⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6596 u116 116),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),Z4988,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1495 u94 94),Z5379,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,(R (R Z5795 u109 109) u127 127),Z2401,Z2401⟩,⟨Z3505,(R Z6867 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z772,Z5062,Z772,Z772⟩,⟨Z1787,Z5578,Z1787,Z1787⟩,⟨(R Z2612 u116 116),(R Z5869 u117 117),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3775,Z7278,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z87,Z4294,Z7670,Z87⟩,⟨Z1027,Z5185,Z1027,Z1027⟩,⟨(R u71 Z2016 71),(R (R Z5668 u100 100) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6332 u80 80),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4730 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u87 87),Z5304,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2220,Z5741,Z2220,Z2220⟩,⟨Z3335,Z6664,Z3335,Z3335⟩⟩,⟨⟨Z599,Z5006,Z599,Z599⟩,⟨Z1614,(R Z5395 u109 109),Z1614,Z1614⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5816 u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3563,(R (R Z6944 u80 80) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z856 65),(R Z5084 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R Z5595 u100 100),Z1822,Z1822⟩,⟨(R Z2665 u83 83),Z6020,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3825,Z7385,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4451,(R Z7721 u116 116),(R u76 Z181 76)⟩,⟨Z1079,(R Z5207 u127 127),Z1079,Z1079⟩,⟨Z2052,(R (R Z5684 u100 100) u109 109),Z2052,Z2052⟩,⟨(R u121 Z2958 121),(R Z6424 u83 83),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4926,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5345,Z1288,Z1288⟩,⟨Z2248,(R Z5762 u109 109),Z2248,Z2248⟩,⟨Z3388,Z6742,Z3388,Z3388⟩⟩,⟨⟨Z652,Z5022,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z5412 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z5832 u109 109) u117 117),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3610,(R Z7029 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z902,(R Z5126 u127 127),Z902,Z902⟩,⟨Z1838,Z5614,Z1838,Z1838⟩,⟨Z2682,Z6092,Z2682,Z2682⟩,⟨Z3862,(R Z7474 u80 80),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,Z7551,(R u65 Z23 65)⟩,⟨Z971,Z5150,Z971,Z971⟩,⟨Z1937,(R Z5634 u117 117),Z1937,Z1937⟩,⟨Z2830,Z6216,Z2830,Z2830⟩⟩,⟨⟨(R Z297 u69 69),Z4571,Z7823,(R Z297 u69 69)⟩,⟨(R u7 Z1141 7),(R Z5256 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6504,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4972,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1412 28),Z5366,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2306,(R Z5782 u127 127),Z2306,Z2306⟩,⟨Z3470,Z6833,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),(R Z5047 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5551 u109 109),Z1756,Z1756⟩,⟨Z2576,(R Z5852 u127 127),Z2576,Z2576⟩,⟨Z3713,(R Z7201 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4182,(R Z7618 u83 83),(R u1 Z43 1)⟩,⟨(R u28 Z987 28),(R (R Z5171 u109 109) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),(R Z5653 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6284,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4655,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1206,(R Z5285 u109 109),Z1206,Z1206⟩,⟨(R Z2188 u110 110),(R Z5726 u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6612,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4993 u100 100),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1553,Z5383,Z1553,Z1553⟩,⟨Z2406,Z5799,Z2406,Z2406⟩,⟨Z3521,Z6873,Z3521,Z3521⟩⟩,⟨⟨(R Z781 u12 12),(R Z5069 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1802,(R (R Z5583 u117 117) u127 127),Z1802,Z1802⟩,⟨Z2623,Z5964,Z2623,Z2623⟩,⟨Z3782,(R Z7292 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4310 u127 127),Z7675,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5191 u127 127),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R (R Z5672 u100 100) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z6352 u83 83),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4909 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1233 u87 87),(R (R Z5309 u117 117) u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2226,(R Z5748 u117 117),Z2226,Z2226⟩,⟨Z3353,Z6680,Z3353,Z3353⟩⟩,⟨⟨Z620,Z5010,Z620,Z620⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5399 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2452 u127 127),(R Z5820 u109 109),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3581,Z6976,Z3581,Z3581⟩⟩,⟨⟨Z877,(R Z5111 u117 117),Z877,Z877⟩,⟨Z1826,(R Z5600 u109 109),Z1826,Z1826⟩,⟨Z2670,Z6032,Z2670,Z2670⟩,⟨Z3829,(R Z7405 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4466 u127 127),Z7776,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5234 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2058,(R Z5688 u100 100),Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z6436 u83 83),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4930,Z440,Z440⟩,⟨Z1322,Z5349,Z1322,Z1322⟩,⟨Z2256,(R Z5766 u109 109),Z2256,Z2256⟩,⟨Z3413,Z6773,Z3413,Z3413⟩⟩,⟨⟨Z657,(R Z5030 u109 109),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5416 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R Z5836 u109 109) u127 127),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,⟨Z3620,Z7062,Z3620,Z3620⟩⟩,⟨⟨Z906,(R (R Z5130 u100 100) u109 109),Z906,Z906⟩,⟨Z1885,Z5618,Z1885,Z1885⟩,⟨Z2686,(R Z6112 u80 80),Z2686,Z2686⟩,⟨Z3875,(R Z7478 u80 80),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R Z7490 u83 83),(R u1 Z5 1)⟩,⟨Z912,(R Z5136 u100 100),Z912,Z912⟩,⟨(R (R Z1919 u69 69) u109 109),Z5623,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6172,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4494 u100 100),Z7798,Z269⟩,⟨Z1115,Z5240,Z1115,Z1115⟩,⟨Z2072,(R Z5693 u100 100),Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6460,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4942,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1379 91),(R Z5354 u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2274,Z5771,Z2274,Z2274⟩,⟨Z3424,Z6800,Z3424,Z3424⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5035 u109 109) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1720,Z5519,Z1720,Z1720⟩,⟨(R u57 Z2516 57),Z5841,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,Z7112,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u127 127),Z7563,(R u65 Z32 65)⟩,⟨Z976,(R Z5156 u127 127),Z976,Z976⟩,⟨Z1963,Z5640,Z1963,Z1963⟩,⟨Z2857,Z6240,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),Z4603,(R Z7838 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5265,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z5710,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3091 28),(R Z6528 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z485,Z4981,Z485,Z485⟩,⟨Z1458,Z5371,Z1458,Z1458⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5787 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3489,Z6858,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5053 u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R (R Z5565 u109 109) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2593,(R Z5858 u117 117),Z2593,Z2593⟩,⟨Z3752,(R (R Z7225 u83 83) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4249 u127 127),(R (R Z7628 u83 83) u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1017 u83 83) u92 92),Z5176,(R (R Z1017 u83 83) u92 92),(R (R Z1017 u83 83) u92 92)⟩,⟨(R u7 Z1995 7),(R Z5661 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2907,(R Z6304 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z337 7),(R Z4695 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,Z5292,Z1222,Z1222⟩,⟨Z2198,Z5732,Z2198,Z2198⟩,⟨Z3320,Z6632,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4998 u100 100) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1580 91),Z5388,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2418,Z5805,Z2418,Z2418⟩,⟨Z3530,Z6887,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),Z5077,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R Z5588 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2638,Z5984,Z2638,Z2638⟩,⟨Z3789,(R Z7326 u83 83),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,Z4414,Z7699,Z141⟩,⟨Z1054,Z5199,Z1054,Z1054⟩,⟨Z2036,(R Z5677 u100 100),Z2036,Z2036⟩,⟨(R u121 Z2950 121),(R Z6394 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4915,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5336 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z5754,Z2240,Z2240⟩,⟨Z3375,(R Z6696 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z628,Z5015,Z628,Z628⟩,⟨(R u1 Z1663 1),(R Z5404 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z5825 u109 109),Z2459,Z2459⟩,⟨Z3589,Z7015,Z3589,Z3589⟩⟩,⟨⟨Z891,(R Z5119 u109 109),Z891,Z891⟩,⟨Z1831,(R Z5607 u127 127),Z1831,Z1831⟩,⟨Z2675,(R Z6052 u83 83),Z2675,Z2675⟩,⟨Z3837,(R Z7438 u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,Z7506,(R u1 Z15 1)⟩,⟨Z916,Z5141,Z916,Z916⟩,⟨Z1924,(R Z5627 u109 109),Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6188,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R (R Z4510 u100 100) u127 127),(R Z7806 u116 116),Z290⟩,⟨(R Z1126 u94 94),(R Z5246 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u100 100),(R (R Z5697 u100 100) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3020 57),Z6472,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4947,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5358 u100 100),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R u76 Z2281 76),(R Z5775 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3430,(R Z6812 u83 83),Z3430,Z3430⟩⟩,⟨⟨Z705,Z5039,Z705,Z705⟩,⟨Z1727,Z5537,Z1727,Z1727⟩,⟨(R u121 Z2541 121),Z5845,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,(R Z7170 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4126,(R Z7582 u83 83),(R u1 Z36 1)⟩,⟨Z980,Z5162,Z980,Z980⟩,⟨(R Z1972 u110 110),Z5644,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6260,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4629 u109 109),(R Z7846 u116 116),(R u7 Z316 7)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨(R u46 Z2149 46),Z5714,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6580,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),Z4985,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5376,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5791 u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3500,Z6864,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),Z5057,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5574,Z1765,Z1765⟩,⟨(R Z2608 u116 116),(R Z5864 u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3757,Z7242,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4278,Z7661,(R u65 Z69 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5181,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2010 71),(R Z5665 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6324 u80 80),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4703,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1226,Z5296,Z1226,Z1226⟩,⟨Z2212,Z5736,Z2212,Z2212⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5003,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1606,(R Z5392 u109 109),Z1606,Z1606⟩,⟨Z2427,(R Z5812 u117 117),Z2427,Z2427⟩,⟨Z3546,Z6926,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z845 65),Z5081,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5592 u100 100),Z1819,Z1819⟩,⟨(R (R Z2662 u83 83) u116 116),Z6008,(R (R Z2662 u83 83) u116 116),(R (R Z2662 u83 83) u116 116)⟩,⟨Z3806,Z7371,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,Z4442,Z7718,Z164⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5203,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2044,(R (R Z5681 u100 100) u109 109),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R Z6408 u83 83),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4919,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5342,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2244,Z5759,Z2244,Z2244⟩,⟨Z3384,(R Z6710 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5019,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5408 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z5829 u109 109),Z2472,Z2472⟩,⟨Z3596,Z7022,Z3596,Z3596⟩⟩,⟨⟨Z897,(R Z5123 u117 117),Z897,Z897⟩,⟨Z1835,Z5611,Z1835,Z1835⟩,⟨Z2679,Z6076,Z2679,Z2679⟩,⟨Z3859,(R Z7470 u80 80),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,Z7540,(R u65 Z19 65)⟩,⟨(R Z942 u27 27),(R Z5147 u127 127),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u46 Z1929 46),(R (R Z5631 u109 109) u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2825,Z6208,Z2825,Z2825⟩⟩,⟨⟨(R Z294 u69 69),Z4562,(R Z7817 u116 116),(R Z294 u69 69)⟩,⟨(R u7 Z1135 7),(R Z5253 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R (R Z5701 u100 100) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z6488 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,(R Z4967 u100 100),Z476,Z476⟩,⟨(R u28 Z1405 28),(R (R Z5362 u100 100) u127 127),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u46 Z2297 46),(R Z5779 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,Z6818,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R Z5043 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,(R Z5543 u109 109),Z1744,Z1744⟩,⟨(R Z2556 u117 117),(R (R Z5849 u117 117) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,(R Z7195 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4170,(R Z7612 u83 83),(R u1 Z40 1)⟩,⟨(R u28 Z984 28),(R Z5167 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1977,Z5650,Z1977,Z1977⟩,⟨Z2885,Z6272,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4646 u109 109) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1200,(R Z5281 u117 117),Z1200,Z1200⟩,⟨(R Z2183 u110 110),Z5722,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3231,Z6600,Z3231,Z3231⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4989,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1496 u94 94),Z5380,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,Z5796,Z2402,Z2402⟩,⟨Z3506,Z6869,Z3506,Z3506⟩⟩,⟨⟨Z774,Z5064,Z774,Z774⟩,⟨Z1788,(R Z5580 u127 127),Z1788,Z1788⟩,⟨Z2613,(R (R Z5871 u117 117) u127 127),Z2613,Z2613⟩,⟨Z3776,Z7280,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,Z4295,(R Z7671 u116 116),Z88⟩,⟨Z1032,(R Z5188 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z5669 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6340 u80 80),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z360,Z4904,Z360,Z360⟩,⟨(R Z1230 u87 87),Z5305,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2221,Z5744,Z2221,Z2221⟩,⟨Z3341,(R Z6666 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z606,Z5007,Z606,Z606⟩,⟨(R u28 Z1623 28),(R (R Z5396 u109 109) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2449 u109 109),(R Z5817 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3564,Z6953,Z3564,Z3564⟩⟩,⟨⟨(R Z859 u83 83),Z5085,(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1823,(R Z5596 u100 100),Z1823,Z1823⟩,⟨Z2667,(R Z6022 u116 116),Z2667,Z2667⟩,⟨Z3826,(R Z7386 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4454 u117 117),Z7722,(R u76 Z184 76)⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨Z2053,(R (R Z5685 u100 100) u109 109),Z2053,Z2053⟩,⟨(R u121 Z2959 121),(R Z6426 u83 83),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4927,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1290 28),Z5346,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2250,(R Z5763 u109 109),Z2250,Z2250⟩,⟨Z3390,(R Z6751 u83 83),Z3390,Z3390⟩⟩,⟨⟨Z653,Z5026,Z653,Z653⟩,⟨(R u65 Z1698 65),(R Z5413 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z5833 u109 109) u117 117),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3611,(R Z7032 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z903,(R Z5127 u100 100),Z903,Z903⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2683,Z6100,Z2683,Z2683⟩,⟨Z3863,(R Z7475 u80 80),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,Z7553,(R u65 Z25 65)⟩,⟨(R u28 Z972 28),Z5151,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1951,Z5635,Z1951,Z1951⟩,⟨Z2833,Z6224,Z2833,Z2833⟩⟩,⟨⟨(R Z298 u69 69),Z4582,(R Z7825 u116 116),(R Z298 u69 69)⟩,⟨(R u7 Z1143 7),Z5258,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z5705 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z6508,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4976,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5367,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2310,(R Z5783 u117 117),Z2310,Z2310⟩,⟨Z3471,(R Z6837 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z5048,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,Z5557,Z1757,Z1757⟩,⟨(R (R Z2581 u54 54) u58 58),Z5854,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3716,Z7208,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4210,(R Z7619 u83 83),(R u1 Z45 1)⟩,⟨(R u28 Z988 28),Z5172,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1987 7),(R (R Z5655 u100 100) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6288 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4662,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1207,(R Z5287 u109 109),Z1207,Z1207⟩,⟨Z2189,(R Z5727 u109 109),Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),Z6616,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4994 u100 100) u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1557,Z5384,Z1557,Z1557⟩,⟨Z2407,Z5800,Z2407,Z2407⟩,⟨Z3522,Z6874,Z3522,Z3522⟩⟩,⟨⟨(R Z783 u12 12),Z5071,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1803,Z5584,Z1803,Z1803⟩,⟨Z2632,Z5968,Z2632,Z2632⟩,⟨Z3783,(R Z7293 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4394,(R Z7676 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5192 u127 127),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z5673 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6360,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4910,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z5750,Z2233,Z2233⟩,⟨Z3355,(R Z6684 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z621,(R Z5011 u127 127),Z621,Z621⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5400,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5821 u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3582,Z6986,Z3582,Z3582⟩⟩,⟨⟨Z879,(R Z5115 u100 100),Z879,Z879⟩,⟨Z1827,Z5601,Z1827,Z1827⟩,⟨Z2671,Z6036,Z2671,Z2671⟩,⟨Z3830,(R (R Z7409 u80 80) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4467 u127 127),Z7782,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5235 u100 100),Z1103,Z1103⟩,⟨Z2059,(R (R Z5689 u100 100) u117 117),Z2059,Z2059⟩,⟨(R u121 Z2963 121),(R Z6440 u83 83),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z450,(R Z4936 u127 127),Z450,Z450⟩,⟨(R (R Z1336 u92 92) u94 94),Z5350,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2259,(R (R Z5767 u109 109) u127 127),Z2259,Z2259⟩,⟨Z3415,(R Z6787 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u46 Z659 46),(R Z5031 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1704 65),(R Z5417 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R (R Z5837 u109 109) u127 127),Z2507,Z2507⟩,⟨Z3633,(R Z7068 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z908,(R Z5131 u100 100),Z908,Z908⟩,⟨Z1888,Z5619,Z1888,Z1888⟩,⟨Z2735,(R Z6120 u83 83),Z2735,Z2735⟩,⟨Z3880,(R (R Z7484 u80 80) u116 116),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R Z7495 u83 83),(R u1 Z6 1)⟩,⟨Z913,(R (R Z5137 u100 100) u127 127),Z913,Z913⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5624 u127 127),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2809 126),(R Z6176 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z270,(R Z4495 u100 100),Z7799,Z270⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨Z2076,(R (R Z5694 u100 100) u117 117),Z2076,Z2076⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6464,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4944 u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u91 Z1386 91),(R (R Z5355 u100 100) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u76 Z2275 76),Z5772,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3425,(R Z6804 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5036,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1723,(R (R Z5528 u100 100) u117 117),Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z5842 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7122,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4121,(R Z7564 u116 116),(R u65 Z33 65)⟩,⟨Z977,Z5158,Z977,Z977⟩,⟨Z1966,Z5641,Z1966,Z1966⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6244 u83 83),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4614,(R Z7840 u116 116),(R u7 Z309 7)⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨Z2136,Z5711,Z2136,Z2136⟩,⟨(R (R Z3092 u58 58) u64 64),Z6532,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z491,Z4982,Z491,Z491⟩,⟨Z1461,Z5373,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5788 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3491,Z6859,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),Z5054,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),Z5569,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2596,Z5860,Z2596,Z2596⟩,⟨Z3753,Z7231,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4250 u127 127),(R (R Z7632 u83 83) u116 116),(R u65 Z66 65)⟩,⟨(R (R (R Z1018 u83 83) u92 92) u116 116),(R Z5177 u127 127),(R (R (R Z1018 u83 83) u92 92) u116 116),(R (R (R Z1018 u83 83) u92 92) u116 116)⟩,⟨(R u7 Z1996 7),(R (R Z5662 u100 100) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2908,(R Z6308 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z338 7),Z4698,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,Z5293,Z1223,Z1223⟩,⟨Z2200,Z5733,Z2200,Z2200⟩,⟨Z3322,Z6636,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4999 u100 100),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u91 Z1585 91),(R Z5389 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2420,(R Z5806 u127 127),Z2420,Z2420⟩,⟨Z3531,Z6895,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),Z5078,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),(R Z5589 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z5988,Z2656,Z2656⟩,⟨Z3801,Z7337,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z157,(R Z4422 u100 100),Z7706,Z157⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5200 u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2038,(R Z5678 u100 100),Z2038,Z2038⟩,⟨(R u121 Z2951 121),(R Z6396 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4916,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5338,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z5755,Z2241,Z2241⟩,⟨Z3376,Z6700,Z3376,Z3376⟩⟩,⟨⟨Z631,Z5016,Z631,Z631⟩,⟨(R u1 Z1666 1),Z5405,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z5826 u109 109),Z2461,Z2461⟩,⟨Z3591,Z7016,Z3591,Z3591⟩⟩,⟨⟨Z892,Z5120,Z892,Z892⟩,⟨Z1832,Z5608,Z1832,Z1832⟩,⟨Z2676,Z6056,Z2676,Z2676⟩,⟨Z3840,(R Z7455 u80 80),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4050,Z7508,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),Z5142,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1925,(R (R Z5628 u109 109) u117 117),Z1925,Z1925⟩,⟨(R u126 Z2816 126),Z6192,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,Z4514,Z7808,Z291⟩,⟨(R Z1127 u94 94),(R Z5247 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2080,(R (R Z5698 u100 100) u117 117),Z2080,Z2080⟩,⟨(R u57 Z3021 57),Z6476,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4948 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u91 (R Z1391 u83 83) 91) u92 92),(R (R Z5359 u100 100) u117 117),(R (R u91 (R Z1391 u83 83) 91) u92 92),(R (R u91 (R Z1391 u83 83) 91) u92 92)⟩,⟨(R u76 Z2284 76),Z5776,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3441,(R Z6815 u83 83),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),Z5040,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z5538 u117 117),Z1729,Z1729⟩,⟨(R u121 Z2542 121),(R Z5846 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,(R Z7172 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4142 u100 100),(R (R Z7586 u83 83) u116 116),(R u1 Z37 1)⟩,⟨(R u28 Z981 28),(R Z5164 u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1974 u110 110),(R Z5647 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6264,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4630 u109 109),(R Z7848 u116 116),(R u7 Z317 7)⟩,⟨Z1195,(R Z5276 u127 127),Z1195,Z1195⟩,⟨(R u46 Z2154 46),Z5715,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6584,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4986,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5377,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5792 u109 109) u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3501,Z6865,Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),Z5059,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1771,Z5575,Z1771,Z1771⟩,⟨(R Z2610 u116 116),Z5866,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3762,Z7259,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4282 u109 109),(R Z7665 u116 116),(R u65 Z70 65)⟩,⟨Z1023,(R Z5182 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z5666 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6326 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4706 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1227,(R Z5297 u127 127),Z1227,Z1227⟩,⟨Z2213,(R Z5737 u127 127),Z2213,Z2213⟩,⟨Z3328,Z6660,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5004 u109 109),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u28 Z1611 28),(R (R Z5393 u109 109) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2432,Z5814,Z2432,Z2432⟩,⟨Z3547,(R Z6932 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z847 65),Z5082,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5593 u100 100),Z1820,Z1820⟩,⟨(R (R Z2663 u83 83) u116 116),Z6012,(R (R Z2663 u83 83) u116 116),(R (R Z2663 u83 83) u116 116)⟩,⟨Z3809,Z7383,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4443,Z7719,(R Z165 u12 12)⟩,⟨Z1076,(R Z5204 u117 117),Z1076,Z1076⟩,⟨Z2047,(R (R Z5682 u100 100) u109 109),Z2047,Z2047⟩,⟨(R u121 Z2956 121),(R Z6416 u83 83),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4920 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5343,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z5760 u127 127),Z2245,Z2245⟩,⟨Z3385,(R Z6712 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5020 u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1692 65),Z5409,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),(R Z5830 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3608,Z7023,Z3608,Z3608⟩⟩,⟨⟨Z899,Z5124,Z899,Z899⟩,⟨Z1836,Z5612,Z1836,Z1836⟩,⟨Z2680,Z6080,Z2680,Z2680⟩,⟨Z3860,(R (R Z7472 u80 80) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R Z7544 u116 116),(R u65 Z21 65)⟩,⟨(R Z943 u27 27),Z5148,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1931,Z5632,Z1931,Z1931⟩,⟨Z2826,Z6210,Z2826,Z2826⟩⟩,⟨⟨(R Z295 u69 69),Z4566,Z7818,(R Z295 u69 69)⟩,⟨(R u7 Z1137 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5702 u100 100) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z6492,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4969,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1407 28),Z5363,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u46 Z2299 46),Z5780,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3447,Z6823,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z5044,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,Z5549,Z1746,Z1746⟩,⟨Z2560,Z5850,Z2560,Z2560⟩,⟨Z3696,(R Z7196 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4171,(R Z7615 u83 83),(R u1 Z41 1)⟩,⟨(R u28 Z985 28),(R (R Z5168 u109 109) u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1981 7),(R Z5651 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6276,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z327 71),Z4650,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,Z5283,Z1203,Z1203⟩,⟨(R Z2185 u110 110),Z5723,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6604,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4991 u100 100),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R Z1497 u94 94),(R Z5381 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2403,Z5797,Z2403,Z2403⟩,⟨Z3517,Z6871,Z3517,Z3517⟩⟩,⟨⟨(R Z779 u12 12),(R Z5065 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,(R Z5581 u117 117),Z1790,Z1790⟩,⟨Z2619,(R Z5872 u127 127),Z2619,Z2619⟩,⟨Z3778,(R Z7281 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4298 u117 117),Z7673,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R (R Z5189 u117 117) u127 127),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5670 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R (R Z6344 u80 80) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4905,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1231 u87 87),(R Z5307 u117 117),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2222,Z5745,Z2222,Z2222⟩,⟨Z3351,(R Z6668 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z609,(R Z5008 u117 117),Z609,Z609⟩,⟨(R (R Z1630 u30 30) u64 64),Z5397,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5818 u109 109),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3566,(R Z6957 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z864,Z5086,Z864,Z864⟩,⟨Z1824,(R (R Z5597 u100 100) u127 127),Z1824,Z1824⟩,⟨Z2668,(R Z6024 u116 116),Z2668,Z2668⟩,⟨Z3827,Z7387,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4461,(R Z7728 u116 116),(R Z190 u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5227 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2054,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2054,Z2054⟩,⟨(R u121 Z2960 121),(R Z6428 u83 83),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4928,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),Z5347,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2253,(R (R Z5764 u109 109) u117 117),Z2253,Z2253⟩,⟨Z3399,Z6757,Z3399,Z3399⟩⟩,⟨⟨Z654,Z5027,Z654,Z654⟩,⟨(R u65 Z1700 65),(R (R Z5414 u117 117) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,⟨Z3613,(R Z7036 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z904,(R Z5128 u100 100),Z904,Z904⟩,⟨Z1876,(R Z5616 u127 127),Z1876,Z1876⟩,⟨Z2684,Z6104,Z2684,Z2684⟩,⟨Z3866,(R Z7476 u80 80),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,Z7554,(R u65 Z26 65)⟩,⟨Z973,(R Z5153 u117 117),Z973,Z973⟩,⟨Z1954,Z5636,Z1954,Z1954⟩,⟨Z2836,(R Z6228 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z302 7),(R Z4586 u127 127),(R Z7828 u116 116),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R (R Z5706 u100 100) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6512,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4978 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5368,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5784 u117 117),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3472,Z6838,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R Z5050 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R Z5559 u109 109),Z1758,Z1758⟩,⟨(R (R Z2582 u54 54) u58 58),Z5855,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3719,Z7209,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4221 u109 109),(R Z7620 u83 83),(R u65 Z62 65)⟩,⟨Z989,Z5173,Z989,Z989⟩,⟨(R u7 Z1990 7),(R Z5656 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6292,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨Z1219,(R (R Z5288 u109 109) u117 117),Z1219,Z1219⟩,⟨Z2190,(R Z5729 u109 109),Z2190,Z2190⟩,⟨Z3317,Z6620,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z574 76),(R Z4995 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1568,Z5385,Z1568,Z1568⟩,⟨Z2409,(R Z5801 u127 127),Z2409,Z2409⟩,⟨Z3524,(R Z6876 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z784 u12 12),(R Z5072 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1805,(R Z5585 u127 127),Z1805,Z1805⟩,⟨Z2634,(R Z5972 u80 80),Z2634,Z2634⟩,⟨Z3784,(R Z7301 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4405 u117 117),Z7677,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,Z5195,Z1047,Z1047⟩,⟨Z2024,(R Z5674 u100 100),Z2024,Z2024⟩,⟨(R u57 Z2947 57),Z6376,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4911,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1254 57),(R Z5312 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,(R Z5751 u127 127),Z2237,Z2237⟩,⟨Z3357,Z6688,Z3357,Z3357⟩⟩,⟨⟨Z623,Z5012,Z623,Z623⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5401,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2454,(R (R Z5822 u109 109) u127 127),Z2454,Z2454⟩,⟨Z3583,Z7003,Z3583,Z3583⟩⟩,⟨⟨Z882,Z5116,Z882,Z882⟩,⟨Z1828,Z5602,Z1828,Z1828⟩,⟨Z2672,Z6040,Z2672,Z2672⟩,⟨Z3832,(R (R Z7417 u80 80) u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4474 u100 100),Z7783,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z5237,Z1105,Z1105⟩,⟨Z2064,(R Z5690 u100 100),Z2064,Z2064⟩,⟨(R u121 Z2964 121),(R (R Z6444 u83 83) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z459,Z4939,Z459,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5351 u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2269,Z5768,Z2269,Z2269⟩,⟨Z3417,(R Z6793 u83 83),Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z5032 u109 109) u117 117),Z663,Z663⟩,⟨Z1706,Z5511,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z5838,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7076 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z909,(R Z5132 u100 100),Z909,Z909⟩,⟨Z1893,Z5620,Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z6136,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3881,(R Z7485 u80 80),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R (R Z7499 u83 83) u116 116),(R u1 Z7 1)⟩,⟨Z914,Z5138,Z914,Z914⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5625 u109 109),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2812 126),Z6180,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z287,(R Z4502 u100 100),(R Z7801 u116 116),Z287⟩,⟨Z1121,Z5242,Z1121,Z1121⟩,⟨(R Z2077 u100 100),(R Z5695 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R Z466 u12 12),Z4945,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R (R u91 (R Z1388 u83 83) 91) u92 92),(R Z5356 u100 100),(R (R u91 (R Z1388 u83 83) 91) u92 92),(R (R u91 (R Z1388 u83 83) 91) u92 92)⟩,⟨(R u76 Z2278 76),(R Z5773 u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3427,Z6805,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5037,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1724,(R Z5530 u100 100),Z1724,Z1724⟩,⟨(R u57 Z2522 57),(R Z5843 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,Z7139,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R Z7566 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z978 28),Z5159,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1969,(R Z5642 u127 127),Z1969,Z1969⟩,⟨(R (R Z2874 u87 87) u117 117),Z6248,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4618 u127 127),(R Z7842 u116 116),(R u7 Z314 7)⟩,⟨Z1186,(R Z5269 u109 109),Z1186,Z1186⟩,⟨(R u46 Z2141 46),Z5712,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6576,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4983 u109 109),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5374 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5789 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3495,(R Z6861 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),(R Z5055 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z5570,Z1763,Z1763⟩,⟨Z2605,(R Z5861 u127 127),Z2605,Z2605⟩,⟨Z3754,Z7232,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4266 u100 100),Z7637,(R u65 Z67 65)⟩,⟨(R (R (R Z1020 u83 83) u92 92) u116 116),Z5178,(R (R (R Z1020 u83 83) u92 92) u116 116),(R (R (R Z1020 u83 83) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),(R Z5663 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,(R Z6316 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z339 7),Z4699,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,(R Z5294 u117 117),Z1224,Z1224⟩,⟨Z2207,(R Z5734 u117 117),Z2207,Z2207⟩,⟨Z3324,Z6644,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5000 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u91 Z1591 91),(R Z5390 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2423,Z5809,Z2423,Z2423⟩,⟨Z3534,Z6911,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z828 1),Z5079,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1816 u100 100),(R (R Z5590 u100 100) u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2660 u116 116),Z6004,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,Z7347,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4434,Z7712,(R Z162 u12 12)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5201,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2041,(R (R Z5679 u100 100) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2953 121),Z6400,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4917 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5340 u100 100),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,(R Z5757 u117 117),Z2242,Z2242⟩,⟨Z3378,(R Z6704 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z646 u69 69),(R Z5017 u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1672 1),Z5406,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R (R Z5827 u109 109) u127 127),Z2463,Z2463⟩,⟨Z3593,Z7017,Z3593,Z3593⟩⟩,⟨⟨Z894,Z5121,Z894,Z894⟩,⟨Z1833,(R Z5609 u109 109),Z1833,Z1833⟩,⟨Z2677,Z6068,Z2677,Z2677⟩,⟨Z3854,(R Z7462 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4070,(R Z7520 u116 116),(R u1 Z17 1)⟩,⟨Z940,Z5143,Z940,Z940⟩,⟨(R u46 Z1926 46),(R Z5629 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 Z2818 126),Z6200,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4535,(R Z7810 u116 116),Z292⟩,⟨(R Z1128 u94 94),(R Z5248 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2081 u100 100),(R Z5699 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3029 57),Z6480,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z472,Z4949,Z472,Z472⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u92 92),(R Z5360 u100 100),(R (R u91 (R Z1392 u83 83) 91) u92 92),(R (R u91 (R Z1392 u83 83) 91) u92 92)⟩,⟨(R u76 Z2287 76),Z5777,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3443,(R (R Z6816 u83 83) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R Z5041 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z5540,Z1734,Z1734⟩,⟨(R u121 Z2547 121),(R Z5847 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z7182,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4150,(R Z7599 u83 83),(R u1 Z38 1)⟩,⟨Z982,(R Z5165 u109 109),Z982,Z982⟩,⟨(R Z1975 u110 110),(R Z5648 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2878,Z6268,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4631 u109 109),(R Z7851 u116 116),(R u71 Z319 71)⟩,⟨Z1197,(R Z5277 u109 109),Z1197,Z1197⟩,⟨(R Z2160 u58 58),(R Z5716 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3197 126),Z6592,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4987 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1485,(R Z5378 u117 117),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5794 u109 109),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3503,Z6866,Z3503,Z3503⟩⟩,⟨⟨Z762,Z5060,Z762,Z762⟩,⟨Z1773,(R Z5577 u117 117),Z1773,Z1773⟩,⟨Z2611,(R Z5868 u127 127),Z2611,Z2611⟩,⟨Z3763,Z7275,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4286,Z7667,(R u65 Z71 65)⟩,⟨Z1025,Z5184,Z1025,Z1025⟩,⟨(R u71 Z2013 71),(R Z5667 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2928 u128 128),(R Z6328 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4707 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,Z5301,Z1228,Z1228⟩,⟨Z2214,Z5740,Z2214,Z2214⟩,⟨Z3333,Z6662,Z3333,Z3333⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5005,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u28 Z1612 28),(R Z5394 u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2434,(R Z5815 u127 127),Z2434,Z2434⟩,⟨Z3550,(R Z6940 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),Z5083,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R (R Z5594 u100 100) u117 117),Z1821,Z1821⟩,⟨(R (R Z2664 u83 83) u116 116),Z6016,(R (R Z2664 u83 83) u116 116),(R (R Z2664 u83 83) u116 116)⟩,⟨Z3823,Z7384,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4450,Z7720,(R Z166 u12 12)⟩,⟨Z1077,Z5206,Z1077,Z1077⟩,⟨Z2049,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2049,Z2049⟩,⟨(R u121 Z2957 121),(R Z6420 u83 83),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4923,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5344 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R Z5761 u109 109),Z2247,Z2247⟩,⟨Z3386,Z6725,Z3386,Z3386⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5021 u109 109),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u65 Z1694 65),Z5410,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R (R Z5831 u109 109) u127 127),Z2485,Z2485⟩,⟨Z3609,(R Z7025 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z901,Z5125,Z901,Z901⟩,⟨Z1837,(R Z5613 u117 117),Z1837,Z1837⟩,⟨Z2681,Z6084,Z2681,Z2681⟩,⟨Z3861,(R Z7473 u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,Z7546,(R u65 Z22 65)⟩,⟨Z970,(R Z5149 u109 109),Z970,Z970⟩,⟨(R u46 Z1933 46),Z5633,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2827,Z6212,Z2827,Z2827⟩⟩,⟨⟨(R Z296 u69 69),Z4570,(R Z7821 u116 116),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),(R Z5255 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R (R Z5703 u100 100) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z6500,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4971 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1409 28),(R Z5365 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u46 Z2304 46),Z5781,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3469,(R Z6827 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),Z5045,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,(R Z5550 u127 127),Z1755,Z1755⟩,⟨Z2570,(R Z5851 u127 127),Z2570,Z2570⟩,⟨Z3708,(R (R Z7200 u80 80) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4173 u117 117),(R (R Z7616 u83 83) u116 116),(R u1 Z42 1)⟩,⟨Z986,(R Z5170 u109 109),Z986,Z986⟩,⟨(R u7 Z1984 7),(R Z5652 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z6280,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z329 71),Z4654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1205,(R Z5284 u127 127),Z1205,Z1205⟩,⟨(R Z2187 u110 110),(R Z5725 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6606,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u91 (R u76 Z529 76) 91),(R Z4992 u100 100),(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R Z1498 u94 94),(R Z5382 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,(R Z5798 u117 117),Z2404,Z2404⟩,⟨Z3519,(R Z6872 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z780 u12 12),Z5066,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,(R Z5582 u117 117),Z1791,Z1791⟩,⟨Z2620,Z5956,Z2620,Z2620⟩,⟨Z3780,Z7282,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4306,Z7674,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z5190,Z1041,Z1041⟩,⟨(R u71 Z2021 71),(R (R Z5671 u100 100) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),(R Z6348 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4908,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u87 87),(R Z5308 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2224,(R Z5746 u127 127),Z2224,Z2224⟩,⟨Z3352,Z6672,Z3352,Z3352⟩⟩,⟨⟨Z615,Z5009,Z615,Z615⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5398,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3568,(R Z6965 u83 83),Z3568,Z3568⟩⟩,⟨⟨Z875,(R Z5087 u127 127),Z875,Z875⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨Z2669,Z6028,Z2669,Z2669⟩,⟨Z3828,(R Z7397 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4462,Z7770,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5233,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2055,(R Z5687 u100 100),Z2055,Z2055⟩,⟨(R u121 Z2961 121),(R Z6432 u83 83),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R Z4929 u109 109),Z436,Z436⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5348 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2254,(R Z5765 u109 109),Z2254,Z2254⟩,⟨Z3412,Z6758,Z3412,Z3412⟩⟩,⟨⟨(R u46 Z656 46),(R Z5029 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1701 65),Z5415,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5835 u109 109),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3619,Z7054,Z3619,Z3619⟩⟩,⟨⟨Z905,(R Z5129 u100 100),Z905,Z905⟩,⟨Z1879,(R Z5617 u109 109),Z1879,Z1879⟩,⟨Z2685,Z6108,Z2685,Z2685⟩,⟨Z3868,(R (R Z7477 u80 80) u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R Z7555 u116 116),(R u65 Z27 65)⟩,⟨Z974,Z5154,Z974,Z974⟩,⟨Z1957,(R Z5637 u127 127),Z1957,Z1957⟩,⟨Z2840,Z6232,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z304 7),(R Z4590 u109 109),Z7831,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5262,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R (R Z5707 u100 100) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6516,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4979 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5369 u117 117),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5785 u117 117) u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3473,Z6850,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z725 7),(R Z5051 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1759 u100 100),(R (R Z5562 u109 109) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5856 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3721,(R Z7220 u83 83),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4222 u109 109),(R (R Z7621 u83 83) u116 116),(R u65 Z63 65)⟩,⟨(R u28 Z990 28),(R Z5174 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1992 7),(R Z5658 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2903 u64 64),(R Z6296 u80 80),(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4670 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1220,(R Z5290 u109 109),Z1220,Z1220⟩,⟨Z2194,(R Z5730 u109 109),Z2194,Z2194⟩,⟨Z3318,(R Z6622 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z576 76),(R Z4996 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1574 u27 27),(R Z5386 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2412,Z5802,Z2412,Z2412⟩,⟨Z3527,(R Z6879 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z811,Z5075,Z811,Z811⟩,⟨Z1808,(R Z5586 u127 127),Z1808,Z1808⟩,⟨Z2635,Z5976,Z2635,Z2635⟩,⟨Z3786,(R Z7306 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4406 u117 117),(R Z7683 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1048,(R Z5196 u100 100),Z1048,Z1048⟩,⟨Z2030,(R Z5675 u100 100),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6380,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4913 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5330,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2238,(R Z5752 u127 127),Z2238,Z2238⟩,⟨Z3372,Z6692,Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z5013 u109 109),Z625,Z625⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5402 u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u46 Z2455 46),(R Z5823 u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3585,Z7010,Z3585,Z3585⟩⟩,⟨⟨Z885,Z5117,Z885,Z885⟩,⟨Z1829,Z5603,Z1829,Z1829⟩,⟨Z2673,(R Z6044 u80 80),Z2673,Z2673⟩,⟨Z3833,(R Z7428 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z247,(R Z4478 u100 100),(R Z7785 u116 116),Z247⟩,⟨Z1108,Z5238,Z1108,Z1108⟩,⟨Z2070,(R Z5691 u100 100),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6448 u83 83),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z460,(R Z4940 u100 100),Z460,Z460⟩,⟨(R Z1339 u94 94),(R Z5352 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,Z5769,Z2271,Z2271⟩,⟨Z3418,Z6794,Z3418,Z3418⟩⟩,⟨⟨(R u46 Z670 46),(R Z5033 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z5839 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7089,Z3644,Z3644⟩⟩,⟨⟨Z910,(R Z5133 u100 100),Z910,Z910⟩,⟨Z1897,(R Z5621 u117 117),Z1897,Z1897⟩,⟨(R (R Z2741 u54 54) u61 61),Z6148,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3882,(R (R Z7488 u80 80) u116 116),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33089 ok33089)
