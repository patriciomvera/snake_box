import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 10847144912193109417990) (lf 100062269456408) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 51132458639373) (lf 8855392017465150701620) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856929895) (lf 7674755343157132083220) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269899) (lf 136348502523928) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 7527091322972686172188) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 9150539925943575281722) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 8191327255104513048646) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 837764098019508268) (lf 12013707411) (lf 12013707411)) (node (lf 3691421721) (lf 136351522422836) (lf 3691421721) (lf 3691421721)) (node (lf 53332287332377) (lf 1080987063388242016) (lf 53332287332377) (lf 53332287332377)) (lf 3326221)) (node (node (lf 10478164980977407000588) (lf 1080981567642140758) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 6863008545114027376684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101321433) (lf 7674521149379438624776) (lf 15101321433) (lf 15101321433)) (lf 3227975))) (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 1053958868151468056) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1053941275965571124) (lf 5436465227) (lf 5436465227)) (node (lf 62129856913489) (lf 7010528442413815775254) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6346382602072256233604) (lf 963856091224653852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030849709) (lf 7822338307344378200092) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400518164) (lf 1008918473428697164) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2039929)) (node (node (lf 99516339626117) (lf 1116987274916986924) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584825526706189451290) (lf 12483084346) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832787659) (lf 1103463281693196296) (lf 14832787659) (lf 14832787659)) (lf 3293467)) (node (node (lf 6375596055) (lf 1117021358502264843) (lf 6375596055) (lf 6375596055)) (node (lf 14430036163) (lf 8265096202707324796972) (lf 14430036163) (lf 14430036163)) (node (lf 13134604255219358924836) (lf 5534689831825006821388) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 128651921014795) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 94568469331996) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714443) (lf 7896161326730020814902) (lf 16040714443) (lf 16040714443)) (node (lf 141303419117745) (lf 6272631660065350516762) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1302667) (lf 12214919222) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8634085118581622439964) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907527) (lf 8634040113371674230868) (lf 65427317907527) (lf 65427317907527)) (lf 2105565)) (node (node (lf 84023517546408279781031942) (lf 954863185621057590) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 128657088397396) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1103486372243030036) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 1843345) (lf 11543085080) (lf 1843345) (lf 1843345)) (node (lf 15638143173) (lf 1116987273641754668) (lf 15638143173) (lf 15638143173)) (node (lf 1621357445551800420) (lf 6124994649384040972300) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440993))) (node (node (node (lf 1122439) (lf 116553869885451) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907620) (lf 7822194192156302082076) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948557) (lf 9150593966940080570422) (lf 16174948557) (lf 16174948557)) (node (lf 2007251) (lf 8191246172719034187814) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1138788) (lf 5436219409) (lf 5436219409)) (node (lf 3691405351) (lf 123156845821996) (lf 3691405351) (lf 3691405351)) (node (lf 135804653068439) (lf 9150639019429028773972) (lf 135804653068439) (lf 135804653068439)) (lf 3195139)) (node (node (lf 1269787) (lf 1008922871206674443) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 16107044964) (lf 4765294659) (lf 4765294659)) (node (lf 15101321423) (lf 6493884492663606050824) (lf 15101321423) (lf 15101321423)) (lf 3178809)) (node (node (lf 1351717) (lf 954857684640038936) (lf 1351717) (lf 1351717)) (node (lf 12175328513094792527882) (lf 837768493448773684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411962059) (lf 7010438369321756573716) (lf 131407411962059) (lf 131407411962059)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 95668720124038) (lf 1116992771199516696) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249052440094493409292) (lf 8634040095779488186420) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7449960551) (lf 6493992586751244533782) (lf 7449960551) (lf 7449960551))) (node (node (lf 42333143932933) (lf 774704900767711243) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226795) (lf 819740900933943324) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 8781650092559614853200) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 954857688331354156) (lf 14161207443) (lf 14161207443)) (node (lf 171531867439156) (lf 117659958689846) (lf 171531867439156) (lf 171531867439156)) (node (lf 14564384981) (lf 1117015860944093280) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 10478164998020038557708) (lf 1053965465221333003) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14295867589) (lf 819749696892747820) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 8781325793804024987656) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162443))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 117654455762968) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 9150639001836842729524) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792662138960) (lf 7969849206241004863510) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7527046286980775231620) (lf 1053928083772227612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030833297) (lf 8633995046589074866204) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 9150593979034708475980) (lf 119311307415701) (lf 119311307415701)) (lf 136905775456473)) (node (node (lf 810733704834072708) (lf 837768496066019380) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 116561923440716) (lf 102816351084699) (lf 102816351084699)) (node (lf 14161633435) (lf 1103509461182251016) (lf 14161633435) (lf 14161633435)) (lf 3522845)) (node (node (lf 1564831) (lf 774704900767711256) (lf 1564831) (lf 1564831)) (node (lf 14564253893) (lf 8855392013067104190508) (lf 14564253893) (lf 14564253893)) (node (lf 65427989127239) (lf 6272559594774731063308) (lf 65427989127239) (lf 65427989127239)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 196615) (lf 10000375941) (lf 10000375941)) (node (lf 11068316686594672508964) (lf 112160655638556) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8781650092566125297862) (lf 8634031089679745056822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107209818288) (lf 8560262112390119358490) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433735) (lf 13691314252) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 1080949679992897564) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 1008922871609426004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7449862207)) (node (node (lf 963857191810515078) (lf 100064618659894) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819325111) (lf 14362116182) (lf 12819325111) (lf 12819325111)) (node (lf 1810589) (lf 1103503964429336596) (lf 1810589) (lf 1810589)) (lf 3522861)) (node (node (lf 2885984291) (lf 13690830872) (lf 2885984291) (lf 2885984291)) (node (lf 14564335753) (lf 9150638997438796218412) (lf 14564335753) (lf 14564335753)) (node (lf 16712081641) (lf 7969669056758351577100) (lf 16712081641) (lf 16712081641)) (lf 3375461))) (node (node (node (lf 1122313) (lf 123154362794008) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8633850931400998748188) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 1116992771199893558) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 8781695105466144456742) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 15704580202) (lf 14026940557) (lf 14026940557)) (node (lf 3691307031) (lf 131952938975276) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3350935)) (node (node (lf 10671595675) (lf 116557293076564) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 16643981414) (lf 13624713411) (lf 13624713411)) (node (lf 14967038111) (lf 6272559592575707807752) (lf 14967038111) (lf 14967038111)) (lf 3391803)) (node (node (lf 10773348927598900822020) (lf 1053936877918584856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15772262603) (lf 9150422829054728552500) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458690218) (lf 8559964871516177481748) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1116994970222805016) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1008905279423381556) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 7010510428015306260502) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000834017446539126980612) (lf 810733704162213916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 7822257242551085383708) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076883) (lf 9150639005135377612858) (lf 51133264076883) (lf 51133264076883)) (lf 974903)) (node (node (lf 1220629) (lf 94564711235595) (lf 1220629) (lf 1220629)) (node (lf 34638710399003) (lf 128655075131446) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 131948912361572) (lf 16711885015) (lf 16711885015)) (lf 3211543)) (node (node (lf 10537312397) (lf 131950455947364) (lf 10537312397) (lf 10537312397)) (node (lf 954875284410613892) (lf 837764095402262572) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 8191102041038283653128) (lf 7181492323) (lf 7181492323)) (lf 3375437))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 123152013983768) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 8633913996089433210934) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107217) (lf 7969885235038023893014) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 647199) (lf 1116978478555529244) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 954848889755303964) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1053954470105104460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521933528)) (node (node (lf 7822230220957683957892) (lf 963869285632622644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102816283967642) (lf 13691043916) (lf 102816283967642) (lf 102816283967642)) (node (lf 120960373571738) (lf 1103473177566429196) (lf 120960373571738) (lf 120960373571738)) (lf 3211559)) (node (node (lf 14966579355) (lf 918820090991050776) (lf 14966579355) (lf 14966579355)) (node (lf 15638077639) (lf 8634040091381441675308) (lf 15638077639) (lf 15638077639)) (node (lf 65427854647335) (lf 7305577262904345001996) (lf 65427854647335) (lf 65427854647335)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 94560952975371) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 10469818396) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540220432) (lf 963870382661222454) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974931) (lf 7010528451209908797478) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 14228217940) (lf 1695919) (lf 1695919)) (node (lf 33538661720085) (lf 8855491083462813499420) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 116555078467668) (lf 122610110881943) (lf 122610110881943)) (lf 210014103650366)) (node (node (lf 13745439023113) (lf 1053944574500093963) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 136353804124246) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1103486372377247766) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 12013838499) (lf 819224) (lf 12013838499) (lf 12013838499)) (node (lf 972891882010476680) (lf 8264961099116549947444) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 58830516477995) (lf 8781343810401557757964) (lf 58830516477995) (lf 58830516477995)) (lf 3506533))) (node (node (node (lf 1188963496369373188) (lf 6711083019) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7449485359) (lf 7822230220953321111580) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 9150639002936354357302) (lf 132506252353681) (lf 132506252353681)) (node (lf 1108019663920054450) (lf 7969876242132420296752) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1450129) (lf 16643981319) (lf 1450129) (lf 1450129)) (node (lf 135802505322647) (lf 112162266251316) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1117010363385938006) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 10671579283) (lf 1080980466318344203) (lf 10671579283) (lf 10671579283)) (node (lf 15235342531) (lf 6862999537914772619308) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 7674512142180183867400) (lf 53332690018385) (lf 53332690018385)) (lf 3162431)) (node (node (lf 94569074278532) (lf 963869282075574296) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634004080183119200394) (lf 918833286875807796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 6125057704176870785044) (lf 16175177963) (lf 16175177963)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 963886874261880856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132620) (lf 98962892423220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080995317913600174) (lf 7969741119849947774998) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 95118293049477) (lf 837755296490422283) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 837755299443458076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51132995510293) (lf 8634031101774372962380) (lf 51132995510293) (lf 51132995510293)) (lf 16712130775)) (node (node (lf 46732801187861) (lf 1053936880133685292) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 1117021358502264934) (lf 16711950553) (lf 16711950553)) (lf 3326231)) (node (node (lf 2080595991) (lf 128651921014886) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504384708614) (lf 8265060173910305767468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731139018789) (lf 8191291192222633558024) (lf 57731139018789) (lf 57731139018789)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 85770966892555) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 128649974808600) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 918834386253217846) (lf 14966989007) (lf 14966989007)) (node (lf 132507057856689) (lf 8560262110191096102934) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187975) (lf 11543863340) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 8634040082585348653084) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 9150666036628746534988) (lf 52232775720983) (lf 52232775720983)) (lf 761917)) (node (node (lf 84022336846697872777953286) (lf 1053941275965161483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124061) (lf 117661971955796) (lf 4094124061) (lf 4094124061)) (node (lf 6510321741) (lf 1103503963892465676) (lf 6510321741) (lf 6510321741)) (lf 3326247)) (node (node (lf 1302685) (lf 85768752300056) (lf 1302685) (lf 1302685)) (node (lf 15637995657) (lf 8634085127377715462188) (lf 15637995657) (lf 15637995657)) (node (lf 62129454243941) (lf 8191020978444014092300) (lf 62129454243941) (lf 62129454243941)) (lf 3318163))) (node (node (node (lf 73735) (lf 100064618266648) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 6641602571436743295004) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 1008906378800791606) (lf 15101206735) (lf 15101206735)) (node (lf 679987) (lf 7969849215037097885734) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 102266124582956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631447) (lf 1053958868151615572) (lf 122609976631447) (lf 122609976631447)) (lf 17248952545)) (node (node (lf 5972893719) (lf 1080976068271767563) (lf 5972893719) (lf 5972893719)) (node (lf 2105535) (lf 131956428636256) (lf 2105535) (lf 2105535)) (node (lf 6510338135) (lf 1071978764957499486) (lf 6510338135) (lf 6510338135)) (lf 3424565)) (node (node (lf 15235080355) (lf 16643981336) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766004360) (lf 9150404814656219037748) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1630361895557480490) (lf 7969786150348663422988) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457383))) (node (node (node (lf 221195) (lf 128652189450264) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 8633886960198017777692) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 8265096210403906191418) (lf 5704933443) (lf 5704933443)) (node (lf 958549) (lf 8781695118660283990078) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 810742499986800684) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 12080414772) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769431) (lf 8855491115348650704982) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 1286173) (lf 1008923973604081750) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 810742497637990444) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 6272568599774962565128) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205)) (node (node (lf 1368103) (lf 1116991671687872536) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8265096207105371308084) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 8781388850795878055956) (lf 16175177901) (lf 16175177901)) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 100062403674136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249052440094493458500) (lf 9150539922645040398388) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584211051) (lf 6125012669280108625942) (lf 7584211051) (lf 7584211051))) (node (node (lf 1400971) (lf 136348770959384) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 7822239228152575868956) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9150548933142830039098) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 8560289158177139441734) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 918828887084204043) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 102266795671606) (lf 8120623157) (lf 8120623157)) (node (lf 66526426865689) (lf 1117015860944076896) (lf 66526426865689) (lf 66526426865689)) (lf 3162383)) (node (node (lf 10478164998020038606868) (lf 1117010363385823243) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13758931139) (lf 7527091331768779194412) (lf 13758931139) (lf 13758931139)) (node (lf 15101321425) (lf 7969669054559328321544) (lf 15101321425) (lf 15101321425)) (lf 3260743))) (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 1080980466318344216) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 1080962874132447284) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913457) (lf 7231979443291280621590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7526974222789667537028) (lf 1008892087498440732) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686383) (lf 8265060165114212745244) (lf 16174686383) (lf 16174686383)) (node (lf 121510330785941) (lf 1008918473562914892) (lf 121510330785941) (lf 121510330785941)) (lf 8121147497)) (node (node (lf 117108525670533) (lf 819754097288069172) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276715) (lf 128655343566906) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832722075) (lf 1103464381204840456) (lf 14832722075) (lf 14832722075)) (lf 3375389)) (node (node (lf 6375858207) (lf 1117021359777448042) (lf 6375858207) (lf 6375858207)) (node (lf 14430101703) (lf 954857685714108460) (lf 14430101703) (lf 14430101703)) (node (lf 57731273482311) (lf 5682263784414951669772) (lf 57731273482311) (lf 57731273482311)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 85770966892568) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 98966515908636) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972615) (lf 8265096208204882935862) (lf 14966972615) (lf 14966972615)) (node (lf 9445818464107210014928) (lf 8560036932408750424090) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1433739) (lf 12214951990) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 9150593952646429409308) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 8855401042256591503444) (lf 52232641372183) (lf 52232641372183)) (lf 2007277)) (node (node (lf 118209782145171) (lf 954863185889493046) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341815) (lf 131955623329876) (lf 4228341815) (lf 4228341815)) (node (lf 1843421) (lf 1103489670777962516) (lf 1843421) (lf 1843421)) (lf 3375405)) (node (node (lf 123155906789520) (lf 12080021528) (lf 123155906789520) (lf 123155906789520)) (node (lf 14564237449) (lf 1053936877919060012) (lf 14564237449) (lf 14564237449)) (node (lf 1621361843598311524) (lf 6272568601973985820684) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3473761))) (node (node (node (lf 1237127) (lf 116557561364504) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 8264916049926136627228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 100062404050998) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 8191291208715307974694) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 1106022) (lf 9731940489) (lf 9731940489)) (node (lf 3691405335) (lf 11543543852) (lf 3691405335) (lf 3691405335)) (node (lf 135804116066455) (lf 9150666041026793046100) (lf 135804116066455) (lf 135804116066455)) (lf 3252619)) (node (node (lf 10404098780955983101962) (lf 1008922874092453972) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033730115) (lf 16643981412) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 5534689829625983565832) (lf 123710025162959) (lf 123710025162959)) (lf 3227961)) (node (node (lf 55528894275619) (lf 963864884028997656) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 837768493582991412) (lf 13893214411) (lf 13893214411)) (node (lf 131407411962027) (lf 7305586274501646270484) (lf 131407411962027) (lf 131407411962027)) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 100066766635142) (lf 918836583665713176) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912724082885) (lf 8855401024664405458996) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 7010501420816051503126) (lf 7449960495) (lf 7449960495))) (node (node (lf 42334217805837) (lf 774704907143184412) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 8633895967397272535068) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 1080966172667314234) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 8781695132953935151192) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 963864884028997643) (lf 12013756563) (lf 12013756563)) (node (lf 171531867439128) (lf 123157516910646) (lf 171531867439128) (lf 171531867439128)) (node (lf 136903762043093) (lf 8855491120846208843872) (lf 136903762043093) (lf 136903762043093)) (lf 3293455)) (node (node (lf 10537361557) (lf 1117015860944044043) (lf 10537361557) (lf 10537361557)) (node (lf 13758931077) (lf 819749697026965548) (lf 13758931077) (lf 13758931077)) (node (lf 1859683) (lf 6272631650169745866760) (lf 1859683) (lf 1859683)) (lf 3195211))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 117654589980696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 9150666023434607001652) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792662138928) (lf 8191210135125922136086) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 253969) (lf 1053928081825431563) (lf 253969) (lf 253969)) (node (lf 16174686353) (lf 9150503880653881835548) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406084) (lf 112157031956556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445854497302812360920)) (node (node (lf 954848892909928580) (lf 954862086109429812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454634) (lf 117661435084876) (lf 104466155454634) (lf 104466155454634)) (node (lf 122060556353738) (lf 666609718516678668) (lf 122060556353738) (lf 122060556353738)) (lf 3195173)) (node (node (lf 1826975) (lf 810733698323546136) (lf 1826975) (lf 1826975)) (node (lf 15637995717) (lf 9150539918246993887276) (lf 15637995717) (lf 15637995717)) (node (lf 57731273252903) (lf 6493920523659648335884) (lf 57731273252903) (lf 57731273252903)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 1105944) (lf 11074117765) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 116558702215196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1712209) (lf 8855392018564662329398) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 7010510435711887654948) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1695879) (lf 13690830859) (lf 1695879) (lf 1695879)) (node (lf 4094074917) (lf 1116978477548732444) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748167) (lf 8634085149367948017748) (lf 119311441748167) (lf 119311441748167)) (lf 210014640652382)) (node (node (lf 963870385950048390) (lf 100064887095350) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819325103) (lf 14362132566) (lf 12819325103) (lf 12819325103)) (node (lf 15101305045) (lf 1103509461987557396) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 2886000675) (lf 14227767320) (lf 2886000675) (lf 2886000675)) (node (lf 15638077577) (lf 9150666019036560490540) (lf 15638077577) (lf 15638077577)) (node (lf 16644964585) (lf 6125012663782550487052) (lf 16644964585) (lf 16644964585)) (lf 3391845))) (node (node (node (lf 9739988966106397196292) (lf 123151744958475) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 9150359765465805717532) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 1053942375477198902) (lf 16175079633) (lf 16175079633)) (node (lf 1859795) (lf 7969786166841337839658) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 15704612970) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 136350985551916) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 117654590095446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 102814874558611) (lf 1053958870097805396) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 131957099724906) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 6493920521460625080328) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440955)) (node (node (lf 99517413499043) (lf 837768490630152216) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893198019) (lf 7822338320538517733428) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458493610) (lf 8781325800401094754324) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539307)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 954875276826345496) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 8634085131775761973300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436268750) (lf 7231871356900223533078) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 112709673787525) (lf 819740903148535836) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 7896044218846057807900) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (lf 7986798679)) (node (node (lf 29139004497941) (lf 94564845453319) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064422427) (lf 131953610063926) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272277) (lf 136347495743588) (lf 15101272277) (lf 15101272277)) (lf 3227927)) (node (node (lf 14832345237) (lf 131948912345099) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 837764095536480300) (lf 1630279) (lf 1630279)) (node (lf 15772442819) (lf 6494019600652427411464) (lf 15772442819) (lf 15772442819)) (lf 3391821))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 123152148201496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 8855274924974350483510) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363561) (lf 8191246163922941165590) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 647215) (lf 1116978477548142603) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 8634031075386093895708) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 1080976068271980620) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153058410180968664)) (node (node (lf 954862087519248516) (lf 1008905281637974068) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 855786745484361882) (lf 128656551526476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122059885199514) (lf 1103486371706159116) (lf 122059885199514) (lf 122059885199514)) (lf 3227943)) (node (node (lf 12819095703) (lf 954848888546885656) (lf 12819095703) (lf 12819095703)) (node (lf 14027382921) (lf 8855401020266358947884) (lf 14027382921) (lf 14027382921)) (node (lf 108203214782563847118798918) (lf 7453151215494289850380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 94567328481304) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 128653330300956) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716473473078771728) (lf 8634040096878999814198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974899) (lf 8560054953404329705510) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 14362402902) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 93091568025196665124454420) (lf 9150638988642703196188) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 1053958868151599188) (lf 135804250415303) (lf 135804250415303)) (lf 17249018097)) (node (node (lf 1677910037) (lf 954875280517398604) (lf 1677910037) (lf 1677910037)) (node (lf 105015911309471) (lf 15033204832) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832803997) (lf 1103475378200330276) (lf 14832803997) (lf 14832803997)) (lf 3326257)) (node (node (lf 15235063971) (lf 835608) (lf 15235063971) (lf 15235063971)) (node (lf 1044949476048404616) (lf 819754094939258932) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1630363545429098570) (lf 6272631652368769122316) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539301))) (node (node (node (lf 1188963496839159814) (lf 9060532248) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3154468903) (lf 8264952078723155656732) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 7822338323837052616762) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007157) (lf 8560181067388035842110) (lf 2007157) (lf 2007157))) (node (node (lf 1712273) (lf 16644104312) (lf 1712273) (lf 1712273)) (node (lf 135801968320663) (lf 116560312827956) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1053959967663243350) (lf 53332287348821) (lf 53332287348821)) (lf 3260681)) (node (node (lf 12550660251) (lf 1080980468130512980) (lf 12550660251) (lf 12550660251)) (node (lf 14161633475) (lf 7527082324569524437036) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800657) (lf 7969660047360073564168) (lf 53332555800657) (lf 53332555800657)) (lf 3309887)) (node (node (lf 98967120789636) (lf 98962757812248) (lf 98967120789636) (lf 98967120789636)) (node (lf 1679437) (lf 8633995059783214399540) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 6272631656766815633428) (lf 15906726093) (lf 15906726093)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 96218878664867) (lf 1008922871206674456) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854107422429315212) (lf 1053941275965554740) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436039342) (lf 8191102048734865047574) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112710479093893) (lf 954848891969896476) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 8633913981795782049820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632900) (lf 8855392030659290234956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 99516339626131) (lf 1080958476085461003) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 117660227125306) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454570708) (lf 1117024657037197414) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162395)) (node (node (lf 4228112411) (lf 1080992562489983082) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504854511622) (lf 918828888695078956) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13134604255219359170628) (lf 8560262102494514708488) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539277))) (node (node (node (lf 4630585349) (lf 1105931) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 136347495727128) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 918834386387435574) (lf 16040730831) (lf 16040730831)) (node (lf 132507057660081) (lf 8781623039076013375510) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 9150548916650155622428) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 8265105231896812109908) (lf 48934106488855) (lf 48934106488855)) (lf 208914994659388)) (node (node (lf 84023517438318590189256710) (lf 1080962875676033076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074925) (lf 123159530176596) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1103509461450686476) (lf 6510321693) (lf 6510321693)) (lf 3162411)) (node (node (lf 1843359) (lf 1053928081825431576) (lf 1843359) (lf 1843359)) (node (lf 14564335813) (lf 9150593961442522431532) (lf 14564335813) (lf 14564335813)) (node (lf 66527500755045) (lf 8559955859918876213260) (lf 66527500755045) (lf 66527500755045)) (lf 3342687))) (node (node (node (lf 188423) (lf 100064886702104) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 6715389547731715719196) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 1008906378935009334) (lf 16174948559) (lf 16174948559)) (node (lf 13651122103079349665842) (lf 8191210143922015158310) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 134152566636692) (lf 112161729380396) (lf 134152566636692) (lf 134152566636692)) (node (lf 118211661586583) (lf 1080980466318491732) (lf 118211661586583) (lf 118211661586583)) (lf 2105585)) (node (node (lf 1677893641) (lf 963886877550231636) (lf 1677893641) (lf 1677893641)) (node (lf 2105521) (lf 136354475212896) (lf 2105521) (lf 2105521)) (node (lf 6510338079) (lf 5460866824533992112136) (lf 6510338079) (lf 6510338079)) (lf 3473717)) (node (node (lf 12013887651) (lf 810742494416699416) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7527109350565335220276) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 8560262104693537964044) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3178857))) (node (node (node (lf 352267) (lf 131950455947288) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8855247889082935050268) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 954865382295502906) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 8781695121958818873412) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 810742500255236140) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 12080431156) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348761) (lf 9150639020528540401750) (lf 53332287348761) (lf 53332287348761)) (lf 3195149)) (node (node (lf 15944730714125) (lf 117656804704342) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 810742497772208172) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 7010438362724686807048) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973)) (node (node (lf 10846928735012479320070) (lf 954863182198259736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132727140421) (lf 954862083760619572) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906480301) (lf 6494019607249497178132) (lf 15906480301) (lf 15906480301)) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 1053942375476805656) (lf 100617059360931) (lf 100617059360931)) (node (lf 12249052440094493458444) (lf 963869283015376948) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856929871) (lf 6125057705276382412822) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1663115) (lf 10470088732) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 8264961085922410414108) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 1008908577824047162) (lf 1761491) (lf 1761491)) (node (lf 991351) (lf 8781650087062056714310) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 954857688062918700) (lf 10403111059) (lf 10403111059)) (node (lf 8120623129) (lf 112162400469046) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769369) (lf 1053965465221382240) (lf 66526963769369) (lf 66526963769369)) (lf 3211535)) (node (node (lf 10478164998020038606860) (lf 123152013983755) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14295802051) (lf 7822239236948668891180) (lf 14295802051) (lf 14295802051)) (node (lf 15101305049) (lf 8191029983444245594120) (lf 15101305049) (lf 15101305049)) (lf 3293511))) (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 1117009263874179096) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 1116991671688282164) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 7305766419586253045782) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 85770967482396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 918820092602056732) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 8634085144969901506636) (lf 117112149942421) (lf 117112149942421)) (lf 8121032793)) (node (node (lf 117110136348821) (lf 819754097556504628) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276699) (lf 131953878499386) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005387) (lf 1103473177297993736) (lf 14967005387) (lf 14967005387)) (lf 3473693)) (node (node (lf 1302683) (lf 1117024657037197323) (lf 1302683) (lf 1302683)) (node (lf 963883583311200390) (lf 954857685848326188) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61029942616135) (lf 6051198665889813790732) (lf 61029942616135) (lf 61029942616135)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 85763786211339) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 100066027552796) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 954863183272247350) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464107210014896) (lf 7231889373497756303386) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1695883) (lf 12483354682) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 85768752889884) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 9150548947436481200212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1941725)) (node (node (lf 118209782210711) (lf 963870385144250422) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341791) (lf 136353669906516) (lf 4228341791) (lf 4228341791)) (node (lf 1810645) (lf 1103490770289606676) (lf 1810645) (lf 1810645)) (lf 3457325)) (node (node (lf 1335331) (lf 12214255640) (lf 1335331) (lf 1335331)) (node (lf 15637979273) (lf 1080958476085936172) (lf 15637979273) (lf 15637979273)) (node (lf 1621361844068098150) (lf 6493929530858903093260) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490145))) (node (node (node (lf 1368199) (lf 117656804573208) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 774704904525938716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1053942375477182518) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 8560289140584953397286) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 835595) (lf 1187981) (lf 1187981)) (node (lf 4228309031) (lf 11543560236) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 1008923970986836054) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293443)) (node (node (lf 10404224882845061103626) (lf 116557293060180) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 15704342630) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162911) (lf 6051198663690790535176) (lf 123710025162911) (lf 123710025162911)) (lf 3277113)) (node (node (lf 55528894341157) (lf 1008900880973791256) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 8633913994989921583156) (lf 13758980291) (lf 13758980291)) (node (lf 131407411765419) (lf 7674521155976508391444) (lf 131407411765419) (lf 131407411765419)) (lf 3441003)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 100067236438150) (lf 954865381221548056) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912724082829) (lf 9150548929844295155764) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 7969732112650693017622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 80999653353768227677749252) (lf 810733703893778460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8855256896282189807644) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 1116994970223149114) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 8781695136252470034526) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 963864887586111532) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 12214632502) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 9150639026026098540640) (lf 15101272279) (lf 15101272279)) (lf 3326223)) (node (node (lf 10537361549) (lf 1117015862219309152) (lf 10537361549) (lf 10537361549)) (node (lf 14295801989) (lf 8633895976193365557292) (lf 14295801989) (lf 14295801989)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (lf 3244363))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1080981565829988376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 7822257256844736544822) (lf 7449731147) (lf 7449731147)) (node (lf 1657386792259289136) (lf 8560145016600784257046) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 385041) (lf 1053928084040663068) (lf 385041) (lf 385041)) (node (lf 1080961229026328720) (lf 8265096193911231774748) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834406036) (lf 1053954470105088076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153058410315284712)) (node (node (lf 954862087519248530) (lf 954862086377865268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 104466155454618) (lf 123158993305676) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060556353690) (lf 1103463281961631756) (lf 122060556353690) (lf 122060556353690)) (lf 3227941)) (node (node (lf 10671579287) (lf 819740897712504856) (lf 10671579287) (lf 10671579287)) (node (lf 13356277897) (lf 963864884968865836) (lf 13356277897) (lf 13356277897)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 196619) (lf 13221601413) (lf 13221601413)) (node (lf 11068316686594672459788) (lf 123155772080156) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192781) (lf 9150539923744552026166) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818463007429755056) (lf 7969759141945038684196) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1433759) (lf 13691347020) (lf 1433759) (lf 1433759)) (node (lf 4094074901) (lf 1053928081826037788) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748119) (lf 8855446078252865290324) (lf 119311441748119) (lf 119311441748119)) (lf 210014640652350)) (node (node (lf 963870386419851398) (lf 1053942377691824182) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819325087) (lf 128657222615126) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 1103512760522489876) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 11208532131) (lf 14362001432) (lf 11208532131) (lf 11208532131)) (node (lf 15638143113) (lf 7822239241346715402292) (lf 15638143113) (lf 15638143113)) (node (lf 1925227) (lf 6272586616372495335436) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 123154631229464) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 6862999529118679597084) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1080963973644075062) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 8781505956480817807402) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 16107233392) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1053959967663226966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178761)) (node (node (lf 10537361555) (lf 1053958868151468043) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 136355146301546) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7010429355525432049672) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 99517413499013) (lf 918833285130780696) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772278987) (lf 8265060178308352278580) (lf 15772278987) (lf 15772278987)) (node (lf 1062978719843958954) (lf 8191048004439824875540) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 112156897542168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 8855446060660679245876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131957436268718) (lf 7305658333195195957270) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 112710479126669) (lf 819740897712504843) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 8264979100320919928860) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51133264076869) (lf 954875277900152908) (lf 51133264076869) (lf 51133264076869)) (lf 7986798647)) (node (node (lf 46731190542357) (lf 94567328956460) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 136351656640566) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930389) (lf 1117021358502264932) (lf 136904298930389) (lf 136904298930389)) (lf 3277079)) (node (node (lf 990878240020267148) (lf 136347495727115) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027664488512300269574) (lf 9150422824656682041388) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772442787) (lf 8781505937789120135176) (lf 15772442787) (lf 15772442787)) (lf 3440973))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1053965465221333016) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 7822338321638029361206) (lf 14027448523) (lf 14027448523)) (node (lf 132507192074449) (lf 8191291199919214952470) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370723245044590002182) (lf 11543830572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 8855392004271011168284) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1117004865827815500) (lf 1761367) (lf 1761367)) (lf 958557)) (node (node (lf 30238650343447) (lf 98965107015732) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 131955086458956) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 1103490769752735756) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 14966579351) (lf 1008892084880637976) (lf 14966579351) (lf 14966579351)) (node (lf 15638143175) (lf 9150548925446248644652) (lf 15638143175) (lf 15638143175)) (node (lf 108203214782563847118798886) (lf 7674512144379207122956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 98965106622488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 131951865233436) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 8855401025763917086774) (lf 14027448525) (lf 14027448525)) (node (lf 811091) (lf 8781442903887011250214) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 14362435670) (lf 1187857) (lf 1187857)) (node (lf 134152566751396) (lf 98967589650476) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441649815) (lf 1080980466318475348) (lf 119311441649815) (lf 119311441649815)) (lf 17249018081)) (node (node (lf 1677910025) (lf 112156897542155) (lf 1677910025) (lf 1677910025)) (node (lf 860289795624386718) (lf 15033221216) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832738461) (lf 1103509463061299236) (lf 14832738461) (lf 14832738461)) (lf 3375413)) (node (node (lf 11476983971) (lf 15704342552) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874094915720) (lf 819754095073476660) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1630363545429098538) (lf 7969732107153134878732) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359079))) (node (node (node (lf 79174032212100) (lf 9328967704) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 810733701544968220) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 8265060181606887161914) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 8781541996272953114686) (lf 991349) (lf 991349))) (node (node (lf 14027202705) (lf 16643981323) (lf 14027202705) (lf 14027202705)) (node (lf 855784546461073558) (lf 117659824472116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 1080981565830119510) (lf 66526426882133) (lf 66526426882133)) (lf 3293449)) (node (node (lf 12550627475) (lf 1117009264881107028) (lf 12550627475) (lf 12550627475)) (node (lf 15235375299) (lf 7822230229749414133804) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 8781316786604770230280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 810742502000967812) (lf 98962892029976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 9150503893848021368884) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 6493992585651732906004) (lf 15906726061) (lf 15906726061)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 116554944118808) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 1080962874132430900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344681134) (lf 8781397859094644441110) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 112711552835717) (lf 954848888546885643) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369155862660497424) (lf 8855274910680699322396) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 102762974726248130400632852) (lf 9150539935839179931724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871)) (node (node (lf 117108525670547) (lf 1116987274648551468) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455804051498) (lf 123157785346106) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14967087307) (lf 9150666053121420951658) (lf 14967087307) (lf 14967087307)) (lf 3195163)) (node (node (lf 6375596059) (lf 1080992560946429963) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 918828888829296684) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604255219359170596) (lf 8560289124092278980616) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 98965106622475) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 136347495743512) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893198023) (lf 8633995060882726027318) (lf 13893198023) (lf 13893198023)) (node (lf 141303419314353) (lf 8560289131788860375062) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1433745) (lf 12080021515) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 1008892085149630492) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 963886875201421396) (lf 52232641470535) (lf 52232641470535)) (lf 2105589)) (node (node (lf 84023517546404981246148614) (lf 1116991672695062580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074909) (lf 14227898452) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1103472078591655956) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 1286289) (lf 1080949679992307736) (lf 1286289) (lf 1286289)) (node (lf 15638077637) (lf 94564845912108) (lf 15638077637) (lf 15638077637)) (node (lf 66528037642343) (lf 8781316788803793485836) (lf 66528037642343) (lf 66528037642343)) (lf 3375457))) (node (node (node (lf 319495) (lf 102263641554968) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 6862963500321660567580) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353743) (lf 8634085132875273601078) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023669) (lf 8560145025396877279270) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 1106020) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1117009263874326612) (lf 135804653068487) (lf 135804653068487)) (lf 2105569)) (node (node (lf 5972893717) (lf 963886877818667092) (lf 5972893717) (lf 5972893717)) (node (lf 17181425840) (lf 835684) (lf 17181425840) (lf 17181425840)) (node (lf 12913153249393488019486) (lf 6051162634893771505672) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506485)) (node (node (lf 15235113123) (lf 837764092583575576) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 7822257255745224917044) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407546245347) (lf 6124994653782087483412) (lf 131407546245347) (lf 131407546245347)) (lf 3309929))) (node (node (node (lf 614411) (lf 131948911722507) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 9150395794262824747036) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 8634031091878768312378) (lf 14430150867) (lf 14430150867)) (node (lf 2040053) (lf 8191291226307494019142) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 819749693805658123) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220062870) (lf 128654940913716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882073) (lf 123152148234336) (lf 66526426882073) (lf 66526426882073)) (lf 3244301)) (node (node (lf 33537051025421) (lf 1053959967663112203) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953868503918561476612) (lf 8633886968994110799916) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401323098192) (lf 7305586267904576503816) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162439)) (node (node (lf 10847144907794593103878) (lf 963870381587218456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 954862083894837300) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218401956012) (lf 7674611227969055965204) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 1080963973643681816) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249052438445024641036) (lf 963869283149594676) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584211047) (lf 6272631657866327261206) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 10470121500) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 819740900799725596) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 8634085135074296856634) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 8560289163674697580624) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 954857684640038923) (lf 12013723795) (lf 12013723795)) (node (lf 8120606745) (lf 116560447045686) (lf 8120606745) (lf 8120606745)) (node (lf 123709622509781) (lf 1080987063388258400) (lf 123709622509781) (lf 123709622509781)) (lf 3244303)) (node (node (lf 85837127663780156267462668) (lf 123154362843232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747289283) (lf 8264961094718503436332) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101272273) (lf 8559964864919107715080) (lf 15101272273) (lf 15101272273)) (lf 3342663))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 102816082649251) (lf 1008923970718318616) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 8855491096656953032756) (lf 7449747535) (lf 7449747535)) (node (lf 62129454063665) (lf 7674701301061115166742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 85768618082315) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686381) (lf 918820092736274460) (lf 16174686381) (lf 16174686381)) (node (lf 121510599237829) (lf 8855446073854818779212) (lf 121510599237829) (lf 121510599237829)) (lf 13872496543863466164312)) (node (node (lf 117110136283269) (lf 837768490630152203) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 136351925076026) (lf 105015911211163) (lf 105015911211163)) (node (lf 14966939803) (lf 1103486371437723656) (lf 14966939803) (lf 14966939803)) (lf 3490077)) (node (node (lf 1302679) (lf 10469212184) (lf 1302679) (lf 1302679)) (node (lf 14027382981) (lf 8634031084182186917932) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616103) (lf 6124985642184786214924) (lf 61029942616103) (lf 61029942616103)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 85771235328024) (lf 13221568645) (lf 13221568645)) (node (lf 33538124849165) (lf 102265050841116) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 954863183406465078) (lf 16040845519) (lf 16040845519)) (node (lf 8892402629997261095088) (lf 7674611231267590848538) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302663) (lf 12483387450) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1053928081826021404) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1008922871475208276) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140753864851676)) (node (node (lf 819742003734659206) (lf 1008906381418037302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 123159664394326) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810637) (lf 1103496267847827476) (lf 1810637) (lf 1810637)) (lf 3506477)) (node (node (lf 2617548835) (lf 12482723864) (lf 2617548835) (lf 2617548835)) (node (lf 15638143185) (lf 1116987273641771052) (lf 15638143185) (lf 15638143185)) (node (lf 1621361844068098148) (lf 7010438364923710062604) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3514795))) (node (node (node (lf 1630343) (lf 117657073008664) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 774704904660156444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 1080963973644058678) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 8781650069469870669862) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1138790) (lf 11879456909) (lf 11879456909)) (node (lf 4228309015) (lf 128654404042796) (lf 4228309015) (lf 4228309015)) (node (lf 8191327264458147414166) (lf 8634085150467459645526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163)) (node (node (lf 102815008792731) (lf 116554944118795) (lf 102815008792731) (lf 102815008792731)) (node (lf 13356277955) (lf 16107044966) (lf 13356277955) (lf 13356277955)) (node (lf 14967038159) (lf 6124985639985762959368) (lf 14967038159) (lf 14967038159)) (lf 3359035)) (node (node (lf 10773132750418740527108) (lf 94564711235608) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206375243971) (lf 8855274923874838855732) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690250) (lf 7969669061156398088212) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 1008908577555300376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 1008905279289163828) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090831) (lf 6272640665065582018582) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000833945388945089052676) (lf 810733698323546123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8855491099955487916090) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 1008900880973791243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399019) (lf 12214648886) (lf 34638710399019) (lf 34638710399019)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (lf 3162391)) (node (node (lf 86322065875085) (lf 128649974808587) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 9150404810258172526636) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 7010510420318724866056) (lf 7181475939) (lf 7181475939)) (lf 3342667))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 1117010363385823256) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 8264979114614571089974) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107241) (lf 8781505945485701529622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 647185) (lf 1080949681536499740) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 954848889621086236) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1117004865827799116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153058410315284696)) (node (node (lf 954862087049461892) (lf 963869285364187188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104466155389082) (lf 13691027532) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060556288154) (lf 1103464381473275916) (lf 122060556288154) (lf 122060556288154)) (lf 3162407)) (node (node (lf 12819095707) (lf 837755296490422296) (lf 12819095707) (lf 12819095707)) (node (lf 14564335815) (lf 963864885103083564) (lf 14564335815) (lf 14564335815)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 1138712) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 10469802012) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 963870382527004726) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 1116978477548748828) (lf 3557072917) (lf 3557072917)) (node (lf 122610110881991) (lf 9150593983432754987092) (lf 122610110881991) (lf 122610110881991)) (lf 210014640521278)) (node (node (lf 7896026205551422750854) (lf 1116992772206690358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 131955757547606) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 747680009367633942) (lf 15101304989) (lf 15101304989)) (lf 3244337)) (node (node (lf 11476967587) (lf 15033171992) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874766020804) (lf 7896026217641687826484) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 1188959098322862084) (lf 9060515864) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228259887) (lf 7527082315773431414812) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 8855491097756464660534) (lf 16174948497) (lf 16174948497)) (node (lf 1728691) (lf 8560262121186212380714) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 16107266160) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1080981565830103126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)) (node (node (lf 12550643867) (lf 1053958870366240852) (lf 12550643867) (lf 12550643867)) (node (lf 13624729795) (lf 136355548954736) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051161) (lf 7305577260705321746440) (lf 53332690051161) (lf 53332690051161)) (lf 3522875)) (node (node (lf 98967590576290) (lf 954862082686615576) (lf 98967590576290) (lf 98967590576290)) (node (lf 15772246211) (lf 918833286741590068) (lf 15772246211) (lf 15772246211)) (node (lf 1071985919098699946) (lf 8781343814799604269076) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1053954470104891416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 9150593965840568942644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913600174) (lf 7674593214670058078230) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 112711552868493) (lf 819740903416971292) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369155862660497452) (lf 837755299309240348) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 51133264076821) (lf 954875278034370636) (lf 51133264076821) (lf 51133264076821)) (lf 7986667575)) (node (node (lf 46732801155093) (lf 1053936877918584843) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 112162668904506) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885013) (lf 1117024657037197412) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 1302559) (lf 136348770959460) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 7822338316140471222316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128658095751330) (lf 8191246156226359771144) (lf 128658095751330) (lf 128658095751330)) (lf 3457357))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1117015860944044056) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 8265060179407863906358) (lf 14027448519) (lf 14027448519)) (node (lf 132507192074417) (lf 8191327228716233981974) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187979) (lf 11543085067) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 9150539909450900865052) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 9150639015030982262860) (lf 52232775721031) (lf 52232775721031)) (lf 958525)) (node (node (lf 47832447000599) (lf 1053941277911760948) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 136353133035596) (lf 4094124077) (lf 4094124077)) (node (lf 6510321749) (lf 1103496267310956556) (lf 6510321749) (lf 6510321749)) (lf 3309863)) (node (node (lf 14966841503) (lf 85768618082328) (lf 14966841503) (lf 14966841503)) (node (lf 14564253833) (lf 1008900881242652716) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 7969660049559096819724) (lf 1908841) (lf 1908841)) (lf 3277151))) (node (node (node (lf 1105927) (lf 98965375057944) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 136349911810076) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595533) (lf 9150548930943806783542) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 7305766428382346068006) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 134152566751380) (lf 100067101294636) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976631495) (lf 1117009263874310228) (lf 122609976631495) (lf 122609976631495)) (lf 2105593)) (node (node (lf 48929945346057) (lf 1053954470104891403) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564849) (lf 128657893703776) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 1103509463866605616) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 12013854883) (lf 16107044888) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874766020744) (lf 8633895980591412068404) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1630363545428901930) (lf 7969759128750899150860) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424615))) (node (node (node (lf 106507) (lf 128649974185995) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 810733701679185948) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 918836585410691130) (lf 5839167571) (lf 5839167571)) (node (lf 958565) (lf 8781650082664010203198) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 123157382692916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603545) (lf 1117010363385954390) (lf 48934106603545) (lf 48934106603545)) (lf 3326217)) (node (node (lf 6862900449933387776138) (lf 1008923973335646294) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8338874188302428700867) (lf 8264952087519248678956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457348696) (lf 6124994647185017716744) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 98967590576260) (lf 1080962874132037656) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535388921869) (lf 7896161325630509187124) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 7305649324896429572116) (lf 16175177933) (lf 16175177933)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 116555078336536) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1116991671688265780) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 6494019608349008805910) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 9150422815860589019164) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726246480931749908) (lf 963882477154910284) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136356019486902)) (node (node (lf 117110136283283) (lf 1116987273641295883) (lf 117110136283283) (lf 117110136283283)) (node (lf 11584834534455804051482) (lf 12483067962) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967087259) (lf 1103458883646619656) (lf 14967087259) (lf 14967087259)) (lf 3277083)) (node (node (lf 4228112407) (lf 1117021359509012586) (lf 4228112407) (lf 4228112407)) (node (lf 13893165251) (lf 8633995055385167888428) (lf 13893165251) (lf 13893165251)) (node (lf 13134604253569890156580) (lf 8781695088973470040072) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 123154362793995) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1117024657037197336) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 9150503894947532996662) (lf 14966972619) (lf 14966972619)) (node (lf 132506789224625) (lf 8781695096670051434518) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695889) (lf 12080734260) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 1008892085283848220) (lf 12550856883) (lf 12550856883)) (node (lf 47834326425623) (lf 963886875335639124) (lf 47834326425623) (lf 47834326425623)) (lf 2105581)) (node (node (lf 84023517546408279848181766) (lf 1116991672963498036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094009373) (lf 14227914836) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1103473178103300116) (lf 6241820701) (lf 6241820701)) (lf 3244331)) (node (node (lf 1843357) (lf 1116978477548142616) (lf 1843357) (lf 1843357)) (node (lf 14027366537) (lf 1053936877919043628) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642341) (lf 6051207673089068548108) (lf 66528037642341) (lf 66528037642341)) (lf 3408225))) (node (node (node (lf 581639) (lf 116557292929048) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 7527046286976412385308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206733) (lf 8855446061760190873654) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 8781505954281794551846) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 819211) (lf 5435957257) (lf 5435957257)) (node (lf 4228309043) (lf 117659287601196) (lf 4228309043) (lf 4228309043)) (node (lf 122609976533143) (lf 8855491114249139077204) (lf 122609976533143) (lf 122609976533143)) (lf 3187075)) (node (node (lf 5972893705) (lf 1008922873824018516) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 15704342628) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 6272523563778688778248) (lf 15101321431) (lf 15101321431)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 918828887084204056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 8264979113515059462196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900137643) (lf 6493929535256949604372) (lf 130307900137643) (lf 130307900137643)) (lf 3342697))) (node (node (node (lf 1155211) (lf 131950724382744) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 6863008536317934354460) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 8855392020763685584954) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 8781587036667273412678) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 837764092583575563) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 1053965465221365856) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 33537050976269) (lf 1053959969877868630) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 9150395803058917769260) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321437) (lf 7453160220494521352200) (lf 15101321437) (lf 15101321437)) (lf 3211591)) (node (node (lf 10847144912192639614982) (lf 1008906378532012056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132727140365) (lf 8634031088580233429044) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 8781415872393642328084) (lf 1957999) (lf 1957999)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p32858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c23b9c7b90ee53e8e06e8fa29fdf1b041ae473785d21cda3c7c7750f1d3b460228ed09fdb1184209471b90321c6a7f5c02f07213fa604081b11fb93f9e0d380d29fcb00c41c84fe3839a07c27c4cf8904313f863488ea49f930a2c30e470980ba3f2205ac70901693f7e07a843701a53f7607a8fdb8872034a37cc6f901213f660a3801b00e93f5e31284509fab1df437646e980b201f43748f6a9d9b01647664fd38c4a0a727e8c3651f551c1638280b49e5709cc7954fcf8a823a927e6c77f0f17206c3c54fcb810609fc0694fc985ca080a381c059016a1c0c40c86ed00de00147964fc78552034a7e2c0f103853f0e02c8fc29eaf18947df4781816a3d5c09d4707816a1c0c383881910161bb43c083951f87001c0374fc181e23ef27dfcb670c122daa7dec0650502034a7ddc0f101a53ee617587369f6f0bac7c14fb588c6034a7d9c03701213ec67c2873e9d9b0a747668f2a9ed7108402c8f6a9f5f187c14e4f359e6a02d27d6c0e501a51c3638680b49f57173c1f04fa99f0a1e82371c0590dc53e9e38180b48de31bc4405874f053901ce02c80729f4b02d438188190dda01ba796cf2d03f93e8e0aa87369ecb3b3414e48039042200c32d406b80b201aa7aacf850e9d01ae01c806a80db01640364f3d80b200ec036473780b23d543dc873703f6003c0028f3c9eab016437a87171ec91c167aa82008dc318fc1564015802a02d438286e08e831ee43a04fa1850a18727cfc063036a13440a4477b90161dea3c3c7750f0d1be637c80b49f3b0a14321408d80b2035c046806d1f373e1437e4f9981f604e2790c0651e41085603d82148ed320843b44f979f2e044c08b8ab29f2f288408c89ba8dcb1d0400a87b90dc9081e14082069f2b1aec4078821103d3d7e05d80c71ebd3c861408f209023204c408470b8e1602d27c9c821066a0acc3b4831e9f231ecc3e388348f4f20843d34f8f8d1e15643674f8d856a0d0c18f4f2581ca3c92415c82d10563c5203ac0eb00e93e2e21d80d29f1302d4382873c8e77206439d40e381c601d27c3c1cb0b5e080a399c80b0e653e1640586f09f07016c05a8f5702811d9e41687669e8f033c1aa46df842e1cec36f8f469f031cf47b082988df7206c37d4ea58cb61aec75288009eff3dec3674f7d8cea3c547bdc6bb1d4a20aa7bcce950f913dde2ce8f378cb63cdc3e44f6d80f601740e58f6d042e1cc47bac81b0e793d567aa87329ea301747b646f98e06206437c472f8c062f12374c787016a1ba438646e78e5e1cdc36f86e70dda1e147a84f738e0e02d2371c0b50e061c1c36f86e30dda1e047a8cf5100dd3dc640587809edf1cdc3dc87849edb072c0fe4f6b86ca0e5a7b4c36509860e727b3c1551e991c4e02d80dd02aa02d438187070dbe1b8c37687131ecb01ac001813885370a6c05a4f63811a0a5437d8f6190361d327afc04300e93d76042843501a53d4e7a980b49eb7202c3894f598c06275a7abc7131eab202c3834f538e123b1c09c429b8e160a6c3a8c6e70ea13d4600383969e9f18245bd4f2580fe0644792470f90321c3a7a6c06b1e4f02d479386ec8e3f1fbc38f4f4b83ca2d7a79ccf390e5d3d260cc81389e8f1d2c14a4f4590321cba7a1c06100e91c7640d871c8efb20643be4f41816a1c74382c81b0e093cd679a870a9e7f03f40a347158e2a1fbc39a4f3d827201ac79dc70f1e7320643764f37905a20020fbc08303ed3cd60fd8f338dce1cda798c28d05f53cbe41787e390421f8a796c737016a1b9c38541f7851208ba0f7c1ef003a07da795c1cb03f53ca614a80b50e963c9e40c87029e4b01240504f23817a0d52790c1cd040d3c7e032828d039a08223fdc62b0dd71bac3fd4f1d8d0a1b3474bce970d4d3c6e33f83890aa212aa75ecebd0ecd1abe33f850b0d5d3c660eb81d90ce13c5e29d85769e2b1a14367475790421d5a789c681056e0b5a788c0d10ad53c3e2888f0d8d363bea785ceff0aed3c2675d80329e0f15dc33c84770f821ea424e4f05809607c2781c6910d9d3c062e486429dff1e9c41087be9d7b20b43aa47598d763af43ac4efd8d32144477dc6d71df319f43574805900a196a77bc4690c911ea640987a89deb10e407980d29de719f42e486aa9de31e943d7c82d0f5d3bbe196832f058a08b2776c8130eb13bae15582a301a53ba6016802f0b2d3b9e0ee828b04593b9634b84fb026e131a771c65f1d4d3b86144822a9dbf0a1c1164edd8be6151c1f484129db71b2c314882b105a1fd276cc5751daf204440987c09dab0cb41988083039e0a241164ed389be135c0874ed180c203b403a42d58d020b52359c6d50d653b3e094802d03e53b3639788190e951dc640c87709d9702fc06781c29d931e0c763c7ef0e293b1615c82d49d87031406580329d8319dc2d08ebf8d761f3475ec81310453aee0e881d30ce13ae622380d29d6f1b5c35947b590321ed275ac0fd02553ace2a6841c9d6314643594eaf8cfa1aca276c2850c35139e276866709cd15fe0d581c30dba15fc3634ead874e139a755c5fb1d531984753c5550d8d3a96416881c9d4707541154ea1901e1f2e41087ca9d3f092474ec6bb0e8a1ff44124e9b8cc23a662fd846d8a9a1b1a22cc45908da034a74bc80d1d2b20b44154e938902120c0194e9183aa0a1c1074e8f8a72100a353c6750d4d) (ReplayFast.packedGroup 6 0x1c9c41250af82de14b2856c7a9093942ae3bc879ea1531b6c36350a786f2166a852c7e11039428e20e844b0af93f1e23f852a85430a847e350a18cba1b1a84fc119030d42763a4824aa13716fc35350998a261622391c7670e45425e40e82b30ece0c827cacf950d4d4256112909385720caa848c2b30641423e28b8ef2a11b073c116508580fa01dc842508b80fa01ec8415089824a0b6a843c8110fc942162268404a107163c2ec50818dba1b1a83fc07900fa01dc2a08181080a1e5c392507d80ba1e147b88f331ee6002c0fe507b80fa10b43e34fad80fe3eb283cc5470a6141de2da87d9100d41d61b29073872e3f567ea806e9deb06ac77a481b80b6130c40d8ec9028141c634081f2a0df00ec836c0dd00dd3fde0828ff6a0d7159c242852aa0d306b40828176a0cf17ec20d506580a607c40f78031024a0e42831c6210b4a1832830c2e70271417e08582b902ed41760cf82eb0271416e24285430abe14aa82cc0ff034a062c0bb505783de07c415d82d68123036c01e83fd012104360bb810d0a553e0611b81c91f013cd603c805d04f2066c79a505589720502829c03900dd3fe62ca8ff8a0a3165c338425d81e23c940c8804904ba0964051902d0aa219fc81e504f8aa61b1a826c2eb1ff5412e3c383949f1301ec13a83191f113ce679c81fc81c70bac071871503f5412615b82d4a08f110c1d250458eb20b4a821c0630366034a820c6ed1e8a3f9a81fc6f70f46114a0dac1b5028d40f61ad86c6a07717cc2f6503980363d0a81bc2850c6e0ab27f3c2e51e5519060318fe68c77190431d86c6a06b16342cf50338aa21b1a818c34d01a540be14181b71fb93ae60db8eb8a05b04ac099810105a940ae284847d1e3540a61b08394a04f183c069502580260e5a811c4472021408616e8200a03f09b42d386230c193ae61488eb8a03b17c42f6501b8eca1cd280cc2e91e91405e159831c811f0ff404750159d7607c21c0c1fd0e621ce43bc87870fbe0e041cc84f50b85404e2618140a0230a4430d500f86ce0e927b0c26b00f63d82806c29106a9402e25a83a4a01316ac7678f50a00f0d841cb5005886e0e92801c46b0c9940061488fff888a034a7fec4610c993e061358f81042d3f7e2f986c696d717cc2fb8b6a9fb31ecc32d4fd18e82085a7d9c5f504c51b7e03d82370dbd3ec614a8ecd0e9d3eae7d8806e8dbf072436f436b86da0dac3384fa780da3cec7a4473f8da63aba396c3590d8d079e0f3872d0e7d3e1e07580431e853db64128f698f8a15d27b1c79910493cb60228f429d3301240c88e9885fb052434e82f685eb0bd433482fc9d9f3dbc1cb430b8d4a0c2a766cf8500dd1b7e13586de9d6301dc7b146f980ee1be2747c05d1e591c1602e87048dd310a4374482d84da3b32373c05f0dcd20a6137829c904f01f47d5482180fa3f4240fc05f1f0d206e2158f68811b01dc0464819809e3b3a409c0671fbd202e03b8fb2900b09cc7b648018cfa3ac2037c05900dd01c602c80708b3f19dc2cf41fb80ba07ea048c0770121085e03d821682c701e40b1416580f205921ccc05f07310e5e02f839687bf01f41ef439580be0e521cec05f07390e6e02f839a83ff01740ff420380ba080a0fec05d03f9080602e82008283016c0a0413b80b604ea09ec05b027904fe02d813e8273016c09c43dd80fa0f72047c077011d1ff62268e8e85a719ec16944a18cf2128224fc679093d127633c849c843301ec10c43e180fa0f8224dc6790935168633b85a08b3719dc2cd459d8cee16723f9c67d1fb11fc640988048faf204c3eb47b190261ec23e6c8130f991fb6410881e8f2720843c9476390161d8a396c80b0e591f1e40c8fa68f1320643f6477790321e223b7c7770edd1d7e3bb875e8e931ddc3a447298eee1ca23e2c7c70f891ece3e387b28f5b1f1c3d647998f8e1e62393c7c70e4d1f9e3fe87e68fb31ff43ec47978ffa1e5a3e7c7fd0f9d1fbe41688008fc320b43f047d5905a1f523bac7750fe51f7e3ba87de8f771dd43dd47a38eea1e8a3dcc7b90fe11f763dc87dc8f6f1fbc3db47658fde1d923bcc81b0ef11cae40d872a8d7720a435d4825904e1aea40fc81f0d75207640e86ba9047209435d480990461aea32dc8090cb5201e403865a9003200432d4ffb8632066c13a83469e5701747954f4981f6016c7a4420780ca081a03ac06100e91abe34c86ae9dcf020c7734edf81063b7a770c0831dc13bce3698ef28d6719f43594eb78cfa3ada054c07f0151029603f80a485b31a0416c43f1810a0fc2107c065041d082e032820a84130194104420d80ca0832119c083046508ae041822a845b020c116422f810608ba751c0831d4508c604182308d5719f435544ad8cfe12b20a3c063028d0536031814c829f018c0a740a380fe028a050c07f0141029e03f80a68297018c0a5414980c60522259c67f096512be33f84ae895719fc25544b18cfe12c216bc68105ad0b6e34082da8d5b19f435646b18cfa1ac20bbc08102ed3b163408ec49d2301947484f3f834e018c79f4ff98b2600ca3a2c7fd0e893a66072807f0146028474c81c29fef018c0d381469fb3144434c86aa9f33018c0d38fd89ec308ec36f473d9ec21cf274cc6dd1d31038e0cd805d05d63e62020c04100c2038a7fac1ab0b02070a1d2c06707493fce2b58ff1890a)) (q (ReplayFast.packedGroup 6 0x31406088f71186239c36b869912e623541aa861d0686181c4008e2f0f66236a484c6d70d5922b601b86f891173ce403744c5898a231a429c2e71c951ece06280c1096a15642b582e71ced1abe71782e51c39131646186af0dba06fc26287b3128622b448688531df225cc48a891890a7222c04280810a2a24244298477231a155c2c2852e922b17348b980c50186030448a861d06aa18241a18e2f05d2397a456c6dd128606fc8b980c30182020c4b18979115a084c1aa83431299258e36e834312c6084c4b7897990b625ce06280c3010a020c33291a692df1ecc042808112fe215c2a1852f0a6225bc2ab8475231a21e24b1c94322e6030c060808306aa25324a9c53f022a463a4a6ce5105d238824a3c1e5049124c629b867922ed131626288f68d5f131447b86d710da230c4a3894d23521abc486897912ba0cdc498850110cd24c629b8679110d1abe36b807f0102154c3578195024a219c1808930929b155c8d591a89297163433b8ea4928f46a48d688c3096a250c8b980c5018603041aa856b0686251671582e91cb5250e0618029041d225e2268f6c910f44e42bb486d8a22438242dc5191df11ece28790e0898b0214040867511720cdc42d886d110e225c4a38857128614fc2a1905b0a5e14c44a2855708ea1a2427a919d103a1fb43d98e95101e131436586a70b4a252a44fc54d113d221e42b88b910b621b48d988870cea030c060894d2326258c8bb8355068625cc2a0889f12a525ce2e680c50186020c4b986191cd945de15a9176a3270ad429f867522ef0d0c8b2494d90b6236c45c885b10da46cc4438337010a02044a6896f2336254c2a091770a5d253645c885b10da46cc4438337010a020429f91930a5e25348d251939172216c43691b3110e466c46686750a7e0cdc35d8729003202140138081011614c4337818902560b5c8c951b59d2a1b328cdc08500fe17cc8cd51b390b6150c46d486d837e21b44a351b18cb645e63d6849aa2eb1eb432d486d860a21b242dc8b922f245d442d51af8aaa10628bac305109d216e2b683370cea225c42d9175128614dc41287c50a6e15dc8d6c55723571524492c085010214ba42dc07f0102154c0ca812510b60c1c49251a9818202dc0e151a58aae3df28bcd1792349469e2f685ef0be2186a8d2c85711a1468e2ff86cca2f322e429d84ff233a1eb400c91792346194424e811120ae0b6a8d1c8e10a7613fc19b86750fda203c35385bb11cd46863f6880f233f1a14353519d866e19d4412489f8bee227a8cdc45f083146663e7875aa30f01fc04182a7230d465e0888194a32b152c28390c2a327215c42351918116462e35d8729030d24b645f81e511c1227e042807f08ca1062448c58f0b39215e04280810a8a462a423c8471122215c08c886291230454089892c908f211c4488117113d463e23b84f70939463629f8697026e13dc08a84c71de212728c5c47f0a61462641186eb0c51461e2fc8262a30b084c19085d523071f9c3b647fb8ff6208a8c0c8230f9e166a8bfc7e70ba925361a1894ca0eb10a483a517d9ef61b328b2c33722c945ee2df859ca2f3230c18188bea2ef155c1a18f7c9f3702140408ff0901700dc0368f9b101545d64a184ff128d45ce01380c1028d45c68568808a2df438c24d4f958cea3e528b6c28722d707541045169850245828b3c6090fda20bc8a95165842620743b3831c83b7076c0ee8670a2c701ec135870aa2c307341044fcd88520d941ce8fcd07c1457e2c0856aa2bb16bc1cd515b87e2151c87d515980fa10ac3e3515784f2068c7b95155835e0c9c0bb51538d1a1b328a8c0f1229f06a4069514d81e2452e0d580d2a29309fc12781cf04553cb60758f2ca28f20ac406513f80c644fa8a2c485215d450e2c7859e87ef0fdc1fa8daea28318ac375881482af36dc0ab8da0a27f019c273513d81e603946da4fd588463f541cd4f818b9e3e0289dc04f025d44e63e28824a26f020c14480d2a26b03e407d8da29aff36242e78d7e8f03016c3c0513380a600ca898c1c9047e0852897c0bf017a1862896c2a50bf6025c131473d84d60a5439e8214a25709ac0e48237042d44a621885a5072d449e0d68105029d44961938ee0a2471754890c34104220caa736c2130c0639b288fc349057e0caa88ecaff160216fc57c511b9d2a1b2a88cc5591e0f1ae42798f06a22f0b9c70c51158b1a1672889c47709e61272888c5b50faa1f22881c4772205443e2ac8f0b0939443635b8f778b1a3dda885c6b909e644262ac8f8f220f15dc882c7c51069440e2798f8f093a1ea441851018a96420287fc54b095543f636986aca1f71214296413381fe05da096c133003604b287cc6030d9943de1c484b2a1eb11fc78d50f38fce42e2878c47f095543be36b86c6a1db17c436350eb8b3643a63e687e4a1cf1b4c36350e581d20292871c7ad1049438634c8ef8a1bf151423f84aca1bb154486dc389096143660b790d785720cc286ac7a70f96166c32a849aa1a711fc25850d185720b62851c09f2145433e15c82d6a19b151c04f816f0329432e40e87e10bad432634e82f8895f11f425750c78f52126a862c8230fce1762861c47d09591d0e3f08742a183144c25550bf8dba42f634086c6a177089419850b98c06175a85bc6d90d8d42d62a383e90a5542ce2a490aea163) (ReplayFast.packedGroup 6 0x6c0f951d1839a082a8e7c7c7001a0e528e6c66f05f5472e15c832ca3930d841cc51c78882470e14585e50c2d46f617091bca2e7072c8b951b786f6450a441c33d067e2dfa433c54b0959218e441886309ea219a6b1c15d1ac5458e08c8972a27f33741bd8cb4811b00dc04640b3816602c40fd8715027d44e60e3827903f5444652f8a6506f62982839c24f1fb3073c0f84f5188fe14b277dc1b102653bc606d84270df13b7e60f833519193a5e3428e970d953a3629b84ff1f293a2636d86489d0f0cc41aa4e8383aa3b7a740c27905ca1c121bfc03f0b320dfa733c5f30b260f9c2f34e659482293c0f28a428c2b153c36c89688c27184c06886149cc708941304e618b1a445430391109c7b199432f866b1e3238de14082089ae7013405040fb9ae605546f3401580f203ec0cc801492ef13dc27d84fd199d256e4bb895f09f2256a4bbc4ff09ea25da719c5af236d38562a884b09b3b44e42be4215842a1d048b14d998342130c09d4d978a8e10626b3cd670b5e35d26c8c1c703f5361630385b29a9f19bc33484ee930f072c747497b84e63d424b4c5f90d8d25263408ea6918b1e2c398477b8b1a166a380c6850d951bf61f485e68c6317ec04f841c897f07942d0437d8bee17c41f842e180260014839408f811e212a0ffc5472179023e25f8511011e39840ff8063097e019417a834909e2235c469834105c224ac33c85372216221a170c8c50cf60cd44a488ce83ff145c25f408f897e145c04784bf0a22234c46788d70cf211dc46988c111ba238c34b8ee50b1a0b847ec408f897e1444032806300c2023c8e18d76811f12fc31883c100ca13c40ff806700c6008400b80df02aa38546a78e130846056c01d83611bba04ac0c881791b82023c1fe86fd0e023dc43bd87a3072a0df42278f07129314dc44346318dae12fc0ff844b00ce01842bd85110a2e0f4c1bc84bf09e2018c35686831b32365c6c88631129216ac0aa8e3c929325244b4898712f614dc23b81371de118c603180611b0a367417486309b2f019c03180611b2e055471948698d32242225fc4bf10d244fa25fc869097d139e23b849a897f139c0ff806700c638dc740844b00ce018446b88d3097e0f5c1e885c90b6e0de447688dd11c611342c688c90b360e243e888cf0f5a14dc24d44e783fe112c033806300c2235c43484e711a613cc46783d707a217241c488ed089a2322730c69b0b8538d634c806700c611f42754d998196031c34c856a83ff07fc77d81ff1d6e1a0c2db85c911da238c3038eda90d3032c063806700c615ac34c848509d5210e1018715028118c62d5894883ff398436988430a2e031c06585110ad6364443484f10cfa019c2bd86ad0cd207fc6cc8e350c62031c05c81c30d8e064c16b872a9cc3210c06380cb0a2215ac434851709e239842bd81ff9292261c4b4897b08ee07fa6c8c06500c601846c881551c35398606580c900ce019430d8e351cca39842d28e669c6b38d474185a71d0938d62d585af1d19366603380651d0e39f42d58e6290d3018c03083c71c6a05546cc484381960324063884310e6172428883c70c3621ec2b586071d11210e27880cb0192031c434857b10b2242433386690d3215ac8e3834106aa3c0c41a87c50aea14d429d90af1085471e06380b900ca018c4a2834310ba0cb40b781c28af71a6c48441ff8af607fc77251c58a921b1a778c4c71de2126a8e1c84b11a604dc460472b9182212c18088ba8b87019403182b705f507fe3d787bc83d3071c3bf87850e563ccc3ee81e903fe0c0c2e151c19e86007410751bf84da3a3a39bc1550e6d46f637381fca37708cc15f832ca373071c8dbc27b03f946ce2a984aaa35b113c766cecd0f41094e14381d504a63b7c2f882aca34f02fc05e861ca34b066407d8140a33b03940c680a0a337121c8c9c3750ce145ce13982028c9701441c884a907ad191e32386bf0c95440e2a383e320d5416e2868589227e1162802c4410bc20dd41f84feb87b614ba7b6c21107b617ba79cc8230fce174a73bc3db0ba5287673b8a1d136e045c5574a1d8226046450e4e7793e629d408a8bfa9cdb39b44468117113539b608a8113125539a603282090052034a72dc6870d4d394e23e8e518d3a19c2725c3d5200a0f62721c5171e3538ae2c7859a9c4306a489b49798ba63cbc36544938caa124c2cf49738a6e440a4b7c3e90835258e3cc87d092871a7427249198c0216442e948eb8bf6027c13147b380363faa32dc8c7098a45cc06280c30182246446188e70cb625cc1aa861d12860d0c30382e91c5d196e47586d71df2230c4738695118e0ad43d988e111ce19dc2c6886d0a32145c46a88db11a214dc23b8ea50cb60cd488687ad117e0784889811105b525361ae82930c55250e2629187018a030c30b88c70f6623ac48c8029041e45cc060802b0d320e941aa89430d520d0c7088e5f1cae396430084bb12fd250e04180811ca6390c18c8e5c9233461c47749158c1216d2475c4c5230e172c262918711de1ecc0618029041e13148c39173010a01fc04188c311d617d42f688e104c609942f5858b052607842ff862b121a1672475c8e7018a030c47586170c0238fc1748e68921b1f343fc47b3898a461c2db87b3121223bc48688f68f6713148c388ef0f6624362de88e68f6716dc06188c722e6))) (q (q (ReplayFast.packedGroup 6 0x192246cc251010e058410883db11b200840ba8171226e0d7436d86790dae394c27f86851d624474353880f0fc6398c3f64eb194f239143c84ea38bb2195c2c7832117c123661288211010a0f6c73086db11b200cc10d81a501a5398e2ec858f12772f8419c8a7491b324d449b893b21721b5c3f2893d102213fc46c4c0d89fe13cc6064e61a2aa0d72729ce411c69391e3e287e89c8b2f9419c8a789c8329f419c8be89c6b30ac4ac8c289ba713fc28089f89ba3037c8d64dcf83363e2206cc0d91d6137362dc8e609b0b1a346c24dcb866e46124d2c0e11fa5268602e9156933b037c7ea481b8342206a4c7c43120c5038e13c80e2931309b47d146e981be1ba2416c0dd1059260e2fa8e6292fb0a048e04971833a05924b7c54712dd258633f8e5292af068482a49558862457248fc28322a1246e23b918c922f06ac8af46e181ea1b82488c19f20c1242e36c9002920717dc7fe4827885a209a410c4291041207e13b881e91bf152c86048cb8a92232a45ec54523d1229e02990728c6315543184889834e052243bc5b9222921ae29b911290a315248a248018daa20023e1c3350f8521162858e348bbf178c77343fb850e3a8a0c0c1810d7222f403b807b0bf217c42fb886b0a8221dc422890b0bf217c42fb88bd03021ae4435854110ee211403c807b0bbe10fc1f88527003e0da472290e507f6391a422c6c5120e15e4422843f07e2149c018836f10a121de03b807b1156222446f88a690d717dc30f890312a9177e2fc85f10bee15e445e807900f621ac2ef80bf014e029402588768bbf1b142fc85f10bee0fc4245801f233a14b22bcc5df120e02920c0c5790be206044c988bd0bea246c0f2807700f6246c19d824b0e9219ec35d490f87e211fc1b484b09217242c03b807b00f23734167818b1b51211603c80771d06243c0688441087a08bc0b78844921f0fc40188373215e08c2485c1ef1ba5241e00e801f11ff08b406883f091fb16bc8de48dfa11607944ab48cb82de14ba45bc6c5116705bc43ec52d0cde0cc243bc18d1c811f0e03c807b21211d1e36286bf2131177e05e80bf045a00c41f84579830222f446586c500fa01dc03d85df0f8615e44c781e504961d1c3cc840706f20dec4b6847f0956145c43b47c3917a19ec0c085df0f8621f244ac4470516034a43ec07700f6237c45b91e510d7237c0f288b690c31644862485180f201dc741822d017a0a2c05288459ba2373c6e585af11c91f0e2fc8993214a422a2efc33b0af2232c362807d00ee177c488908b0fd21e64203837906f6241c23f84ab10a2145c183891e8bbf232c362807d00ee17e44c9908b0fd21e64203837906f625c423f84ab10fa145c18389a48af326742fc8916830322f446588950302155c2ef88610f2e1f0c4598845037e21ac2268578916721843cb890e90e311342ba4861912a01e4465867b00ee421443581bf108a22ac3c8c6bb0e5206122efc181117a21842fa8557112a1b1419a833b108a23fc43887910f2e3a543e1816f1166241c23f85310bbe447c19788fd06823c0a459c8951166232c35f8961037e21ac226857509e613fc48590e1123d21c644a88b30bea232c03e8077080e21c41bd890690c322f433d8f63117a2254465908510d606fc430489d8b7e3a5a430c8bd119601dc03e8407112a421443588710bea0fcc09681c1014e260c50e837b113a044c430487180fa01dc465840706f2225484291d710d5060645e88951196060443590850f221e5c74a887113121b140b791450a5a14bc337832d06620d042ef8f8f12f92656279849a9313262c4c485f512a1262e33d8335104526264878335067623fa487c67b104521c644a867b1046211619e833b115617d44444181917a225446586c50d7e01e403e807710e2162422580f3037e10143cd8729108a243c0c088ab067a06120c0c07d00ee232c22584050f361d24394807900f617d486f81110302229c44489858676259e0f2824a908b0fcc45e848f025a259c2fa80a71306045c08c8844930701f403b807b1b52177c6d9496791563e5c83f4871912a144c48789610a3226541838870916722cc488496189e2232c33d807d00ee0dec20387950f2e1f343d484a10936124c1688822921f01e403b807b12da17d448389670676079412587470e4e06fc0c2889c90ef26841838876916717d44c7486b91961b1403e807700f626242fa890f130a0cec0f2824b0e8e1e64203837906f6258423f84ab213a262c183886a912b232c362807d00ee479c19e91d90fca1fa44088799210a101c2028379089622548f5837b1166258487884f1213a23644c548b38d8a1afc2c481bf09e2146445988d98b7e467a44ad1d91196479c19e807d00ee1fa43f3879910664214203860311b2155c36587010d221a3c4c1909d1e1a06fc44a49838abe260a8f5c8a7037e26128f4c16f1ea1479e03e807b23c742e433d90a4a13b14644c2837b0a2e25824acd0a52171232e465867b12aa17ec2fb85f31222264c4c7833b214a47624abd09d0fd5240e8f1807700f6256448185f103ca0cec4ab91e584961d0c84551e38bf217ec4ac48cba3c622dc2fd88caa3c719ec03b807b03ca0cec8f0ce9d0495477e15f82f6a3bb045c8c751db8a1212aa8ebc51323ad476603e807b2171475e23f90fea3ab0a0410651d3805a) (ReplayFast.packedGroup 6 0x33ba457c5470a5a1984363866f11530d6419645d78ce60f6c69f8e35103a1fb43f0880f0bae309c6048c1b0d0a13d484d45d79f2e175c450c6031839224e7c78c088a531f9c41986cc8653304c171cbff2216302201ec03d02e31b740b883291a4628642a383db042205848348d2f07c60b8c0428d2120aa186484086630cba0bfc33e8529066a0cf47fe45298cf6224c7cb8fa30a52046463f48938cf63da42948119212e31f2294cd491a821b246a642a98172025c154803286530c9c2a386c70cba0ca40b8852907c6084404283db0382398400b806300ca019c50c82ff09de24cc30c867d0cf6308c49a833d1152229445788b11142224c2c790b90d0a11dc15889378fe21f9249ac67b1322350c4cd89990232181c6a6493388ca24be1538e628ce719d433c8c0288cf181c8a942e39a4211940d28177005a00841198fcb051619220b8c08507c605c469090550a52151c10883db2102198c02b8d2506b90b7e1538e8882e314a42a383e307ca084404283db02ea0ca419382210d8e015c730803308ce023604b841d01e224ca02bc65d0cfa19cc031806500ce24d449b893d12560bfc277858f0d0a248c49785d908ee1f943f882e305be354201ec3e3042202141ed8171011a00f402b90691a4234bc82a8bd7152a1b6c36b8c1523c6343c18182f518bd3056686830305ea31725ebc3db04222f7c5398bf918260ce433c86db12b2305207cc67b0db62f945eb405787c603e402b42a988d20aa420e893380a6099a07cc22102ea151c1f183e5042202141ed86db16ae24cc07c4be59f2e208c8798d00926719ec451833d1321015e108808507b624cc6078c131cc2163c2ec87e50f9a0a9436d86d704ce305460b81e122f500f6046803d07b608440b08fd3152a015c5ebc67b212e321a54ac335067a2a52128c30318b1036e686830318b9015e33d8f97212e321201ec08d0a8e08441ed86c70ce600f45fc8cc7155a34dc665403d864e02341f1808507e608d406d840b1faa058400b805700c2019403389331146094450c81190079036e110832702ea02340b8854707ca02141f98235083a036c1c5803281b7058400b805700c2019449988a304a2286408c80da811b05c45eb808c95a32b445698acd157215642de86071d2d2f5e693808507c6348482a8d3507b6058410884611a8e34bc834816104222f5c5f28c8d066a0cf436b8a97153a3e2454f4c8d8cf205841088f971f46046436b90971012208c64687a90fce13fc830849c97cb2f9454dc335067a2a6a5f2c67920d2058436b8e6d09fe2f9484b8c8f1c8316fc8d04be586060bd46324bd78cf22f5c36b8be51c8213fc5f3cbe71276163c2df8f630bb12f9e53d833917cd2f9635d88230ede1f9c7514bd78cf22f9472286bb0ede0c8415a82f517ad400e874859c9a4f34d411083e3010a118c6938e6093233e5c41190f31321349e00b8d269fab118c7304d479faa19ec54890031f2e425c63d4d359a6a351a831c80f0d4d418632a85d89f47425c54b4f69a12e2a6a6a3cd231a8e00b47d14ee7860e2712736d0971921351e119827f1a8b07cc1334d43914a3e5c4544d3f97f62ffc69cc6771f2d34de19e8f969a6b08842a3841d0716349e0f9835b04cd02360468d269a670c0c5434d31854e0d72693c08507c6348482a8d269a5f075414382329a4f34841ae827f0466008c692c1a51f95348e00e801b046603340bb4d21817a02ec119802d02ed347e1818c48943303fc09848ad86062a2a37cc4f91431054655b8303150502360b885290a8e0f8c1f28211010a08d40ba8329064e0884363808d01f33984019846307161072046c65d0cfa0f6c1f9801700c60194033813105fe13bc046844b081603e40a8806700ca018402b867d115a00f408c88b10606224a01ecd491a82350c69f8d451a42068c01e8279085e035c37c48ad80ca018c6998d2d1a5e34c408c82eb112503e64958935181a24dc497858f0bb215647b487e8811b019c032806300c2015c33e83f3083a0de477380f901b639b4046811902a325d41818940811b01940318061011a224c6938d2505d6348a06dcd491a8e350469f8d21084a036c0d18279115903e66998d1f1a5a34d469b8d391a5e34c40d1815101be10bc07c84c304f21e02773c67d125624d46068937125e163c2ec8477218e1f920b8c16107c60f94108808507b6021c206809d012e05c41288e611fa619ec830867b1d623b9c54a4fd397be303c5398fd318254186548909718f1398610e817301a5094649988a31d62257a0b8c25102e239840b0821107b63f548308a910db631fc8014a91866a0cf45484c7f8cf6207484b87e1217231fa830c08506ba41561449155035e008406950038cf63b9c63e4fd597f629c45ee8bff1fa719dc2c7833921893986108808507b605d41108033184725ac44d892b067a19ec7cb896491b31824611417184a2021c0b0821107b62364730802d004205d40828171046644dc14582870cf23a247e98eb106ba1b5c7ea82f5066a3ff654f830314fd3f5684b881d153a1f8485c4fd38cf23ac454d8ee7866a425a730ce610db63b9c7d1c1a502ed3e5e2c790c49dcf0584108808507b608740b980d30dae3b9c75888a5115e22c47c4c5bf217213fc7b1d087233d3b9e4548eb18cf20cf408c918a8c330a2c30c4e639f92)) (q (ReplayFast.packedGroup 6 0x176c1818c388bb70d241ae44ef842218242ed87e7106622aa194c211007a0f6c4cc8d27065213ba564c60917f922ae61186cc89df0f6c1088bff21061f9c41982a70db633ac5fe4329807a20e47318bf306f63b5c6148a930a86304c2778329184113be56484f30d323022194cbf314f20a9c36d83db115620bc1ae888f06820d348a983290bfe0b7c277843507e13b5e1bd83db1d563082455c7930f4e22aa755c2a70db616342dd859b0f921f441ae8e950f320d042019153089617fc16f4e63854e08441ed90830fca1fa43e687991cc63a8e1bd91b71cdb101c0f0808704cd398e1ed821121061f9c41982a70db62fc4675c60919d5349e1538c1b0db608441ed8c190c12176c3f3883319d7454c611c34106b92a6e3268645086a3f224ccc2a70db634fc33c89991a722fcc1bd88250f32100c203844b010e193413385b703c23b024ccc6791327306c4308c18932332dc27f8ca492db13c44acc6d312a31724757493999fa13cc675492f8a8611ac2c44927a1c61282457ca6f14ea0dec4c848a18cf22282455c4a102fe101a450d0c51f2e164460c48998ab2221a447c36f087a0fc2420c52d107f19bc196483d879e011c1eb48398a9224d23e1c4410c3900f601e808c881b163c0b8cebf0b3902362a383e3010a42a4153912d0cc2198c13082630a5a0cac04e81730696034c03bc02303e5015e2c78f38807b015c2a3803d011a01dc10883db107211840b8407780f201dc54d8939115625b44a8909f0e461f0a0b8c547011a00f410883db02e2103441cc83d152620e241ec67b107a3e5c4ac8992907b0cf419a88989073223c4508339124d103603c8077127222ac758896c82e30f8c36d892e811b02340b888ae811b22bc01e808d081a20f42a386c70cfa0f8c108808507b6398c41c80f31cc120f669388ae811b22bc0ba854707c60f94110803d042202141ed8a931cda20e4019808d1cc120e6420883d107e308c4cc88389cdb22bc731c32701f1394e0428e93095612b41b4811d0065391e1818a449c8b0c0c5884e418aee3b5c35348a1914234e433a8c1e9c6b03fc0944dd38cea19dc60f4d598aa2356407f90da9ab315441c4812909612b2636b8ac89aaf007c0f94d51890e00ca6a6c4a109360b3c2494d498fc21fd26a3c3c10b112a6e54d8e449a871a642724d41893e34de3d687d09a6b16f472d4d318cd619942724d258b6e467a691c6070b7a3c72690c5bf0c5533ee1a491ba99f303841378f2899cf1ea4166849c933319ec19e81191332431440484ff0caa42b266fc58d0b724602647c2af065932363fb862898ff1a3430386ca98fb337c3038cd897cf15642634be5867a293254ec6030c12341a506c6030c12336a277c373005e19f434c84ef23360afc0a348d98c0623624c8c58f153a166a454c0fd05f5036636c86c71c42036230cc67d21cd03e636d8d3081b3198c196403d80ae00f2064c4ff0941015e45480c90c32027c2a383e307ca084404283db152631fc0df81bd0372015c7e58be70cf6099c10d8c7d02c205b45f2805301b203e44c88335141a0c1c64040f995260d7464680f9066a32241838a0e991b323427f90a30f7e1da46478c91866a4242647c307138d323633d89991dbe0cd42c78c8d1c8e1762646d0a309fe14045084c7d813e151c2968c7d1d550366549821102c20364643c30713a9036633d8c91066a39b202bc5471526186404283e3013e22a463f80c907ca08441ed805715fa31f40b6816901b22f9c6008bf91806086c13f90b917ca099c4f787e900a614143e290a298fb31f40ca40d98a8e2a4c1f2816d01b131fe064828903722f9a064c023019208ca06cc09f042202141ed835b04ce073c5f28053223a2bdc6e990a30f7e1f043f188110bb2193c2c786a7183d015e1f185471526027c0bc83e5042202141ed82351d521b1c296866300ae05b40b48be704d2086c13f8be5006a44742e58d5701b234ea63ec52d06b6123489d826697cf08cc06981cf054a099a549c67d21dd22a62a3816f0a5a19bc4548eaa8c332a4c2a38618952702141f283e31522027c0b68169152608cc5f2827f04ce014c2308630953b43a42ec4a938046073c15082669523151c49ac16f0c3314b42ebc661215100f62a383e304220f6c01e852d21f6198445785d715a2186449a867b1522151c10883db21021b1c36b899119c2337c6608ccb19a613e4720493597ba29c45ff8bf718020ce430189591ab215648408bf88baf00f44578d2f0a8e14b433786670cc243ec1ed85d717ce2b4449a45db8b2218242ed493584221b1c84086d7126a0cd419e8a9515262a5c54e8a9f09e6156444ec603113924d633c8f97126a0d044ac8c8b06860bdc6334c1d8ab215da5f3cad10cf2151c10883db21021b1c36b8fd31ca630345f388a19f2e22848654ad18db630522ebc03d115e151c296866108ea43ec2eb8c1d0a8e42045684c278f5a205c8cf4ad195361b6c36b8c270cf22b4408c90e318f92b4656084f315a131f6435849d09ea3432613c67919f2339c67d8ced09fe390260ec661182b151c3634be5846603240194bd788be14642c44ac989e23be250cc3c10839175e3308e450a8e084436386db0dae175a4cdc6031e3926667cb89591a2d26467cb895919a924d633d8f9717ca24d44b9811912b22b2249acf9712b2) (q (ReplayFast.packedGroup 6 0x100c5ce47598cf20cf441287ad0d761d7c394811907b60c0c3c886c10a460cc415f8759108230e4483c08b03111d6633c87588f2319e419e86bb0ebe046418188250f5a0f6c3c88841223e30e4455c87d0116398a451c4f509fe3392420c67903ca103416986590d4a12723c8c679067a0c0c36d911f0eb32e245c1840186f61002201c5910c12174a200c58f104a202402b87990f9a17fc2018cfb0b35079e30c8882809704c401e830d07b6012c291832f068210043ac87910cf2079c7cb44018cf22de419f91671831012e098803d061a0f6c200887d02c2210402548a188d6190a420c75903ce1e4619f8ad48eb319e45b9833f0eb1012e33c8bef16f20cfc02541e786f619e4412880900ae1e643e68277080e46dc04580890392079c898440195aa0cfc4504131807a0f6c10881310a6a1e4442088ab06a61004559435386a6241c2bc88a288031ae45308aa1155e079484187e50fd61f343a491430802092a420c6b902f215046498eab172e2fac64a858f210607943f287eb0f9a1d242ce82490b6e0a4c4854791826214d430c853d0a6e14fc4a38791155221046524947955632a4420c16f0db221823c8c3db042200f42bc890706a604c429a853d0a7e210484187eb0e921e4435c86a10db624bc6048a5f0526251a420c8a315491e464518a6e826300f41a989070af204c43c888ab187a21045594c3d84220f6c36d892f14c22abc19d8d38915700f41a989070af229c4420c54911451e46098803d042222ac33d833d0f2219ec10883db108122ae1ed803d042204c40bf4791974e32643c88cd290830cf469c88aa82ff2dd419f8d3e826300f410883db0cf21b6c098892f02fe21045698a7914d22aa4563833b03ca0dec41288231d821eb43e785b71a9a226e2788eb690831b6c497889b0cf221048418d390fca0cec3e68a5f12db39948db495f8f9a46da44dc67914de296453a837b21061f943f487cd0f3246dc2038247113505fe36d892f026219e401e821107b605fc53c8a6915522b1c19d81e506f61aec4128ec10e921e642db824908060a4c225864c925f152447fc16f10c31b1c330852c82ff08441ed817f10c2148c2a48ed71a6634e419d88af8606296a430c6790d8e1984296816f108234e4841833b0fca44443e68e2b0b76299a420ca6506762184562417f842221042a4817e90831b1c330852d02de05fe53a88af0b7629da098c03d06a6241c2bc821102f204c447f817f125e046419e86791082257c54985231dae26441bd88250f5a25b42504991973e30f40f2893985624112497c21107b6046419e86db0cf23e5c41290c50f5a19542c8849d09e224bc2a18d1321c224e2497ca930d8e2f04657808b1a5905fe1ed82a90cf20f6c44d83db067e220c5bc8b731526420c1bd85430a461f943f48b770f521e64203840302fa05fc6f68571094123fe36d821107b623fc4978119067a19e44af8cfd0a86148c4c8837b06063b5c6a28c5c9daf0afc1a4832c93231a8433c89911cc346842dd8cb099fb0cf43638a918cc214b435d816113271ca40c1495f977e32b449bc08b12671aec3948188925f046419e82110db619e47cb8825218a1eb432a8591093a13c427f892f19f923fe47f82a996fa0cfc15448ff95aa0cfc33c889a914705bc097819491373e5c4c94841979232dc68a879183ca022c8f042a98cf20aa21a9c02d005e23fa154cb7d18362fcc1bd808b01b320943cc8406811b2df45f9804b81161e4201ec04b011a012c1f183e5007a14d42778085043a088454882a91146036429d889b01a639841a6884081b3228c0258085007a14d427783e504420aa41f186b501b20d4c36c893281b318644ba8ccf1cc203621a9c21d04220f8c04283db12be2fe4665868501a63984420852d06a611d462182b1198e163c49b90829147012c042803d0a6a13bc1f2822105520f8c54885370a7e1b6c85486610a5a398449988a2955b2a8c6498aa10a722ab2649c53b0a82324a551c53d0a6e14fc551404b809600f429a808504421b6c15390a90bb619841f8852d004a007c73080e520e2099a758cab70a823272755cc990a822aca751d19905a539b62dd8e5a865310d42c4403d807a0ca4025c6db054e176c130826307e2012c01881f29cc705847584d45904a1eb40644d2781d2028a67dc44b0b6e190a611c59b1d42467a610c7ad09412a6e8db8963080d1d665f78bf10b2f182402b437586ea165a2edc43508821922277c48d02ea14b2194c6db054e2a6c3ac84ef06520a9c36d8c2119c2176c68f4c218cf60a9c36d821110720f6c7cb9083067a1f9c4198ceb15611d6615386db0eb22a6e2e48a9a8eb313bc19482a70db6084401e883907b630843ac8ad30bb622b23acc4ef007a20e4153832907b6084436d8c2118460dec33d833d0232176c3ac8cfb18e20ac441282d30f3239b267dc37b06063aac6354c238db632dc2ed83031879308633d8f9721060cf43f287e90f9a1e647518c099556176c4ccc303150113be2778b5e9157218466844ef86520a9c36d8221043a084401e883907b622ac549852319f613bc4cc833d150e0c044db44ef987232ac34884ee91570ca415386db0442084401e88391156266419e8acb0bb634ca4ccc67b054e0f6c41290cb0f3217fc16f844b086a10141f88087003e3512455c6db195e) (ReplayFast.packedGroup 6 0x22da446c69b05ed19ce2fb8af08cbb14f445541e78bf22b520bfc5371509012e15886950fdd00f602581e7007a151c49a8a4a807b079c025854707c600f40bf86d917ae1b64232858909e2021432e833d0ce622340f288b112d623e2458c6d908ca02141ed858f184a1f243e787e1102a174c2ff86430c9216dc8cf897518c92236232896511f119ce232890511f11976232892b11f105fe02585470c3205fa2cbcba30b2e2e920bfc03d0096151c0f3817f067a19cc29d8ccf2152197461e8303188519ce33d854707c602141ed8add0ce622c44468ce091630f6c4588ccb0a0a2882458c67b10461f9c2018cd103ca1a942064673968219ec2a383e3010a0f6c339888d99ae25d40f28f9700ae1b6c20682110bfe29d443e46738cf6208c3e786bb0e9246842db867b08c22cf40f28057228617fc1bc888d0c8d05fe1ed803d0096079c2a383e3010a2dd44958bff17f62fe4339833f215214ec0bf86610cc6015c108852d065617fc0b9834b1dd6034c2348e88915f3e7432648a59f42193241cc5591efd079e0f3804b0a8e00f441c88b108ca1b642c488ff114a22bc497833b03ca2a8c36c846507b6163c61287c90fa61f843a485d30bfe190c3248293049a021c50c4ac98cf245ba548c67915222092458c83903ce012c2a3803d11621b6c47f8aa38c322b4a458c547126a151c45283e3115e24bc19d81e50c3219e404283db11622b0c36d90a90a6e198402b840d0a5a17fc53ac5b702e63bac322492f8c3229aa457c61914f9229649a86191595223620e8293010e093241cc1e7009620e42a3893514a520e641c81e70096151c1f1803d010a223423286d90b1223fc27888a514ea163c36c846507b62b2445781e5173e3092452c465114a23e2446c83903ce012c2a3803d126a151c446892f14eb0cec854865d187a22ba497c547125e140c27f89b4925f0f6c564892f0a6e0c0c542492f8db619e441188090f9e20447368a6703ca1184612488d926a42a45518d329073079c0258547107224d453c483983ce012c2a383e3007a302423286d90b1213c449786d9107202141ed888d14ea31960dd8eea9813151c36d88ff1072151c1f1808507b6223453990a909fe198429681731dd6118453ac58f181219342db8e650b3920e641c8a74987b447c1a48b82984b163c8a1859d06f216dc20e86430c9a021c2ff82930ba61d0c1264c098b1e2e7e3e487cf0fc220542e985ff1a4a190a49cc93918e123e685481c111f12dee043818895231eb48ee48f98cc623e24ccc161030523e60dd8eeb01a63a241a588f883cf00f402581e702320cf429f86790a8e2a44854499393261aea0f3cafd0db6079c5cf48f985160caa0f3c53f0cf2151c1ed88f903ce266402b48f98b1e14fc2a383e3010a0f6c604833f0d8e23e4330852d02e63bac7a785d30fce20cc6758b7a981319e42a383db00ae20244088c0909e213fc4b18c1988ca1622604ce6d15f52e7e1ed853f0cf22de419f88230fce100c60c49998bfe26643048c24971311943214aa3a23e0d245514b839d06477a564d11f069242a4551ce830cba477a4ccc4611e01258e3048c108927101c4b1859e81b3022c06c4151889617fc32141318a323bca025c1310f362664025849314e214d488f8a9302a1266602581310926324c36c854117d614d4551899919392a8e88f8ac489271e6c29e853f14de1e6c55186d90a7e14f429a84931556266633e86c6892714fc29e911f1331012e098879b0096292c01e804b09262e9c64c808b17fe04c41ed8cd303ca19ec19d86bb104a1d243cc824d080a0a4c2258ac919c21b4c2e4864c9593447c68f4493809600f41ed84930cf60cf435d88230e921f9c2018ba50db633440f28057081a17fc2db8645052609340458c9695431014126844b1541124e5ba8bfb067e19dc2494ac5860630d2550c2930c8d124e5648056809704c43cd803d0096290c2498aa914d22b1c19d81e5120f0dec33c88090f9a167c2c68acc892700f4098879b0096290c1ed8aa1148619e41ed89070676208c3f386db223e124c455879188062b12249c679067620243e68aa50f222a042c781e509260ac47f0490794be299453586190a46447c483832f14b620bc1a086910d9a18245334aa18f362a8419d911f133222ac6994aa18f36447c45749078f9625b2459c669121122ae1bd8679104a20247cb87990f9a101c11f91b68f371524459404b807a04c4025879b111e0f6c4838119067a19e444783db094222ac04580d91a2a1b4c41287990f5a101c2028379089617243f983cf19da13c423b849c81b319e41bd80d8928f0dcc8c944a18cf22e7c5df8bc906f620943d684a1093e13c423a84771a862ec2483c119067a19e442088ab011620943cc8303080e0dec88f8c64915732b488f89909083046419e8679173e2efc1bd882506061eb45c684a1093e13c427a847512862ec23cdc3db05511e5665a840190461f9c201404b809604c401e84008eb3046419e84070f2a1e6c3d48729093e427c23a81610a59100608c833d0cf21aec39487590802210436089070f212106200833d02321b6c45587918cf2208c3f388250f5a1aec3af83db080632ac0f2840d05a616dc32c849d09e23abc65a4401867a1b6c33c88230fce0f6c3c8840108062ef2200c67908011e4641187e707b6))))) (q (q (q (ReplayFast.packedGroup 6 0x22f402b867f07b6101c36988ad12d223e40c18a7912562df460d833f0119060e0c18a8b060226ea0c1c9750a760cf433d854508fe209439387991322182c3a3818293230cf433d8cad142e044c4c8497598ba0c0451a408d8cee0232456c40714ea00f23a3c11313d1101e01e854508fe14b40b088bd00ae19fc1ed8975215217e43a38a7917e624ac5be8dd3067e101a3a3c67f0a8a42a42fc88bd0e8e0cf419d8a688e8f19ec2a2847f0a5a19fc85485f902c222f41ed8747115a32dc5698bc912ca101a456c47f111e22f44c98ac7155214e454d84f109f22ae44a188ac953719ec3f6880f1cda2b324c9c67b0a8a11fc29681610a762a6c27890df0222264a54dc67b0cfe151485485f908fe0f6c54d88250e4e1e643058ae6953719ec7308cac8e8f329456087471771015e01e805712a31b4c28b895094eb11fc7214a6583ca2b82531ceed14bf195c1694a21867629aa50ccb830655284e2c784030b7643aa500c331065a0a241164999860e28024bec67f0bee1544854496d9d421a9a3cac341065d079e336832a80af00f433f83db08fe151445e852d02c242a42fc85f700ae079c6e98a7d17ea2dfc44187478a82101a0f3c057007a11fc2a2867f215217dc2fc88bd07b619ec0f38a6b15960cec0f2858f0dca25944048d390fd20844158911f151d1b9633f85450ce71d1c85441e780ae00f42a2867f215217e4575803d00ae151433f90a90bee19cc0f3833d0cf60f6c372867b07b61e523f4ceed0f9a0b4c4b5859e8ce7079c23f85450a5a19fc85485f70bf205841ed8bc1195e19cc2018d128ce71fac3f487290f32182a0f3c67f0a8a42a42fb88bd0e8e259202bc03d117a015c52180570ce600f433f854503ce42a2339c3db007a11fc2a2852d02c219fc85485f712fa19d419f88230d761e5c3948af10c170cfc4b6405792fa00f44cc867f0a8a42a42fc83db117a182c02b8a1314cd015e33a86090ce60b2c02b4a138676079469c86730422447c1818a888c1719d41ed8a650676182a4ccc97d007a151423f852d02c20f6c33f90a9060619d419e88230fce100c35d87290f2e17dc2fc89991a72084488f8a130dca2e2a509c30318752666655896d17791b9619e88230b1e078c04581e50b6e1b924bec03d0a8a19fc85485f7117a25f43a3892a92fb00f42a2867f21521d1c4be803d0a8a19fc85485f70bf222f41ed892f142614e45318999157d284e5538a5f13330794339497d807a151433f90a90bee17e445e897d08fe26623a3c46b0e8d266646f836907e210d43a3497d925e14ec2a08b9903ca0f6c65186738b7619cc2014975807a11fc2a288bd12ea14b2203c82501161c9c3cc840692eb17dc1c48d5908c212c4024841c92db022c203c407030e25ae1bc8111096125964b28aab0a722b0a4b2c5410a7632a249ac4031a1124be49785390a762a92497cca10a822af2495c92b17da1504539492b8a7214ec53749138c12100c7979152920f172487e4905843a23aa16fc5f905bd23fe76c919e916f100c7978790915f45e43e84841860a27ca0a8c6cb02a215d23e1c11105a51e46304868d0d951d661818b8686a70dec86a42519dae09420f1c33b03c50aa619d865c83c707942064185915e1f0a044c54d183100f6044803d0bee17e4362835303c60aa464c8eab15662e9c0458cd303ca0cec33d8823104a1d14393824b042221f40b08184855300f42fc85f706a602241548a4a8dcb1d143cb87e7049a10142e98293089612862ff864688f3130c6dc42a988f2078c19e867b007a17dc04483db055212840f287590bee17e464e88f9186a0c0450942a9867a19ec154447983c6022401e833d0cf617dc1ed84790942079437287598a82022c4118057081a1d143cb85ff0b6e2a82372c47903ca2b141ed911f0422325c84185bb0ce71f942cbc7cd222912862fc85f7067a19ec1ed8b970a82165a23cc33d0cf60f6c154cc950a8220743f0840319a1078e0448af281b303b44be4089807a17dc44785f907b60d4c04480d9158e29e45348aa903ca0cec29e890681b317dc2fc86bf0a7e19e40f182a902320cf423c81e501b2208c41288090f9e1eb477682d30cae19642ce849d0b6e13c43528eaf196d036619e853f01b111e619e81190a7e210425042a98a7e0aa20f1c53f0cf232b460d8bbf0116046419e893281130f6c33980890676078c29e88ab007a17e42fb835308f2078c29e867301120cec33c83db0c17208c3f3879088f3078c3398479011111ee3ee878488f3022c08c853d067619e449944018e4e06220f1c03d0bf217dc1a981e30bee29220f1c673011200f42fb86c507b6078c08c853f067619e47cb882504221c9c4cc887c83c714fc19d867907b6208c3f3840319550226339803d0bf217dc1a98088830330843e84089830217e41ed8401116e022453384030fca1f344b6408986f614f42fc86c5061a0f6c08c833d0eb202241bd853d0cf2015c4118f97104a182c30487cf0f5a244c8db849f03c644c423c847b0dc923e615f911f06921a6c74182f6916f19e42fb85f9173a297c304853f067a015a200c6790bee17e45cd8a65177a14f419e84008ce700f41ed88b715f219cc29e837b1156091c8418241047a2a6a123c37b0a7a1f943f487cd0f3246dc1238406916f079c01e48b18ab21b2a1a9c6c506a6) (ReplayFast.packedGroup 6 0xcec4c68d0d0cee05bc76b832d06623b545008c6106823a0c15886910ce607745628ce883bf15e45e78677047a2f242c781df0cde15e45e4816f0a9242cc298855707b622dc5e341df8af2248429b816f1dae0cb41988ed514022e3c1a08e8303ba32bc5da865308ea156435b41dd82de0cc40ee832d069a21442b381bd03bd194e8858bb4847b2f3c60d8653057e198c157866f0a6e15e433b823d0676079435d875f05a6045c0f2833b0cee05bc2a48ccb04220cbc50483410ce508f629b857917b215e4614858f02de152465790b30a62155c4b4856707b624fc5fa837b047a197249fc93d127e06f420680d318560d2c51a8b9e8ca72f3c60d85790a6e19dc0b78ed7065a0d043298c2918e20794339465382de0cc4108832d0682152429b86770b1e323c19d87ed19963e5c417865307b62e2c3674c8f82de0cc47418a011daa152456080a502de3b5c5ec833103ba0844196834d0a9206f40ef83e30a62232c3308557081a2e7c6154c538bee10720b3c2b902d6059a5e7c579168921f64188f8e8ce715240b7869105620cec3398f7f0422155c43e4167a23e0d2474187470d3a059a5cfc603173e3cbc2ea440d8db62f3a123c5bf048319dc62987ed103a10343fb87e10c5608dc5d9423d848e176411e824098a733ec3fb87cb0fc6224411e8bb2842b09ac10a4c498b762d524afc67712bd2fce3538ea11121289e28184f5144d2f3e2fb8ea68f631ec426346d1837a034a2bcc6d10af22d4a5dcd1b50fe91b46368857916ad1ede8ba849e892702d43db855c848309042494bb18b6e1fca562c58f0cee11dc3f787c90eaa450c24c82d2913716dc44d416b805a05aa368c16f0a921b447cd88510aae159c2b4808f0dae32aa368c54902de15e433e86d717e61b1c5d88caf0bfa19bc0de8ac1065a0cc45008341069a0d2c108802301a60f8c4658557153a1b4246cc7cd10ed1ade3f6882f0d223c0c7528341191d15e677e86b7183623e436b867d02de15246578bb10d8e19ac337847f0bfa2b041968ed5066228040de8341069a3a0c0ef83e31196155c2bc8ceb0d6a14dc3678bfb19a63114668883105622ee235bc8d9059219dc47c816f195e11d4335866f08fe0cb41a086b70a6e2ec45628cc118921a3c7c782b110621fc42c68cd8976305bc657866f140211fc2a48b8d01492b160b783311d060844196834d0682280476a8ac10cfa1b5c2a486c70bfa06f40ef83e31196155c50686d08d6f05bc657866f0662084419683410a92236433b86b711f21fb44178f8f158a2ec462981e5056219ca562c16f065a0d0433b87ed105e3e3c40e87e10662084469c89bb07b6232c2ab8f0318a1236647c8c1b179e19dc35b816f195e19bc23f8ac1065a0cc45008341004623645628b8d11962e942ab8f7e91b308441a683410cfa1b5c2a486c70cee17f40de913707c6232c2ab8f7f0a6e2ffc46c86d08d6f3bf435b4cab837a034c1a5832f178b3f2c1ae46b78d721adc2bcc8f919d6306c65786670cde11fc246816f1402008c00e832d06960d341a083310dae04bc77c857909e2232c2ab8bc3a20e1b3a5d7c9c315da04dc57a4b8d8aaa32aa35bc16f0a9232bc5f984750cde11fc198832d1402008c052834d068208440b78bf30a921adc47c81bd195644dc1f188cb0aae2f14171833b17622e345d78bc30d1e0ac4417858d10052f1636886030c12236419d8bc48da32ecc79786d09a3f1a642888ef299fb078416a4cfb8b1e18ac11c824320062eca675c68f0d22313a665c1e50ce52f3e3478691179d14a62948bb2995717dc30c4bb38b1e1752397c6090e5d2ebe7c78bb308ce2eba125c1e5049632ac4484caf8a9205bc859853112d229e2656cebf1c5532ae3a487d2994f24343164ca59046163c8bf4ca188aa3ed264cc0671ffd257e4af8808992719dc2064c659a6e1682052c01d005a029262ec0bf0ad5309628189ce890f121c1d0837682a31efc41781509843146c7254c1b8572264e16a899305ad3066243867098130f6c1bc8412977f2efc24e4bf385723b547624bbf82220b5a052c12f01490546347855902a12ef62ac8c7e8fff1f143ff4bb98b2222dc3f883db08ea14c25d3c53d194d2e9629c853717d52e7e30186910d952e763f6882f0d952e6e21f83f09717155c4654b878896155c2ba4b838f8a15da116c1cf04591c062ff85570e011e5e3cb87aa814b065407280a496ff0c0c5834b7d86062c2a569cf3f1d5925a60608968959b10e41f18412958b015c4b4805714f310fc2b540c98a6e0322113ca790655077e01181df044e034a560c081005228020b3ced70692059c55fc14905e92ae62c886010ba92a9e09282d69547180c74b4aa1865a0cbc0418a7895370204041832e82d705ac5004a79858a0b1c0194a69810201fc0ca422d84fe08b251ac211065d253e19585df0ce1225e29c88969103253c180888094330da41f84a1788fa154c8ed49e988fa476a4ddc5910c12448c8a9499383163b524c8c34923bd25d630385bd0c5125a606681b71ddd1e5610887949257156427c8e96915b0c0451b4747857e28622bcc549032a15e41f18fac8ce719ec40488231dda1d14169824b010e465a202c44d01161012305c1e51d81101e2ac8f1683072074046c68d0c0e156488d4057807a19fc2a28673007a151423f852d02c2)) (q (ReplayFast.packedGroup 6 0x14f46544bb5810a2ed2606c1b7065930166028e6b1bb208fc7274c05980a08dc1228dd6980b375411d8e4c97ff24e45e74bf5887215aa5ecc5370af91e560b6879497a309fc1174bcf890a39425e6cff30a5d2f2613f82850bd106b60d681489777073c11840fb81f6056c0a98d82976b0da40194baf854e099a5d6c335202d2e8e1448232973f1a147ca4b8f8b9e085a5c5c66f05ad2e1617d82f7036605225bfc28d04112b1653c853095830a4430e4aa7856e0bf2551c2b71ca128d61f2841285fb0bf417a499f8a9212340b6899f13472e6c298499f8a92210429683f102da3b0a4ccc1690a59265e1b3896293270bec4c6c1090ce125a608d803292c70aec15e803292730b0449c4943899a19c249fc485108124e61618032926b18743234921851e0822487c557108122f60b68530823b154c7498033023a12b245bc54f216d22b604f91ae9147250c34e866f05ed227627f8c2c9127152443ec1690a61216e34d885a82030404081867090b70b0c17b48518aaa419a420c5490a551fa62a486188fcb072c6e74795891a14b23acc34b20611b2e2fa86738a9e4202305c33b0c15197627e8a2289d7423484944e5860227620dac4eb036a1392329cf8707a1176610885668af305bc298456787b6176224bc6691df112562c785d2882311ac1eb440f96220c144ea440d8c0645048cf42e38f963232162c68f0ce61b2a154c68f0d22315a128c1bf0079090e36a885a848316e4300824083bf154c25640a5946213f4672403d807a15e40528d0302de306c1288c0e814b00f40528b5e81b705bc76b40a581b60afc15c80a5007a090a06dc65301b5048e27c812283bb073c78240db814a00f40ef85370a7232540ee8caf01b632f43308559081a335455185bd19a1090e121899917a5090e181884083bf077401e80a501b605bc657832d1dae11d41a08c1b03be090c19d8ba3175a339c43e42439efa0c0c2ac8c4e83bf1a1433a8bfb180a15648858f7e8247141451440db914613e465e40a5807a15e40528c1f0cba0afc01e857918d20c0451d40a58572104201ec579007a0ae415f8123014a036c60940a58552077c0528553024600f415f82af0cde05bc8598caf0a62159c2078759022222b20efc579024600f433782af0b1e02942a982b9182e2eec19d81e50fd21f940b7853107b624d2052c2a90486077c091803d057e0abc16280a50606310c24a849705c50b1601e82a903be048c15f87588553048c01e82b915ed090e12181df024600f415f86630cde05bc2a490b30a62155c1ed87590606310c154889d186e103462f424383be048c01e82b9057e2f44345858f0cde05bc2a490b30a62155c1ed896312f1048e01e82430f2a21443ca82430af22f2419d81e5133e268c4498553007a0afc16382c50cde19dc0b78caf216614c42b3840f0222048c49c80330a720f9465b4893807a090c0ef879510a30afc7224795807a0ae41218afc85c7079419d8ea32285090e44988bd007a0afc157866f02de152442885310ace0b8c20781110f2a152412188ad83ca0cec169875b0f9e450c1bc91da8f2b19bc428856702de1524298840f02460f6c2ab82b9058a22dc3ca830510aa22b23cac2bf05722f52171c16f0a9200f4337853107b6224c4288557117a243c171850509fe22dc50f42e382de1524337853107b60afc49087950aee14dc17149218cee0cec443853716fd243e01e88bd0572243c48ec4ff15e5243e01e82b9117a05bc2a4889310a2155c337853107b6198c48787950aed243e29b8ba5081a227460047958f7e1ef43f18e9521061e5478a48bd9126077c2a9803d057e0ae416382c5055e19bc2bc88bd02de14c42b3840f0246243c2a98921123a22b2490c3db0aae215c2c7867703ca0cec3f488090a72220401983e5116e32d2487c553127a22b62848e52912700f43378cae881f154c2588195081e243a01ec6530079059e2fb83891fd900f60ef803d02de3b5c5be81668ca70774329416782ce00f457b46b782de0cb20b3c6b7007a059c41cc9cf060a2c2a1c3c38709611ade01e85790822305a339cf91098d104655381de814b19dc0524359822219ca171c9e1060a2e12123c603048d078e5c1881682d70c144e141518f4e0542052c6a503c500f60ee86530cba264c0b5816f1daa0cb45008331014a00f40b78ed704870c0c56b403d84220d0401e853702de3b5c5bf40a582de3b5c1a6814f195e1984108857904860b8c0528ad485c713e46068bf6848714dc5d28bcd17ee2ffc20685590b1e2e7c60040a58682152435b82e31072467c44982430b320074097851b014a06541ab83591ce2104436348938a362ebc7064839901e20343f18e9521063c541ed85570a5d00f619d81e50a9205bc3428677199620247bf86570f9a155c2ac859d0a5e16ec2df803d19e91ade33b87ed10463df441787e70aae224c7f590828ce70de4259465d8cba0776560816f1daa28041988e8303b919760ef865388fe32ba11ecb07060a272a0efc57903be340c5e08cd70a6e19e411e866f0572307c19d87ed105e345485985570f22344a11ec1df0af2340c66b8679178214dc4cb816f18363b5c19683311daa280460f8c6906823a0c0ee833b0d2220e467841df8af2306c0ef8c17047a0afc4568c60847b15e40ef8c1b182e2f3c2bc8bbb03ca) (ReplayFast.packedGroup 6 0x21401380190102215c86d81c30256150c298866f05ae07d48c390e283eb215c86d80c1016e020404281c30a8614bc2c18ff5003200ac0fa889f072202dc00c85b710e907d605b90db0182070c2a18081010a14bc0138c1f029214c4333866f1826131442b8ff5003222cc01482f906820d5c0fa886290eb3d0c1ec486390c621d427e850312b921d603f8083180a0c1c47d48638d4221d443f88631a45436e0df90daa1c716f445950db8a922f3286bce1b105d2f3606280c1010a02045e650cb80fe020c35f8264a18f08fc11d8df4a18b17ec75348b3916623da6c6c07f0032020c01481f304bd22ce2db857b0cb6030406185b70af6020c0408a9b11663a1a6b0cd8b0989357e6af8d5d9b1a357411b8d609b1b08ec11f8d8c9b2736942cc8dae9aff15ac2a185309af335fc6bc4d8b8106020486b4d5f9abe362c1228d92a183145c87b46198bf2186285cc02f091641e47b4cf690a5525b64b68e2aa16f2adc29b8ac2955f14ec29b8aae844f2a841108226954300cc0ba8aa0a15f0f8c2b0852a930708944c190ad84ca039c05142299d8a433c0278228a14b0cfc29d87eca1470dec715509f8a1a157e2af85889eab3d544d24ea1888a190243bcea110ed42760ad82cf1385426e10e832a94cb29945a95097837e269a2cbc2cd059e165c4045091844a447a79bcf370b3542362c69180a0b7158c82d508b9992141450f508589fe140c519507f956e045c53e5073828e00b41075071993a190a835c9d10b76274a834c5bb14a10c861598213064141863488343067245f282ad0f91ef22242114c225045207c2738c1a51f8924663008e711231413e1498d24a06319fc827501ba0f23bee77d852aa02f0d0418e4249866e0922809d0d520c5400e02480a89fff0aec16a4c9d888e3272653cca70b41232e1f488ca981b06c46064ffd8a260e427f6c0591fd9395613b827304d639527f6c05b00be35f214ac29500d53fae33f85450d8d39862a98e609fc346542a585071fb701442554fd786860ad418e4fd58c6e471a7e9c0ff020614b27dac55309613e962dc86070d1a3b6a7d0c2e51f4132a6041828b19513e8e67b8a3d09ee33727d0c27904013e7621888fc9f3713c42db86a51d6e2cda7cbc28b04653e4e33c853f0fd93e466d78da71b6210c40e3836119793e262de8b6316de16e45b445bd9f122d842de8b5c9f1316ec2df8b66821b06bc193810c852b3d5414a4f7d8a26219a50cc43514310c7e15a831e9ed306c40bb473d839208dc39e46df9b56369436f8da89e5301ec13582371e513d8e135829c9c0b0b947024dc185ca37020d6c10503593d4e21e836f07493d460f78fe31e9f0adc02782d68fbf169c8dc87390fbe17020f4c5ab03d20e5a79cd07d072e003600680131d1d3cbe35f82609e2b17e41304f0587d241e2780c0fd02953bce0d9814c86531584194852a978b1d645e290929ddf1084228450f8daa143a76fc53b110d309e23b84f5184e127276cc6771f2a193c0b84ed5824a3c4a767c12521bd3afe2f98a9285c7180c17188909d5b181c88a8e450f9625361a087f712990c261728cc120360c22755cc8506863162752c66905a93a8e73690f89ce30fd43144e6d868233ea735cceb05ca3912731c5510839398674984aa99f310940d18cf89ca70d040fc82f69ca31f644194e4f87de14aa726c28906a939162338f7910ed386e19c87ec9c1b03842128f289a4b163c3e787e71a4a16725dac0531769329633b8ca49bdb0ce46ce47978a7a13cc3fe879709cd0b463e587a70fda1684168849e9bb303847eb4dd780b23e921bfc3f506fd37561748f2a9ba710bc8144dcd8846360e25d90289ab303bc03081b71fb53536041828701a5351621483650729350e0d090129a7f15147a8495b8de601b2491c923117624f6183884a90cb34fc46b485d90ca023a41fc16f107d216629c87ec90ab10c40e38cbc905722ec49e8859105605846a188bb127a1a0c032806305ea0d041a486cf060e20bc7c9885c9057215449e8d430196031c2b586670a5a15144ad853511ae35141a0857710561ef26a2c6a10d3e019403182f490e314e44384d4390aa234c2ac88d69a7f156404748658ab2219249ec8551247235c491808f11e5248e2ac88d291030b9c1728e1a90ab1a7434c8855110224f242ac69d1a7e248c18288549a7f1a7442cc303060e216269cc69d0b8534ce2ab8c8e9a4b2ecc0f0821104c134562fc86db054e191267dc29306b933d678981f297af15345eb4ceb8d1a3732673c6c31d31269613889a493130ba44c4450f8d32143a428c09f10a115e62a4857882cf15440b3496f8be625ba60fc543183d1e562a4879499cb15148784ccb81fa222220bc05b1ea5105620b86c5082933061729138905309bc3858751105132f62d78ecf1c6522de45b803c996f15d488286ce996b19dc3f64c31854a0a7c06946ab867230c2287c50f0d5532be34484fd0d4d32ae15e82d6995303cc7c54c9d850a4532452c8a50c85323e8a3919e991b099c132829f046531c64e5830715e531a65e482ac98bf01fc042841a986f02040428530985b050c17d4095812a1062615c54918550bfe0a282fe98572104298906b0362034a60cc69d183130a68d386488493084c1244c1f8abe43ea609c08101060cc2607cc0f199e14e464e4c0f8a6e))) (q (q (ReplayFast.packedGroup 6 0x6840ce8da11fee368a8a0c02d16fd44ee6d08155027d44e626f8db89aff06dc2f28d7e9c9b0c9c0db8e4ca2671cdc6d3512d8b9a08ca008c011002604ec38a81fca2231e0c3c28ec71e6604ec00781fca15716ac30d86371b7503b603080ed01a540e62f291a684eb01ec13a8f728b07160c2b55009884236c47a98db29bb30dac8994dcd80ca34b4035806d1b4a00d40e6803b00660dac6d74dbf82be3e7c6db498780c203ac1e181ab1b5e0edc1e48db11b6a0d8421183cd1b7607d44c3844701a609a4145828f1b5240246d34b9b84d209ac1368da922d6369a070cdab01c209c4312916d053208dc6d44a19829e36823bcc1cd003a36943bc8f42928b36a46d28dab04be08dc571477983aa36a40f080ed1b56097c11b83b9075a36ec6c98ae28eeb10bc3ba8db8816702cc6d381590ef201943c187871d8e1bdc8d2813d027e368c00180ab033e0684040806d1b5a36e46ad828d01d611e46ac8eb91b76261c6da47798166369c0ac87791ab6037403586ed0e1e04f409f801101620e523bcc77908f2448c6dd477980ca36d43bc8431085210bc6de8db31b720a3c0428ef48ef340a41df8dae8167056413682e9038e364405987350e723b1c3c38945027911ee23c8da7079a0f146db8daf04da056417483cb1b6a37343c187851d8e3ccc09e800f03f511e606c8dbd01d644b206cc5ff08f2368406c847b1b5517060cf911c81b30f146d7843106fe0f346db90290f063b1c7688da50b82036416e83571b5a05640cf813e8b830e4c7c8447b81d63d0c07583c51b5e0dfc2188061003e01146d2847b1b4e0f346db83cb205236d43bf8f710c4a03847ba87a108a2114c1f983f90ae236e40d5843f1736353426cc5cd225636a223dcdbf0b5e1e1479991b888f3407c6de83c51b5e0d8423c837f086234b41ca87851e6611ec6d58ed11f32369416e869d06ae36b413e8d911b4e0bb471e867109b214763648db888f736f4218837f01d60f146d78361072a3dc43d0844b034e444431280e11bb236dc22983f90ada15c40e18db90a4e14740ca437f896a0dfc6d08479834e11e21bfc4bb06fd11e6075903902910dfe1e68db6807f0d8421181f5130e07a42cc8dab01c2189c23d85ab1b4e0a3c01f839508f211046d98eef21560dfa23cc0eb00c219040698da1035611e201fc599007e0d843bf877906fe36cc3c386f70f0a1f748988d5b130e07a42208dab0c4e28642e0513181be01ba50cc5a51b7a16ac6d3828f00ca1e1c37b8f7103ea108c02f80e120de28646ad80eb01a6065c0d48f7304de36b223dc47b072d07a64c391231b6e0f0c6d7836101d6108c7688da51b2600fc0f48da7225b3d0c00e8920930f448c6db83c31b5e0d846de87530c4236ac7688986a247448c1c984f10b6e112c1e75123808e01d288ec3571b59446e070862708a544463a983cd1b7543c66db83c31b5d286603e8db300f636a43a98dbd051611042f2861c930f16946c9912908f711ec2e047db80f6261a2e2c3cb1b76188c2d78431079236dc35285c50fb61df47a28a18a03f0f2c6da4f659eca1d3c4d24f658b5e10c47b8873314330e5c4c7c0131c65223e07087b984f63e72205c40b14311dd621484231b6636d40428d588de302ac2d3897b0e721dd437885cf111e36ca378c62303ea09b480f8427086636d46dc87b9000a072c6d482891ab21bc46ad47b98c46169c1368f6503f91836136805d1d1e1c2c14d81c503961ee411a8da90c1a449477085cd06462802445c5a7111643c2447c1970162263c225913d087a019c31185a704da44dc6d4897b0e723d143ba86ed0c1a1734447840b1b5e41bc1d98d5a931f188c2d380b1032e09b46da87531b62019c21e836f131e36b488891371b5225ec39c87a30eea376430683f30b9a0fc24c7c1a30336263c6dc51119b6a1d4c6d886232222368c0cc819d1b4236e4889c4df1ea544462d380b10a4e36e40d08da1020a06f48aa8da912f61ce43d1910b8ab6114a445c0010016222a381c07d08421c0a7e1c9891b413ee60cf8da109be06b2704c0731ab5263e2938da28f1336840ab8fb88ea726942d282710c4a0384211874f0e961d4c7b887890f4644a41cd898f1bb2114c1af83650ab217341f98db3173636e26e2c7850dea3f0c89446f18de201ba6dfc5af06c210c41ce4d5d85aa3c4c26bc04f0255134e2818505198d132e26984cb0ce108fe26b84dd1e3108ee11d823f046e371211dcdbf0476382236fc6df1bf636a41228df28dbf431c6ae8dab01ba1b7a87ec4e30ce143de49c90c8a1e7051434e84e89c0338048798a61022e2962879c113022a2dd2700c9e1135204644ed49998a9226621fcd0f31c020fe46da50f387fa0fd46d94ecd81be3b34777480b80a60e423cfc0d710150f7e1fa8eef0b9e1e7c3c583de9ddf0fd477750f184f61c0a877c86304c943ae3798070a1cf270c4e58119134d439606f84531f5201b2871d16d22d2099286dc173239525160088394910322044a249b993722ac408b8a769feb19b42f18e86979314dc29d8a4a94d32f340694177821605da494c5f11792184432248fb824a29a243ac87512520cdc47d4a698aa629a2609c08501064072602c4611b2d2576226857c92030dec06448b388ee13d424e4875866a0cec4804863803200a40f9473d81c21cf20fac0c1016e) (ReplayFast.packedGroup 6 0x187c31084ed1b7909de6ad8571084a11e413b8daf075636ec0398fa9223509de6ad80590ae2109423c803b1e7a09dc8728f851b5a124c30f862504ea36f48e38da88927019c2b88479033a068c6d18dad0102057c79e86f70f46251421e891f1b5609de21e803b0ae21094872861f0c4a40446de41d980b215c421284790f8e1e744a2836f087a402c24941d7862234b411f8db903ae07642658dbd03aa36a413b807b084e11e41d583b91b5e356c02c84851e32138c6d0815703423c9c79e431180620e947a982f3088636cc6de807d1b22369c0ea8da904ee07346d28db908f200fc6ad80390b0606840d18da1062236b26c8c4431b72107c0e28d911b7618841e283178b4e09ec0fe87390f460c5a6c8c3b507720eac6db8d5b1b5e0fdc2b8803b1ba12e3e2e58f891b75269602e81cb00f611e41728f351e56368c39989a104ea36e40cf8da1020a36fc03949879b5241046d6433384fe0cca4abc5af22da369a4a2c479089636cc1fc8421089d228e1428f8a8fbf1ce47a287870dda0e5c00380708dc71b8c0d1911c8dc711e4218805f04ee01ec3e386ed0dc616bc6d391690fbd1b8e03d8277086211e4371486985020ab421f87751b663dac3bf878b10d2222e4108da890d310fc6d98f6b0f0e1bdc23c824f0fbf414c6d247799b52071413b8b8e8eeb11e4071803f1ab61dd46d3828122d245b47348209055a36946d48447087e071411a80391b7a36cc13b85cf1f56085a3bac03f1ab6108c23c805f01c616bc6de8447050a185c81185cd1b5a1dd47e580d31b5202040e58dcf1b451dd613c80631b421d8e0cf8736853701ec11b829a8ec33cf46d746e1875636ba23cc0df0789038e07183c4868f0ec46d84333849e1b82071c3331b4e069c0d281a91b42368c6d682eb08f20d1c0718ec7000a43aa38dc27b11151c660ed823287f703741e243b784e20eda1a3c1a7034a36847a48da2852b03741378295068e08d411b8da9061a0fea199c03f1ab611e419946f19d8e1bcc03945a9a2c236922d1c03f02aa356a2c1c4251bad0cce23d81a91b5a06946d181d703aa36a41998319138d11ee066820888f3069c1e4c1551b410e6e261839a878b00fc6ad43bf849e0ab21dbc62305390e061d38dae86ff019c0fa80d3226e0a341418da91b4e36ac03d81cb2002037437891be862f09ec20f8443086e10f46dc8db51b66037c8858702862300b40d982ef028d0bce22283a483d303c46d540eb81e2190206cc423007244c437b87a30dda1df406f80d91b7a18842d28453133a3dac6d9843f0ab236e206cc0cf084600e489886ed0eee1c6c3be82810882111c6d98db906ca3dac6a284c3097a16a42d184b51b4234ac0a49073035a03dc1778da312e236b40cd8311062e058c7e783dc81670a3c30d4075877236ea023c365072d01161738da0807f03646dd80751b6200fc6db804721e236b435280451f32368425d82e7162a21a4584404581b236ec01f8db70d4a01d46d891231b6a0efc6d7804721e236b40fa806105ba01146d28d930166368417986b116c502ce0cf84bb12ae02cc38c8dab0f0e0a046e98ef51b7101160238045039a33d203ac04701b236ec0fa80eb06fe069c0f48daf00ea36ac1408fbd007e204c21e8db7082a0fe47cd407585260dfc02380d91b7600fc7cc80751b6e0bcc00e83b30d4a1ac44908db50c8e36f43108b6e86ff011c8788dad01b236ec6d0837f1b72261c2218db7076e0b9c1c043b7808e018407581ab01b236ec0fa80d3051e36f47de8dab130e36dc8788dad0ec61d3c3b0870f0356067c1738159134a04fc6da84b50b050dfe1db837e87871b246de43b7808e1de4490438182b20c2a1bfcdbd008e43c414bc6c91b5907a61e18db701b236ec1df83ad1b6a448c6d840479b4e03646dd80eb03d236f414b8dab1da23d0c6d280471b261f7c3108f91076636d214bc37f1b6203646dd86231e5a0eb46d28d930fbd07a66d380d91b7607a46d5837f1b620a5c79683ad1b2625121bfc0d91b7600fc6db91231b6a0efc6d783610b5609b40758f431e5a00d46d28d93038e0e0201fc0d91b760f247968db5076e369401f8db083d303646dd837f079236d41db81e91b610dfe1428da701b236ec0fa80eb06fe0d5c17a8ea108f50dfe06c8db71b763adc1ab8dad05ca1a9458a40d9877236c406c87751b7a36b41bf8dab078a0a141e68daf1b6e11e46d382e508f63e646d084bb033e255c38c8787239240a420f90aa88f7018417a81a700ea006400d8c9d1146052223cc63723aa3c342e5437f86fe108c80f437f878a36bc23c8da717360dfc814847b0f0a36847998d908eeb03646de82910eea0dfc8788da7078a36bc81487851e660d5c6d5826d08f636846c8cf9905ba3cb46c88da4a2cf0d5c6d550f1a2ce01d201fc03f224643c28b3c01d16fd457e1d78db4a26b133c48b49578976056409f4297888a03ac03080831c420a2c6d680d30c8209e40cb81ab034a36846dc82eb226a255c38b87730ea23ccc6c88da5039e3b446d58347061a186c115861f046a0a5a4abc957076e36da800c1f50b56169c6d890011b79457618c8164801f067c02d82eb10863dcc7c18733001e080a421c0090016210a8abcda122a30bbc6d6498d820e26328a3c3a91b6d45160e4827303f9450e0a38da0943312d42618a189fef)) (q (ReplayFast.packedGroup 6 0x3f9c023805d1b7a04146d182911b5a0a2c6d48319016a03dc03ac0750e61017606e8731008e01746d582811b4e0a0c6d6827f1b52041c6d882e5103d041e023805d1b5604141418dad020e034401783a51da6147206ec1051b46011c02e8dab050636b413f8da9063202d407b80758e3a059202ec04701a200bc016805d1b4e01d46d883a50286082a03ac0f7020a368c023805d1b4e0a346d682871b520c6405a83fb00f21ed401f8d5b00b210c4793405d87f602d402381051b4601e43da80dd1b7210cc02e8d5b021236c40b185a700e9058e1fd87db1b520a247408dac82133d942e28db480bb02d402e81051b4601e43da8f731ee21c2c79980e3021236c42d78e330e0a004c16e839d096a0532084c0b5020a368c03c87b51bae1c6c01d86e11b75037679a805d07f602d402381051b4601e43da802f0e163ccc0848dad016a04146d18079008e034401780dd1b6216bc740410981a20a246d481cb1c6603746d840b5808e034405e81051b461ed40178021004e02ac0ce819b1b7236b475c803f051a36f46ad8da701ba3e746d84047820a368c0178047021236c405a819d1b72037626f83a4816b009c01080e3008e034c89e80b51b7a03ac6d58625084e03542718dad128a369c0828da300f218340848db101ba36cc05a8dbd128a369c0828da300f2041c3da85a71ea636ec26a8ed307560ec41dc8db71b7236bc6da81d91ab5042605a8dbd004e0084071804701a625146d387b501aa00fc7ce8d5a81bb02d46de842d004e0084071804701a603542718dad128a369c02e81051b4601e408387b501ee03746d8810902863b4c1aa8db9061a06747a08970821303746d88047005e0e9206ec0b51b7a25146d385af02c502d6013802101c6011c06984e31b5a25146d381050212041c0178d2d06260c6c6d980b508e219c42f18ff51b520b740a18f2b0e621e2c06e40b5808e186c30f80e3020a041c2718dad0626009c01080d301aa368c3da80f705e202d41aa830d1dd636ac14e874d0e3a25c46dc84e10f750c6e2f085e5016a19c2189c04709c62b046d64163804e0084071804701a603544a28da70f6a10a401f91bd1ab503762e683e105e60d946d840b585e23a1a023c9451b4e03740238da9083e01740828da300f21ed405a8db1088610f42228db91b6636f40ce907b0b9e1c34376878f075902d64a28da701ba011c6d481cb083e01740828da300f21ed407b8d2b0b0636f422384411b7236cc0ce8365016a3dcc3868e8f0e3e3dc43c785ad0b6225c40b18d4507ba0c4c18d84bd1f9d160e0e5841f020a368c3da8e330b5e1ce43ed8787033a1c246dc8365087e36ca06ec4e31b5a00fc6ad80dd22cd011e20f89451b4e04146d187b5008e06746dc8447088600fc6de8db111fa356a023c41f128a369c02e81051b4601e43da80b50e163dcc386871f1e663dc43c785831b7a011c21e8db10b5e263c384c41f072d011e0828da300f21ed420f89451b4e017405a871f0e1a1e3c2c18dbd1ee63dc407b802d1b661c24119830d12e2011a384cdb3083e01e43da805d0e1a1e3c7b98f850b9a0eb2023cdb9088636c42d78046875b107c1f0836506c636c46d783ad0752356c2aec55d00e5160e20f80f7005a111422384411b6236e46d9897106ca374a271c9451b4e01740828da300f2041c3da80f7005a0d040cd87091f223e6438f84e3083e111422384410e1a36c46dc8db30f1e25c41b283191e920f82271c0270042038c0698f990e3e1c247c881051b46066c1a089451b4e042408380f7005e00b423884e31b66160c764915d1b51138e017870909c63e6c6d88f91020a368c03c87b5033625146d3805d020e0424013802101c6034c238870d0f1e0d9430e85cd07c1138e3848f91020a368c03c87b5033625146d3805d005e041c08480270042038c06984710e1a1e3c7cc871f068203dc0168d2d1b723e9c6d98971063236a476485e30b9a19c41f083651b62138c1794fa79b46160c3f2c3f10a8e14b22c1c05d0b9a17943f28da888e334b42388db9085e10ac6d88db305e6160c87e447181c634b47cd8db1084636d423884291b6511c630d846908e2401433884e10ad53e6e26f82f29f331c247c881051b46066c4a28da700ba01e43da8021004e038c05a841f01a63e646dc8f9b084610846d891131b653e6e38481051b46066c03c87b5128a369c02e8f91016a009c01080e3083e36427ccc42522793e46010802701c6035423c80d3087636d2384c021004e038c6de870901aa11e40698db5087214727a4c5cd1d9236a2384cdbd020a368c0cd89451b4e017403c87b51e6a1c2c7b98f331ee23d2425a8f8b1b6216bc1ce80130e113e2e26f851c9e9314744a28da700ba04146d180790f6a066c79a8f731ee21c2c799802f208e36c42d782e5040740941014f35820e04142198431085a36e46d88db31da63d4a793c0b50e3e0592764c32d04653a8638587731ff5374e1f0830d225937463a883b69b2705547d34d91a27a034a6bfc1411d9235123dac2690f6a251601682088f7712346bf47b59b4e09b46d5879d84f244722c1c4410bc2456a2aec15f1b6d132e2b884250f461eec88d8dbb075636bc249855c84ef356c2b8842508f209dc6d584cb1b760eac6d78f3d09261bb43da855c899711e4039843d084a11e437b87a308a6) (q (ReplayFast.packedGroup 6 0x1d607180d508f236d40fa83fb1b56228c6de881301a636c421a912906ca36ca02ec5f504cd016e3bb888b06ca10b43be8957072d011e07a88a2808b02140fa8db31b7610a41a3400f816a36c402e8da3001e10bc21483ad1b71003e06e800f1b7a043c0228db900ea04ec0b18da7016a36c40238da100b61ed40108027007e32746ad8dab0e0e03dc3c287871e661bdc09e813500e503de05a8db1008a36e409d805d1b4635141d6400f81ba01146dc80f71b5604ec0238da102c6369c03a87b5016a36c42d7800f223903de05a8db102c6369c0228db901ba0084013803f1dea356c4478db481bb04ec0b18da7008a36e402e8da3008e36843da80f70a4e36cc03e80dd020e36f41488dad033e3eda083c0dd00ba368c0228db90a4e36cc09d81631b4e02d46d880471b421ed42d7800f1f9a36b42e782891b510376068813b008a36e40238da101ee02ac23c83fb1b6a36ac06e828504fe05046de8da90e221e2c083413b82c6369c0228db9016a36c409d847907f601d46da8dab01a20374142827f1b7a36a42d79173118a041a09dc0b51b62011c6d084bb1b6e12d40b18da7008a36e43da803f0276356c7ce8dbc84eb04241e68d5a82c725141438da900f61ed41408dab07f6011c6d0805b051a36b40cf870d0f1e0a3c6de80451b72041e02e8da3016a36c429388211b6501d6010802701c6035423c80d3087236d2022c0751b4e450403a8da7005a0c6c6d680b51b6203dc0238da1008a350c7ad80751b4e0684261805b0f6a3e0c13a8da9050e043c1e1407582c601d46d580b51b620a746de85af020e011c6d081a109861ed407b83f910863e0a083c0b51b62011c6d080f704fe0a0c6d48dad05d6041c6a1429d80ea36ac0238da1034202d46d884c30f6a03dc1428f91021e3e0c175911c821f01746d1802d00f601f46d4810f1b6501d603a83c4840717947cb41658b5e003203ac3fb00e9043e2f28175046501d60238da10f6a068439b400da0fa00341ce405d80ea0172076c423227901d603a8dbd021e369c0238da103321ed401380e3050a3e440b280ed0e6e356a0b2c0751b7a011c6d0819900f202d46d8805b0f6a107c22084470e1a36cc6dc878706ca130c1ca405d808e36840878da705d2017405a8db10042009c071829d076636aa09dc447122d017603a8dbd021e369c0238da1033203dc148828b1b5a36a418c805d02c901d60878da7008e36840cc80b51b621ed42d78431091201d46d583fb04060bac09d8dac80eb122405a8db1021e369c0238da1033203dc13f82831b5236b418c82eb00ea207a244c0b51b62043c6d385af008e368424482e907f112260238da1021e369c174820288e33dac6d94203816a36c421880471b4206643da807900b61c343c3870b1e66043c6d385af04050fe605a8db1008e368407b8021004e038c06a847901a636d421c84351b72206c6d9410f805a043c18dc3fb1c6e36aa087c161021e011c6d08945050e0a346d48dad05ce0c6a087c0b51b62011c01684311b7a0a3c10782c3091a043a1d9c0471b42066403c87b50e260f1218dc0471b4201e40cc87b500b63a8214ec41f0846364211cc4371b69058e02382e91b4104ee14182891b5636a41fd87da820b1d447b140dd808e3684010802701c60a7205ac0471b4203dc0178105074a12d411c8db5075e0ecc6ad8157016a02c4057813b1e76058a05ac02f020a08e46da83b31ab60e9c6d7803b075e011c0ab83a5096a368407b80b51b72068409d8ec721d502d611c8db5020a02d40238da10042009c07180dd1b560a7681780f51b5a3ef41758da681bb041411c8db50766356c1d88dbb008e3684010802701c60fec06e819f1b5a44f475c837f1b7908e60178105074a122405a82dd008e36843da8021004e34b42258479053a36e426784dd007e356c0ab831b0162067c0cc8dad1b46247c0858dab0ce239342c58da904720eac6d78f3d0dee1e8c1ee84510a4e0fe21eec61f0c4a408c6de43b980763b341d6c5271b6508e66ad8db708f2112c6958dbb07b201cc31383790dea1bdc3a887dd0f460a642298239046e15cc40487cd0d4a167c2e3431b805e04141d2829d1b72133c023803f1ab6055c23c84b51b4203dc378813a853b11e40238da1034210941e280dd805e04141d284b5008e36843da80f7053a04ec06e8780853b011c1e44105816a0b740238da1005a034410782e91b4d02d60238da100b61ed407b80b5083e110c21e8437088a36e46d98db51b7a068403e84790e1a3e0c3d184b91b6e0ea41da8daf1b76188477740b5808e041476386f3007e356c05a8da7053a36ac1898157075241bc6d7431387f601ca178c3ab1b75058e1d783a702c50a760168e36816b00fc6ad81051d8e1bcc38b8f330f6a04f414e8dab015e02d214ec7b50211058e0ab876082130424037413da0da042600281fa820b011c6d0802f020a06846dc803f1ab60e940238da101ee12d42678157027904160238da101ee168c09c40b5808e368402d87b501ee00bc082828505020a0c13f8dbd1b4e36b46d4819f00f602d47b984791b6a0ebc1d88dbb0b4e45cc79983b30e2e356c0ab905c820f1c548b941058042009c0718fba81bb3b1c000895a808b011c02240b59eb6402c0a0405d8e421dcc8264047808e01746de828f1b4e0a446d6828b1b52) (ReplayFast.packedGroup 6 0x36c405acda91b5a00446dd803f1ab60ec46da842701e900560238da7002236ec01f8d5b00b2038c14f80b51b6a11e40a78db100ce0eac6d7803b047236a403d8273039607646dc844301a6020401580851b460e946d984df08420d8c00a8da083b30eac6d783b51b6e00fc6ad849303b108e60088dbb0756019c01f800f01c6093c7e58055073e0e8c1888ec2829f00440238da7016a36d423c82351b7600fc6ad800f01c616bc21187751b7a36e40a78da91faa093c6d98da5007201bc376877d1a8a12d426181c7829236820a7cdb908f200fc6ad805900f609cc0e583571b5a068c309870b0b9a3f4207ac987134902d66dd80af1b7a16bc1a34047802236ec8ea80471b6a18fc5c783c71e19011e0088dbb22da36a407180471b7a0a0473481c71b6200fc6ad8e3d0dc636e43ba843f203a36cc2e791691b4a475482482a715fa3d2c57340478c6e40dc87185f50c25004601f8d5b01c607d400880f51b4e01940a791691b4a071c6d885a51b7a011c05a41c7850200fc6ad81d7047103d600881f501c6169c2d58dbd1b620a1464c407580ca018c1ab82f4802301d41ab803f1ab601946d38063002236846d682790ec503663c386f7226101d60fa803f1ab6038c03a8da7029e0a048b48da501ea03646d8881303ae36d207ac03f1ab6003c0718d2d002203d4839814902be1a746db84cd01bb3c6410440d9807e356c01c90751b6610d405ac0d91b6901d614c8dbd03ea00fc6ad80e304f601d47e580d31b5202d4141897b1b5a3d1437680dd1b6210c48de40dd807e356c039806f007603746d783a902ad01d613d81f5007e356c07180d1083e01d48de8db11026110c21e8db51b7236cc3108703062e06740d181cb1b4636b46d483272292071c6d24075807e356c00780e3002201d43c28f332042051a14cc1f5007e356c0718047050a36d40698479083e111422084471b6236cc6dc8f6b00fa3dc483a80391b4a45a46d389a1223909d689c8da0821308dc14c405f9b62369c136805f08f2107c00780e31eca36f422084471b6636e403e836502123ce438587c71ee616ac79986ed1ee236ec1ca8a19096e0b7413a8db68213003c07181a11b4200fc0558d5b1a8a1e143c38f330dee0a7408442159b7a11046d984471b720d9403e81c500be11e420f800f01c634ac0fc81cd03aa36946d4826b046e0c6414d870b1ee6085431387411ee244ac1ca83970ba2286426084bd098641dc6d0831522a10c6611f8ff6861736ac31383fb088a10f46de8db3041207340ea8da51f0236a211fc1a10346455a0ebc13f1b72109423c91691b4a00e411f8445087a36f46d981d71b7618840378ecd0dee36bc3d184530ae2451a0ebc1d7041108fe07880e31cd104fe0718443027e0a040788e68827f0c2c2218d2d1b560c641d284b509be08fc6d0815706261bb4387820b04120b74146813f033e36b218cc47900620d7c1b3836f1b5e36cc210916d124236a46de862507bd0c2e22183a9099e36bc1d28f53076a00ec0158db31b76053c6d586271d99053e0718fc0827704ec3798765017a057c10682dd061504ee06a813a816702f48b08da507361bb43be80bd22c236941cd86f50ea2035405f80b70766053c18c8dad1b5609bc7d780b2876702f48b08da507361bdc3d186ed0e7602bc6da84231a8a0e546d9835f01e2369405f80bd1b560ecc30b91c709b10ece6d58da501aa02fc30f845107e60fc481c84d8873700e418dc0d500dd0c661478065096e36e4223914c829f003c07184b509763684177814e85e309b41fd800f01c63e143998073027a055c14ec2dd028d0a5e88d82f080d336bc01d844b09e201a41ee8ecd1b660f64100c6f709e209b41fd8f53075612d46d784cb1b72137c6d081631b5a0f744c481990772368a0b1cda1033e1e220a0c03904e20fec7ce806f1b4e1bb4032873b01c609c48958f9d1b5235346d3410f9b5245546d140af815e36ac1fd8dbb0c6a10ec07183cb07620f1c1de8d5b1b6236dc6d7815f00e60d840a086ed0e761df47a280f302c6369c1008da9010632a4320810f1b4202c46c1420181e610ec00780e31e56375416e8da1029e190425a80450729058e07180651a9a458430b8da91b4a1734895414187f60a44145828f1b5a36a46d382e51e563d1437683cb1ab604ee0af8072821f018403181079f86356a07bc28f1cd102be21d8dbb0c6a13b2056c2ef052d02ae00780e300e312d40a4401183ea0fec6d584791b6a038c03480b5102636c405780ad1b420f2400884c31b723f740328da70b560ba43ef820080230f246d081f507f636ac23c8db501c601a405a88131b6202bc05580ad00e236e47ee80651b4e16ac0089111072d01c61e48da103ea0fec6d584791b6a038c03480b5102636c4057807100ea0e6c03285ab1b4d01c63c187871d8e1bdc0388d9881eb07d41fd8dab08f236d40718069016a204c6d880af01aa0d5c6d680f51b4e01944518fdd0a3a36f207ac5ab0fbe3e8205acd5b07f636ac23c8db5015e003c0718285050209fc6de8da71b52169c4bd87390f0e02d46d8912912aa1f7c1b084b51b5e05241dd8156816b356c1fd8dab050a36f41418dad016a037600780e31f16052205acda107f636ac1408da7050a36f42d3827f1b5225ec7a286ed0e6a3b1c1418dad02aa2444038c00300e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36cc7ae828b1b523cac7a286ed001b41bc1c04005801e038c00280b100be01c40064005802a369c0028db500ca0044136803f1ab60fec8de40ab85ba003c0718135228501962d780aa801b017c031800d085201946d9400d800a36d400880151b4e09b41fd800d02ca02ae2d580af1b7901960028db501c63d740028db5002200546d3826d007e356c1fd8f9d1b7a02bc14585ab1b5225ec39c8f450f0e1bb41cc800720d9017e00880151b4e00fc08340058726004400a8da704da00fc6ad83fb01c6223c02f84231b7a46f42d58dbb00ca36a4041828b01a6018c6d080ab107601643e38f731bae1c1c3768733000a01cc09b81fa8157067c0568dac80cb00546d3803f1ab60044136842307f646f42d58dbb111e36f41c9805f001e01946d68291015602b46d09043010202146d18db3033a0d946dc8f9f15820bc42e6878d07c102b669681990342368c6dc90230c6618bc28f86c6815700546d381cb00f6108c01f8d5b002209b41fd8059001e038c3e38f730e0e1bb439984b500e607ec09b81c680cb00546d381cb00f6108c01f8d5b002209b41fd8059001e038c0328f730e0e1ccc25a81fb05d6071a032c423007e356c00880151b4e09b400780e3033e368403281fb0e723d14376906d000e052425a904a80cb00541728da680b700fc0568d5a802b00541478dbd0022016c6da82871b5209a41fd803f1ab602ac0328da4818b04fc6dc4065807e356c03280ad9eaa44c2032d1d1039a00d467a405b802a00441438da900f60a346d6828f1b7a09a41fd803f1ab601943118dbb07620ef46d88daf086200ec0378dd70dda068c0cd805b1b720eb46d1406584d20a3c6de82871b520a346d680ad07f60194062874b1ec5031603d83fb007e356c02c873b0eee1f1c0d1819b068a36e46d182190a4e004c4138db280cb0a3c6de82871b5200fc6ad83fb086236c41d38064815b00fc6ad83fb0b9a173c6d9840b1b5e00ec03786ed0dea1df43a88f630c4618143008dbb0762401c6d840ab807208dc7d840659b5e41bc08286f4802b019407180151b6a3d746d980ad015636c2056c0151b6a0194071843701a607d405640ab802a36d40328011007e356c07180ab1b7210e46a680d31b5207d40578dbd0b9e05042d440ab885201f400a8db500ca00441fd803f1ab602ac0578dbd04e20c646eb80390b5102ae00883fb007e356c07181f501a610ec6de8dd11b890056032801107f60a4c01f8d5b00b2038c00a8dbb03ea189c069841f061636c43a98dbd042a111c220820f1b7236cc16e823f00fa02ac6d082ef105236b2055c4c31afe351400180d8802b00546d88011052600fc6ad80e322c2369401c91310dea1d440708209042a39a2023c26b0211005600883fb007e356c8b0813f1b4a36e401c8425002a36f43128047076a36da00ac0e3088a39a2008c03f1ab636ac05580111b6a00546d3828103ad00560088db51b5602ac0338015007e356c07180c51b4a032c6d4897b1e8a1bb407a80f71b6602140698285050636f46d68427134903de0628da5019636a46d5801512f63d1437680f5002236d40558067007e356c0718421134a36b414188e701a503d60088db51b5600fc6ad841f134a4472065c0111b6a36ac0558067007e356c0718fcb016a229c21e861f1b5e36cc01d8ecc818b00446da8dab0156019c00a80e3018a1bb47a29145237236a46de84451f95031601f8d5b007244c2008cdab01560044056c3b11b7502ae0088dbb1b6202b40578dbd0156369c1de8daf06c20312055c0ab01c60a0473440c5886232f442a81cb1b4a0ccc6d440ad815636c400a80e31b6a02b46d980c51b52020c7e58fbd1b4e018c6d0803f1ab617043ce86e8818b36c400a803f1ab636d40568db31ed61e1479980c512f6369a062cdb1002a00fc6ad8db5015a36cc7b5877f0f1602ac07180f7104236f2056cdb5015a02ac07180851f7a369c6d88015018a36f406591c31b51032e211803f1ab611e413991bc816b09fc1df40ad8156038c0428fbd1b4e36d46d880111b7618dc0628dbc815736c40568015002202ac05a8da6818b09ec07a40b581a2032c06280e306ae36b413c8fa10e721e1c05a8dbd01ea36d47ee851c81eb00fc6ad84791f3902d601f8d5b015e11042388db4815702ac36290e28157004400a841f01a236ec01f8d5b206e0ab46de863f1b6a11e437382e11c66369c05a8da50072267489886ed0efa3dac6d9843f015636e205acf511e4102b600880151b6236ec01f8d5b1a5a02b46da80b5206e11046d98f6b0f0e1bdc89880391b4a096c81e40b5883e36c401f8d5b002a02b46da84790dce0b846968dbd1c66369c05a8db3087e36e43718da904a640f205ac41f1b62005401f8d5b015a36d423c82e10dce36f47198da7002236ec69683db089221a431e86390d8d02b60088015083e034406580c51b76038c057863f1fba10d46de82ad1b7236cc11a80ad1b4e02d46d283331b52173c40240ad86ca00fc6ad80ab073a1dfc3c18f751d8e03d416e823f015a44ea07ac2071d221de2055c4c3015502d61b28854815702ac6d040478ae240fc8984015808e369c0088dbb01c6005431b863f1b7a36d413d85af1b62019c07a8fcb06ae02d207ac443087a36e46d9807d03b100560238da7002236ec00a9037055a36f4141827f0b5e) (ReplayFast.packedGroup 6 0x4782023c6db2179011610982b506860cdc18e403f88ee0dec29e849a807742cc2bc8c0d14f100560db856a802717d411285ec80230fa481d400f83da049c16c400da16e14fc29d8cce801703a405040098bf622b2003c0fb02b2057c6b140058522453a001c6130c3611042f64001800200140788b9b1b5500060038da1000a035401f8d5b000202c489e9133000636c401f8d5b084a0312001c0ed000900060038da1007e356c0aa800300121bd43a886ed0e76001c6d081991b4600040068da7001636ac002913d001e36940088da903aa0c9c892805d1a5d004600280d52256011c2e6861f0c4a44bc6de400f800a02f48b04003800200346d3800f000e368400280d5007e356c02c8f4d000600e420b8da505ba0042007cd2d00f601f403c8da91b66368c0ea8327224a34bc2fa85230e59003601f8d5b000e36840aa800100121bb47a2870f000e3684002800f037a375480c810e8013001406a803f1c11000600281e9000a035401f8d5b00b2001c6d08dad033e00247b987330f8e1bb40008da705d604f2000c001007e356c00680391b4a00460e68005017a083a006c0071b4236b40cf803f1ab6016400280d51ece00266d680071b42001405c803f1ab6003c03d807d001236a46d9800d1b4a073c5da8daf00221bb4387815512210046002803f1ab6017c89e400d9b5a00fc6ad80071b42055401f8d5b0012001c6d0819f000a03541738014800336b40068da70022004c6d7800f00f636a40ea807d1b66001405c8bb51b4a01e46d1800900020b740038da1033e035401f8d5b002a055c01d86ed0e1e0ea46d88d430a4e36e201dc03f1ab60c6c002401582723cec0354013802200240038da1033e001489e82dd000e368401f8d5b00261c3c0aa8138802700fc6ad86ed00bd00460038da1033e00fc6ad82dd00161c4c6d5400d800e07e417a4007800a03c403480071b62137c6dc84d51b6e00fc6ad8dab001a369c00280d505e21e840088db5084a15c4227829722360fdc6d78dbb1b66080402f401181e60012003cdab001a369c1368069096a001c376877d1e8a004403281fd00260e62008c069096a001c376877d1b5600346d3826d1e8a003c0718db508460e54009829d03f5001e00780e3028e00fc6ad8dab001a369c03484b5000a035416e80071b7213442ae400784da00fc6ad8005085e44f4898813d000e412c39c400d9b5601a425a800501aa02dc01f8d5b00b2003c07181470d3a0bbc1768dad04de00346d880110dda37346df8db9085e08fc89e8707000244c2008c00d1b6200fc6ad8dab01c6003c0a382ef1b5a09bc03484b5000a035402c877d002236ec09d8db71f3e36e4217823f239d00462db803f1ab6038c007814705de36b4137800501aa02f402c91611b4a00446db8f9f1b7210bc11f8f2922b236a46d986c9207236f2008c03f1ab600e400280b31b7a016c89e400d807e356c6d580e3001e051c1778dad05da01a434e82dd000a035405e80b709aa137c6db8db902be08fc6e686ed0ee20a542d4400b81e2001600780e3000a36c4005800d088636e40d08da10292002c0028db1001a110c6dc81a100da3682006c00b001a36d40028db100ce00546d38011007e356c071803b1b42067c0cc81a11b5a368c6dc913701023ae46d48dbd0c4a0114055882c808b00146d880151b4e002c01d8da1033e36b40718067226e36a402286ed1e8a375201dc03b00d3003c0718148808b00fc6ad8313002100ee01d8dad001600346da8045000a36c4033803f1ab6004400a8da707f6038c0368da1033206846d18db90102133c75c8db702ae36f41bf80731b760eac034406d896a00346da8045000a36c400a8da700220fec01f8d5b09aa137c6db8db902be15c413b82f11b661e84227829707ed00ee00580051b62067c0d18274801700346da8045000a36c40338011002a369c136803f1ab60fec07180711b5201b46d7803b00be375c376807d00163d146d981fb087a44dc1728dac80db01c46d48083008a00146d88067002200546d3826d007e356c1fd805901c601b47b9807d1b6610f4069828b1b7a00146d880151b4e0eac47285a71b7501c60228011002a369c136803f1ab60fec02c807b1ee601b601f8d5b002200546d3800d1b6a3e1402f8daf000a36c41d482f080bf00ec898400d808a00146d88067002200546d3826d007e356c1fd805901c610dc02f80af03ea034c1458da900f601b47b98f85001901b602f80051b62019c21b80e3015e07d406982911b5a068c0cd8db91f72368a02fcdbd000a36c400880151b4e00fc6ad83fb07620ebc1788dbb0e9e0eda022c0051b62019c00880151b4e09b401f8d5b07f6038c20f805f00e2058c0ab8dad226e36a40568db5008a36f41d38daf007601b41d886ed1b763d142d3897a815b02b46dc8011002a369c13683fb007e356c02f807102c636b40028db100ce109c2108dbd1b66021475c4045815a36e400880151b4e09b41fd803f1ab6017c03881631b5a00146d88067008a3ae2056c011002a369c13683fb007e356c02f807102c636b40028db100ce038c2128433085636d46de8db305223d72038c0051b6201c46dc842522bd01c60028db1099e457c002900880bf00146d88067007e356c00880151b4e003c071814702920b7426f8db9084a10cc2158db51b7a)) (q (ReplayFast.packedGroup 6 0x1894010801705ae04ac2a490b320b243ea319c68b1181078e46b85370b6e467c0f1880f0aae1e9c3128bbe83c714dc0f1919e8c5f22ec49e88f28c5b2304182884a8c4f17dc21e40778db6005c01180770b5207c2312c06700c6353a311d0ed007918862fa85e8808f17dc023441188220b6203bc01700ed185e28c8f0c88031f4404584008c1b145c14683bd1d5d10463378866804b0184033846b07a61044012801712063ff2302c543021117b630485288bcb151486945e19cf2397c2d58e748823019c03084108bab027c2fd826689cf14fc27345d185721ada2e7c6d90b51171e0928b8b1f69171628885191245170628a8845124516c617386ae8b5317e485e45a38a9642622c4c54b0b11167e30086288b07041c33590b489cf13d4273457d8b1a16e42cd457388fe43722b8c67719bd016e3e487d30ece1d243af805a8ad30cdc19c8a6a875b1a1c3458b0e85130a241d6455d97020cfc53f451f88ae11a453443f587ea18a2252c67f0202129418c451da1d21252271ccff04263212270ca6515ed137e36186bd0c8513663a4824889ab08d404844cf8a82324a265cd0319e225cc66b44c38cee19e466b40798a26152c259407180f201c2260c48d091600ca25dc4ff168501ee2fd807a896f06ac2c4449b86720cd453e44978a72150452644939a02156467744898bea165411185e888f305540a98d6c88e337840ad8d7a88db08947d94453953a342a228c4f50cb90c96041889482ef06bc1928176889f035c7ce43f587ea174a222cedd170e42d221ec67f206510e669a9087157110de8348a5688630ba4429442d866a2972215ceb10a7e14f4555442997822f2c7228bc6884702b44de811913ed10866fd8dff0c4a37f220fc41f0842282427a89fc884313dc2818c56883f27ec62084fd1899105e23f848d0255102e8638000880b0e0c19943fb96162c5427f8b0687f31b642a684650c9a106407383ec87ef19ec49941818a7a0dec0c080d887db10646b9841287c31a4c4a543df8cee32b21eec44d0c5907ce75d81f28797159487943c980fe097a1e2c0c312721a7479890f6878711f487f43bf877e41fc08a811318050efe51289bf023227e21dcc53714e50ede74a9152876719e433d8af28763343c2808ce2819315f477f80c8875f416460f43ad8cd2198c3378718874f2a541d38a7287533da429843a7952a0ce45ef428f86863c0a079c0f3051d09de346827685db083c176426d8b7209b21d2c68f11610e761f290b88653150c1944345805a0d1209ec6db02790e6e2119028873317ec0ff41dd84aa07721cbc44322690e1e2a88386872b150c857438f8aa243021c0c2a71e290dfe2fc8bae86fb1b545eb43678a8a3f1a09ac19102690d9623e8fe086c719e48d84361890a30aa1afc2c313250d4e1be87e8868f14ec20243458036267a199c54714690c863408aa28637151c5664319809e3c2218bc129025a014467243158cce4732146c54b0a2a1b542c440898db2022210cc6d704310836146820c862714e41bd84ff20250c4629c895c86170a4c225862c85e316340e385b91a6e0362177c5f920610bb6862803c85d7199c84742e18ab20d0c7bf429d8c0e09a2035c1ab00d50a6e34c86b0853319e48b842978a7a0d4a14ac5fb0d8d0a4619f8808851f10ec002423f847e43fa141c66120790a060f2911484ff16748cc823884fb09f468d86091a3909f630186071a3109de2c8891484eb30ac1f680d304e715a44cc424d867e022c2a08e9d049909c6235851a84df0fa480d848d02560144024896e84db163463f8e511b0909ae2f685e70516186a134cbb90c51094e303805e848b41c4326423b8aa212aa0ccc1990476370a11fcad30b1108e6159833505a508c60b78a0081bb0be417d828d01b9086624b82d4842b1454359420f8be63a9a103c2b5100508062ab8c7e83fb15c463f41fb83ca1f2c3ab8a5f0b3907a62c5864f234617a20ecc0110cd63c120ebc67b0a6e140408b81d70cf614dc08b904483af19648b841cb842632420e3c4f3007d068e7fc901c834311fc1f4901b0961067e19f8339172906760338996833719e44934199810e08ec70382451c3d05ee00e802d025505964dc8165022a04644fa4165943e044c5fe40a781ca029a0b1c6031765055e6b48d6b046e35920a7c1031aa105062ea9183063904fe2fa8a92827b17e47f5413b9df63fc209cc0491a4d04d6072810f8092028a084c6d921d9041e2f986fc820b00c411582310516399a07dc595002103de016801b03e103d62fa822504c903b6226862881d317dc36c846c8163048405840e38db617e4153864c81c3184481340d986f6166a065c38f1c2903167a7904881670adc16a90c903da050c01940b183da4342057c02f003e04a2056c0ad022a045c53d40ad956a044c600407992ee01e42818505197502ae842908a8143021421f914a80fb1afc1ae407992ee01e4674407b88be3aca03cc9770a023312039c0731bca056c6c0407382a605546b8407180e228dc51284f3145d01c60388a27143501c627f86f880db0ff413e8ef080d73b2c2b540698cce19bc17c40658cfa1a6c36b8f0d111a0be41ae8e3d128606b202fc5b90b1a18a4486859a80bb11fc34290df096213c41bc896c80b70acc19e81e50642084c4b3817b05a5016619f808b0a82) (ReplayFast.packedGroup 6 0x2cc2269c5bb169509ce24282728963134c4e843bb8b7a16dc3c582a303ea116c0dc83ba895b069c17a43bb8b7a07d42db878b0546116c23082ab0896345435081a705ea3d4410490490f1a007401680310eea0eec7a181290dee14d425684f10eca001c6248a30895b19d46ce8c490eb10eee03482f5041200740168129095a0eec258478d83ea16dc17a8209003a00c47f28f430dee30823c5c6db00fa19123c4c3570c8d1dd63ba833b066a2b623c3c1bf0f051dc60fa85b70ee21d5a3c2c2b720923d4417b4783825a05ec82480c503e11e0623f85450eff0ea407f85308efb02fc7a14779837618fa3bbc5370a7a2cb23bacaef066e2b523b9c0bb18b91dc60e083570cb2191a3b2c50509f227323b1c351069e116a3b0c88905f11d66350806180c227423abc6d90b451d4e1c683d9008612ca22dc45b08de034a325c64b07a51d461eb883d1e851d3e15b814901fa0b5a39dc1270e751d3636c85f717111d2e7ed84ac81131b640fa85b70bee119412280888d831b1436086448e931d244f784fd17ed1d2627a850313e10ee629f83b88e77047c01947398a7214dc64a435f86be2e1239bc55917851cd6557853f15791cce07f812a8e630de40888fb48e57180c07647218cea2e7c404819b1dda166411c471f83523c8c0e1423f88fa152c11f43c38a0e0f0a11fd1950a0e08fa38ec33f19691c6e19b8cb48e2f0fbc2f3471586863a543b38f030aae0c7c0b08d3e8e27084c0b141e9842207a2388c6030b0d18e62a686388e1f19dc8c0470d85563bda311c2ef0c451c2e29a90ec8c4719fc2a986228e131f243f08bb28e0f366c0aa8e3886170c2c318470580a6415a381c17b05b112960e080d2802f005c2524325802e0c9228fc0170a3d130600b84c08633005c18c43c5802e0f1213ac01704e903ce00b80f2848b005c12241a3802e068a050c017014102ce00b80b2829f005c0a740e1802e038237ec0171bb11be600b8bb4800b005c00246f7802e43da368c0170da1089e00b82268deb005c55046f3802e29a2378c0171cc11bb600b8ca88dd3005c61846e7802e2f121b0c01706c11b8e00b8bfe8dc3005c3ac411d802e0472361c01712c51af600b89388d6f005c65046b3802e3882358c017226d0a8600b82a08ce3005c7d6465d802e3bd232cc0171d71194600b8fe88c7f005c77540d3802e034a22cc01708b100ce00b80328c7b005c74946398bf642f2107c295041e094231bc68121d917162df86b906f617142e146338caa0362317c5fb1525183629e837b062617163278651115e166a2e1c29720c517062aa8ebe89b3136444842658bf6027c13245878dd6413c31544d989b21f4a0c3c08b030d139e00b8f0502ea42d41f485f1064e068c2f58eb908d2024e0498d9683cf08940f38012894f20fc2bc444f88120c9c7824431888e3fca204c5f307d2408c2f5410da16a232c335854707d20044086852e84f7005c2608e4f0065078e33880b1802e3fe2047c0b1011d03a62a38fde818f1ffc07640b98bea1b1a047c0170f3642cc11084c080ef005c090896880c71b64450406196c60c1c57c402581fa0522010c98d0291005e0128021002e018428c821880c303a40124017804a1b5c00b882b0b8a3be200bc025011e155c010801705b6086416a8ec50a2e19bc8169059032614b2010c021004a1b5c43688d2804716e4756402183c2009436b80c70172018c0308017004609ec010807703c63be475b80070cce1a0c2db81250386152c87f90bd06f218342ab81f104b60d741a086cf105e1f2c2d088dc83c709ec28b802480ef09ec0128517096a009403b885d11ad01de0128eb70b6e09ec0f0854b00ee078a010c27b096a009436b8021002e248c2e08ef90cce06fc094886684f7009413d80e98b8a03a213dc02510ca009436b8021002e146477c8669037e04ac16b41e3804a1b5c439886f1d5a21ea074cf0d0e5503262188e051c1501d613d844e804b23cc42584a700ea0092033c47705310096317802511e603a420488d70896031c05c806700c60184425850503c60f5400383790386044409288cf0a6e03220f1c0e9004a031c05c83bb03c6171c0e141e381d223cc42581e30a35102622585b7077a170c42588d7018e02e428286a70386205c2e387c517b2233a074c02511e603a423585ca81d3212c07488d303c734e425340e9909613f423588ed08be232436e86810896019c0308633101e1f2c3c987a70b0e0f541bc81bf110a15042738409119e022c2a586c7116a23742fa85bf1c5623a2012c06700c223cc0f186dd01d20f5c1e9802509e2144c286837911da233c4698633101e1e9c27381bf110918ce69a88e281d32374479862f03c616dc34088e30b96163407488c9109618cc2cd87cf060a20544608caf1a72234a319c06700c20de41bd83d10a26233a316c5f30c4b153485f45c38d06170c31941e391e6078c033806107a20f5c2db837911ae2374425850511c6163461141e38c5e23cc0f18d390c59129e18288c083c718bc0f188d700c60184425851b094e0e2425488c905b601cc03b844d11d9078e030806707a616dc278862f11e6078c284884b11a632bc40b87c511ae171c203888483c713c431788f30a3634e40f18941060a217a0f1c8f300c2019c1e985b70c5e34e431988d70a6e078c23a8e410aae))) (q (q (ReplayFast.packedGroup 6 0xc144eb41a782963c042418866829b069c0a6468b87460f3a320c53d136111462288cc30a0628b220ec6c114b20cdc53644138a8e17ec20e8413013a025c1f186408c8f247457b46418dc2089a283c50714e214f453745078a7e15045f544eb852601f226ed09b01a512de1c6804f09651286345868718c510fe0b984370a5e19bc606443782e614c2044c6f701110d162dd89d3060a2c3a0b3c68710410226044816703ea2154320419d93a20c145864167811206fc044803d0db619040b384370a0d061658f85bb1641059e2fb8948811316dc0b387630db211ac33a81f50c821a040c2854b0eae144c3b88753096e07047a1875107b2110c807819d0c7e11f426e86470e02253c4178769068a1fb441f88270112210c2dd8045163d0d1640f87dd0b762c7a0c2c6410b6e059c3b1843f0f3a135c15c8185060a41aa0d7c1af14ce0ce45c941af867e0cdc54c4167887e16dc0d786db02ce125c33f80690d0a1a8433a81f50fda20bc40986410572433c7628127023e3f640f884eb065600c423f834b09420c6422d82ab0c7e0d1434f48138cea16dc0d786db02ce125c35d876f030a0c144e389d5008a27020c2c0691052217c5878b0d0c1232920b3c5f708c206140b34643867a0cec5204441948a0cfc56b41af835e10fe40f85bb15c60cfc52741af887e06bc55686750fda202440e882f0f9a1f8422083030c8616ec57c8b5f057226ea321cafb16ba2cc459f8b651d8a07848db4441955a20a441d882b10ba214c409443f8db616dc2fb84611206229432182ab088210fa390c82d107906be4378aad0a0e1c820bbc177035e1f6e09982d68a0f141c3ed48738fba2c7a390c7750e4121be36d85b70bee118476588a490d3291c19f8ad890ab04942e382d7071a0e14361484b974a2fe429e8bec836b19bc15e81b4908b0b5416d81210d85141e4258507060a21144e7484b90760cdc42a47c78f8e2f8419b8b788fb719d441287ad0fb60c144e789cb108b27044e3893113a91f6e034882910562114425472180d21a943ed882910aa20ac4258aed161a1c84167895e90cb1b0c03b82d68fb70c0c3ed8af282ff05fc621853b1505125e24b8b2d0a7629220ffc6db03fd217e42a8829042620ea26bc2d505ae03dc26b485d80d22912381c2bb0e0521560348b0290a70cfc33a88250f5a212c0348845908a257c586484b80d22c12422c06903c20b6c5828b0d1616044448041ff8bee07fa360c33f06722dc2079c6c11fde03cc326470188d61d5c3808646894307d42db8341069a0d2c366845b09411e863d08c350a822a0a3d0c53f0a7a2a023cec7a10a7e1e72044ca410a7e14ec2a08add15c22b6c28980888e6b2abc39a8cc690872ccc2a08a528fff1ffc5e48b3a907f01a4522853f0a7615044158b0b160a144c87a483d94820cf456a483b80d22b5a409c069102520b619d833f148520ae0348b06905301a4588482794a2150459848218d121a2c628481f95ca0cfc52845658f02437a21ec5fb087908fe2b2823e82d7204c181816a90371cec16b48139dce2bb2402c6850d99200e52a833f15d1189e29f86268fff14fc29b8a4c89d703341a684ea82ff14fc0bf47df867e0cec53647dd86720cdc52047db95fa2b54577893115ed1f1e19a833b17210406080812a8f77025c20c43b9877229c429d8bf8839705840e547b58a723dec1d247398e72328c29e8cc88f471e8c666853919351e8e29b8ba689eb13d428189cc8f432ca42a08a4a8f3b14f452444bb89762d623cdcaff060e275a3c9cb550a6e2cfa3c7cb590a6e2d0a3c6c30715e1038e23580e28a0f2c6419b8adc879711f428383ca8f1745b449085e88eef1ddc29b853916511dde3bb8b3a8f1304644e1474d89fe30920c2c1850c851bde0fa85b70ad7345407180f301f10c6e18d856a88af11a422b80d287f31d342fb86f707f11e1e3c38cbf09fa287a3c3c50309ea28aa3c1c37b03351d8e36c874d0bee11940c283f88e7314dc29c8c968def17fc73b4627867a046414c411d870a0472269c5430d8d10de3c582f38e722d4a0d6c031003e07c20d2c1ad05e901a62de80690692134a034c78900d216f42db846b01c61dc432087871e2501a63c4834100d216f436d86a103ea16dc3b180e30c8203148248f1303e200c40e9878d0d0a0bcc3c18ed50c4e1bdc0d28b4913a22d4c27e8736834b1a8433a85bb086e069486b8b208f07038c36d851b0f060f3c3a890650556240a3c6c68103ea1b8a3c4c5bd09a7134c320c7590b76137e57d830713a5134e07c8640887f151c1f6406980d216f42db81f50ec61e221ddcd3f087e1e021a2c50905ff0e8c3a841a598923e3c26940698b7a16dc68a86db0776190c26f86470d8a17dc32081a500d20bfc1a287590f1716ec624853916610d163ba86750eb21a94624889909a50bfe15581f50b6e142434e847d13d21d443a983850746047435e863f1e320bfa034c5bd0b6e34541dd86470db619043ba81a50c8617c415582a30bee1b1435081f50f1a1e2c1ed81b906c218fc28d8751073e110c1a2852b029201a23c6c77718e11e2e3ac8c710b762cc457288ab16c919068248f130f0a3d4434e81ab99960bd20d2c5bd0b6e1b6c1dd86430bee191c15582a30c8216f415581c3034a06ac69f46418d4207d43c68ecb0c811bde49785bb092e) (ReplayFast.packedGroup 6 0x6744c082db02221e7433a88090f52260c182871d160e107c01f8b089307272c45989cc82cf0b5433782bb103e067424b8981068a059a4c0c87d07760ce44a2416792c6059a4bdc06b20b234fa4bbca5716a22d144a989d8894743b425181e292e32b8429b8adc82732d6c4ec85011689010602081388d6f1adc1eb49698a8205c24b3c6812029258e21a89d916a213ec5ad495f94ae2cdc0458aea92bb275c22689c8830f125c5708a4d165a0cfc0c34333844e0e0c19947098e1222424adcebb20a103be7a980ef06d2208247dcb2516322c7c58e88fb162d255e29c8537172d255627f89ca86272c6458e8313162d253e23086489043208440582d892970ce44a4ca4f149a292c1e58a48928b0c144d3455d949a0ce458e43bb8aba0cdc1dd473b90ae339439d90de8ff719d43fd479786f61e5a4a1ca410a762b824a0cae716ae4294529484196a6293c4208b48927b163c2c88b5c8417082c8e88ffe90fb2c0c18289c68743022435388150dd6203c3f186750fda386c4428a5114aa0e8452444118a26104423c80310576003a43dc37b21191d9619c8a82801f003c16a81eb103510d63b28b4709fa273a077c3cf07aa10d407740c7818e0c42420c53b10f50cce2fd8d8b2126089c86d821d0d6e0cca0c7c55509820f9483c884110fa063c5fa91ae91b32364404493999e2335c4358d029193232465c44e98066053c07e84e8926720a402480f48817102c6f949278d4e203c3d387cb17e644546798cb1007e3362138c27107a506960d2832c84e309c41ea492381c217a248ac915182522d601983ef03451c5e45a808301621c5c019487f930213f443f49219c8a394c675491f8b160a2a48ec58d0b692466223826a922f18a424ac44b092924563358c36913b227461749118a6e321213ac53d18f102562aa83e9012a09d2487c21102c20762486c5f708c20e247314903a2060fa413545838aae17fc2c1490186f6350406c48e386f6217642e80d88e770e1439d4479824e18f21cfc59501620e7c04188b488e311e423848d79c5e05546ca445391ae14dc2298a9d11c50d5667083551901235e5068c7c8b4f394423345a58b4e169472b48a185ca33aa1bbc6670cca0dda2eec66f114103be0778472873f184c05885e30bba030c46b436f86de0e7c13548fda15a098247dc5bf07950a2e2f9903b0516179a479c5351fbe2ab2476ca3f147a391451d48e993c227944b989e291a714dc4d9463d8c7a207a0cccd5f02aa0662082c2b90d86041446941718cee05c2017c02f0a8a0fbc1d448d38cda234c36148e5873a151c5e6803291c7181c682422b8456000a46ec60722f90a76346829c91af164c45a8ec30c35234e1f3903a919f2b1429643b1876228fa464c37b19c51c661a691ca836b0b5416d9049036a1424816425f84be099c2fa87188ad321140f581ed10c90a262fa828881e71b6c079419f8ad2067c54f489581a202fc156464d8be2193238ec30516091c1e4ec88951629057e2a0871c82b31c1c0af81591b0d231678f916906b923066c5865a851301f409a828904bd206e361881a8837154420d40759182057c0aa8e311c7601d46e448c182be055470c4003800617a245dc0f118d10a2e145822a916b17a42f5808501610406752890880a3014408048b18cd2135a2b5d1870ad522be45782e905ca38a2457d1171cb1059e0b38f94915b00bc00f812a915740b416d48a7817a03340e1424f84fa184c745422d849e08b2452c0f103860334156451d8a3a2242451c05100a60b6a134c60304d122863368376912b04dc5a845858b0a42fa447cb07026e2ce21aac213175506de0688f46802b06dc00a80d106a9223616a82d7009e3ad2445c477221d221652983391645209e41382da8f2316e42c68180892b1f2c3f18e2b18121252201c4030f220f6c487487b8d1213e47ca486f8c061824636470d8e1a38aa434c34308cd217e2cd885d8caa127a319c4ff17b10b4631982d08fb7417c3ed423b88fa08ea42ac5f910a7020c03f90ee827304e41ec48438a7a2e6241fc53918e5104603c838d03d6104241ec343133520ee23f89a31a7d1f7e29d853f1435173e2a185ce870f0e1c16b47058d860b522e3cc95089a331a211d089024a1c142e3430b861617521d0c91912d904ce0998ac6815b108c0568a22836b19a40da83a10d851c360f083790bb1190629f8640819719bc065460d8bee1c32047d1ab011d0f2e27f860c841f155410741fb867607ea11fc3cb047d130e19b87de873b151c1ce43238cea130a144c32305110b4633d82d08b2f19ec2cb482d8a7637b2137c54704dd20ae15b8d5c8dcf362c3734275890a09d20d0c547034104ee242813a8deb2a6c37a48298bea260a3c3c7871f45012e33d804a84970cec12542279536089a2ecc2650bb22142413c0512059052e7808cab02950eee19c8a5a8267022455485c31565033e3c083f1019e04cc1dd436b86d620860288390903f0e3446f481383c22fca1c3c66f070e032a3eecc450a6e3162065c2bb0e76032c36147718c061fdc4178ea30c551d8e47d8854871b0e341c2873b0c7a3df2240c4ab0966120439d475787aa0f3c0778f428ea7292c19f8adc8ea31f7443445bd866a0c1c4ee41238322097a044c0890b79029609180a48e03180c1d246c1946214ec4db44839626)) (q (ReplayFast.packedGroup 6 0x18f42ff8341160e0dfc50185031e390dfe88a83b70f910d9634083bb219e013c36c81f10d3e105c75d43478a82291215dc6810c0900168c382df01f2183c0e0800480b7016c448429799262c42140ced91d8213c41bc837b19ca2c1a0dac8a108cd028e1bd849e809b022c4c24049809201348248758809b0674024c281009241240268af1067a2922026c297009201a48248281014606d439083cb05760cf42f282cb14aa2524026844d05c6294a15dd0490e4206d45218aff15e60ce4577911f009a084457e81631a921caa14bc04920920a04051837f0e4106d65f28af6809306d402482898e3a27220dac289050216fc4cc880282cf2a1419c8c2e809305ac0b38ec505120a04051855d0796120c02487f9102206d2148c949067223ea0dac0a31d8a157432d919f0a0a13e414881b513990a464a58b1885130a04148829705120e1214bc6f70e410a464ce81668513028c2f483cb05021e741d6828115f6290c5798339067e2bbc56a804d070203e457e8211068217b2087c67512922d041a38f6d00b1012616a82bd05763b1416d80ed07ba17fc149828904ce043c02487168503028c140836520920dfc24b8069046a0a5c14841fd905e1fdc0fe8974852f19d45cf87ed0a0a1fdc417829713ad0a4624b8af7149a2cb45aa829116b10dfe1c086b306fd0e16578830316090d960518497050208d4350816b06ca26747c486850cea1fb47ca87f7105e14142418297909a212414b89d286cb028c41c43238db617c47f54281814619d441d904900d2125c5cf88090f9a0c8c28289c313820a044e9432389c244545aa42978c0e25d42338c7f19f21fea148c6750fda1fdc412872712ea15c42cb83fd031108ce0f28ed8826b0c1c4cf40f58a0e19d4353880f0d460a5c49940a3826a412405182330eb201a436e86750d0a03d418389c9134e275c19e8541104a20243f687ad0f9a1dc4643899318e20dec08c885c81eb04d48248685014608cc3ac80690dba19d4148832313ee27b44d5854101ea264c57e87710fc61fb42c089a281eb1d64638823f0b8a03d2191c68506ca0c8c57f8af1233e264c407881515fa1f8c375858f07ea25b2148c13520921d64051806902520e12119c75900d219d41e183070c8627044e489a703ca15041488ec11dda1f341bd823318e10f0e3ac8069070a04a44e1867506ca2bc456a8a43233e15044088290870b270c191cc710a062bfc57885c5130508ce0f284bf02e20de432b87c300f103d63a48507173d028e09a80a300d2412436e8759046603d433f854b06461074876842c864701a43ac823301ea144c191830713a627044e489a70b1a07944b443238646270c1b2c4fd15e90c8e5cf919f104e203c672858d0f96429a07ac68518e208fc07a8982847f13d4638423380d204a411940a3a30e0e041bf80f9037607041a4834f01a6028c22e801d05be03845d1423398e21a143ac823f046603d607a85c30f1908fe63889830a06190433a83228253144c2a586dd0d3a0f0c11f836521860e14094802d004e03f427483c50ac61292413cbf10a8229da3cec33d1c8d0e864d0893a826b05ac16a866f1d8a196c15d881f0d421a140b382db0d0204d42e586dd104e0674455887d0092010c3ce8987191a0e8414484f1053e0f640dd8458930f17d4269413590760dfc09a82db02d520ee0b581678d4235847628166805f11fc01744e78a8a20ea0d9c1b309cd1b6636c89868c1b1b6c30643f7867a0fda3a7c6771e6d0b8634782e08b2f16ec2cb451f88ca147a02ec54500b9139e3a78ef284f7249413d444f89ce113c08649a393560ce44f5493394de386c5ed45e5867a0cd452342d18a7a0b42026c04d12661792359c0f91d96039435942d18f960b424d0c33d066a2a5a4cfc33d066a26ba4cec37f026a0b6a4c9c67f1325266635085b70ad63e224cbcb4d184e2d023a3cb5716660f2c5a0410f821e32321fac60307e9160633f899315fa447c108908307b61d1c2c08366932717d4880498f942a2a942038c9e85a30dec168498d95c616ec57249898db643b24c3c46b0a86427a001c1d50005043e024810e90cf41644674369990e2bf2067c56521be33941b480ce8e8f152c76b847f10ce1d2c71a44c3857e0d243a3842d0cca2582216c2bf0692447c74181a4883b1074261833d0859260e3ce8b9e92ef0b0410448fd86922e8a471cd2f17460bda3a6c74d18e108166008bf7177a2fe2001c205000522ee3ba8b9e90f742041a488bb1fdd21663ba885915e120a657b8af30eea3a323c1cb57089a2cca1dec3bd1a8d1a9635388170f8a0c42351ca711c362f722f4cb7d15ed10ae0e080e0846703d42818233067a0cec530423396ea0cfc53840f581ea0cf419d89a881eb276c19f89aa809b20a402680f4821f23f408780bd0465107e5838add163201145a041858dba134a0b3c16705aa0b6c33681b502221d4433a819d0f3a107c04486a30d4a06142158b070f062c12215c6bb0ede0d0c7eb917d042217fc2f485f11f11107e088867510121f343d4841f160e238c582441f8cea0c144e58323939221ec4e941b585b6049c0da416782ce107c0cf8323085620943d689769303150c296441f82ce0b5415d866f103e25940cf8b27083e19dc5b1441f903a20943e2871518ae2a3c5048c61080f13ec203416782ce) (q (ReplayFast.packedGroup 6 0x47608e86f083d3163c13f41b59232179a085c1e90cd606d2082c079020a0d140df810a820b04140b58079047b1554023410580f206fc08285bf09050416082810b82d601e43b1828910720f2c11e410582d601e43b18839020a1414085410582d601e434284830b7e155435382bb101e205420787cb0dd604140f085a10b3a0de42c58edd020e00440dc86ec861717cc2aa8c5f10a20f9c2b441058d0215547ef82d505b60484082830b21960e0c42241059ac20412199c5490f2a09ea18dc3e70706164c243430d9012298c0b842698c0643e41348495105d0b8e8cf88150dd61f6440787cb0d0a163488a877b12ea348c30385b50b6633047b7839a8577467c0658603101e205435f86eb122d0a462f98902848f0f041e3863083fb17dc36d8ee283d30fa42bc41b58aaa0fa408388cb02de10fc21841878062355a0bfc3350fd9059e5d4844d172d01e603c86a105c63e22087c8771cb504361f485648217255441c407980f20c34087810b12fa093487a840f090613c4086410b80f21a1408782e3021605ac15c8ec5219e0784027813b02ce12ec0bf833306824154207417f83c23f64849834120aa39145b241678ffe1a1433b919f17e6203c5a090d512820de40da413b8dba18e426b410da33e2054375880f0fc61a145f98603081a058c39e862882170b8c03c810f02d60ae408684d68197467c4068e950d0a43e4736840c80f30b8c08780cb00f2093487a8483081e21f4278883c80f3059c065807905c6043c33b87ff021604ec3a8855d110a05fc25d84ff0c062c648308a4a82ff1a145f9896d03c20de40fe413b8ffe1a1408786771f2a1aec411876f027617ec25d871116ae3a345a0413b883e13fc5708b59048e2d5a085c07901961ffc0b3810f0a8e1a1435083e9021601c48cf8291173e203417383430aba1ebc58c8b1b08ee2f9a085c48502763fc41d4810b05ad059e065830300f21a1433b85e915de290c29d83391f2a207438a86468197043c2a38079179a0e74342816b02ce032c12690f5081e0b54278881282cf043c03c82e3030e05fc1dd81670bf607a415d8711102a467c44e84ff0ec90aee3558a8a83d330cc19c8a8c82ff05fc34286a10575061e0b5810f0a8e01e45e682e3073a0fa418d81e9030e07ac36184c10efe0b5a18dc07902fe1a14350875105770fec7ca407985c61a1408786dd06360d94182816b073201e415d8751128a3e4c4e5436586361b741718685021e05ac1cc80790ea2103c2418b070ee23e4c522431b821e18b40b54313897e12640fd42e3821e07fc0b542979122445463540e98db603a2148cf1d0b06323a140ce730b5e3972126d0f50a26057a112c67703ca3a7a0fec1b50b9a17ec3818c8d013a22aa0f4c547021a2f340c3839d0e0901e622f83890b46237c03c85251e4a10520e8c09d04cd03a62fd854707d203a4330865f0a5641e408381b10c22038422b87ba8343154423f83e903420ea41bc802d123e166a0d1c1d10345079e36e8e9b11bd06d66c585fb036a362c15c845508c61b8486d84dc836b101420941a388ca06ec44f854d0bee183474483ed07c618fa0c3c09d071625ba009c3e90026079c335844e82bf0fa42f9847f20560e241b38f0503620c6a086c225212a102408640e581ca0fb2087c289068a06d40b5804903c2043c41c815f030e0a44241844d05c6103a0c3c04903d61a1441c818709061a94278873a82bf043c0da849702be120c19181e908820c144a2833f1381057e342883903460c144a289c1067e057c7ca81fd13a5068e22086851f2a32d428281fd1405043e14081b5092e01240f0810f03d20cfc12681a307960a443a38b43089a0b8a148c0f9230e06a44538ecb08b6187416f424d95c20f2c56e41e9809207841b28296821f05ac024810f03da07a415c90bb0e66433a0f4c1a3036a043c0248187092e078414883cb0bea1a1433a881d02e23a543b3858d188e0c4c1a181e91fad068e0da8838830f03e415381a90e3e229c765867108d9043e2e6828102d606d424b8675034609342c5810f0572433c1148111066205840c383cb0ea6464456e4187892e19d45708187067e42c2140c1b51291043e34281b5092e01240f086750ea220941c08ec10f320dec189848315ba252459d90610bfe043a126c04902d606d424b81e1070a05c20d1c16b009203dc6b081b5092e1a040f0898903461d441a341a38572433c114804f0346148c19841b5836a0a220e8c1bb085506d602481e1036a16fc2dd8483011216dc36e867508d6038c326898d049a29420dac28102d6012433a8305036a152c2898945109e12dc2a0863d03a207ac16b89c102220cfc49b42bb89061dc44ea41b580920aec1408305139607841bd85a10f923a540f08305090606d44e9424d8526093215dc28102d6012418282bb06ca0eb42a58513128a213c25b833f0c7a07ac4e043ad8b9e0e163a882b909ad0d96182804903c2251426789d4868f05c4760858d06f62cfa140c36502d60124140834703d607b41c288c30c790e1636e81e10d0a120c583837b0b86140c2d08a050f961dc21a3c6810bfa0612140c36500920a04220899303c21b742418b07004617142818a0285030d1c02481e105010e06760837b160d0d960b58049068e078415d829708d61a840f0836503d6461c0f682df01f2) (ReplayFast.packedGroup 6 0x14dc63840dd83ca182c1ac811c815f11fc2a2867f01ea13c486f874b086a1a7408780af062e1af407e80dc821f00ac09a80f509e2437c0888ce506f201a406d90f5021d04d656a83071381043e08789c30a0a2bda087c30703ca12fc30587d30ebe08e45078539141503d623f8545005601a40f7919f101e03d4024817d083a2e7c4a1810f15ee14ec52140f580d2467c407847f0056036c0af80f5026a22ea07ac0f5030d057e2a2806912fa1e6c15d815f06d1061e33b885915ed05f612684c2826b04d41838b770a722dca09ac9e50a72277a005c3e91dba25bc145801d001504ce0f2811c82471c845cf411d8cee0c32087c7cb03f625ac25f40f58f9607ec39884be81970cec11940c192de077400840998cee1a9c5f9880f0f9606844a040418be60fa476e845504d619ac78290b503622fd2017c5f1124500ae034813501321a0415b8f132092013c0f0802f0082009c01580b71e8615ac0df882b2202264c289825b00fa0d04060869d08fa256a060c685018200941d4815917e621e2020c02f013201042fd8624808301040178099026a032c0df80b2819715ac065806920920784342892701df41247968f130d0217d4365882b115a1ecc2c28e4a8197412436e81e10d4211440118786808300bc04c904903d63c4c027863c805f02648248f13009e1a04034802f0106009c020812b015623ac1ad90c48157236c46883cb1199010604c802f1daa46a2017c099209207ac789804f008200bc4328555013e0e0c1f29066805f026401780b3005e026409a8041015615ac82481e11e26044403486a10a3601c430986851d162fcc2298996815741240f58f13009e4244055886507060c2a055c26f1e25010604c81350ad641240f581e11e26013c15b8069005e1a14020811b10ca032c077869d070a02ac49084ba81df078403486a100e2249a065c6a1209207ac789804f056e1a0403485f5016230641b780710a361a9c40787cb056e1a0460c904903c21e2c07785a106be0de41bb404180d20264350802f0d0a04d42b5904903c23c4c027882b0e661ecc06580b3155a1a84038851b17e604cc7ca80411c9205f46ed40cb9e2620ac08187b3115a0adc4469049009e1a042fa80b301ba146c33280ef1c961df4135402f813241240f581e11e26013c0348ed510360e040178685086a2fcc353880f0f960eda017d091005d026604c81bf026a026436e8069023a032c2fd810f06ba36340dd81c106920d3c07a80d28197047409a856b0f36026436e806902460a9414f8853030e0da406584f1047e06ec374845905fd061e09182a5023a04b409a856b0f36026436e8069030e0fcc2a680b91a96076c6aa909d1a520e6c7a141db846a3b4412c8d291a76056c3cf41878dba01240f0802309bd048e08e813501321b74034835d1b1a06ec0e08349069e034c07a8e9b068903d602480f5030e13c411f880b08b21a2a08ec135013201a42b581e70f35043e2fd825b0091026609a856b00d20264149879b09be1a1c087874d0d4e205437586071a41043e04c84df0b1a04d42b5879b052607cc03486071a421fdc3fc87cb1022166c8cf8379142e10d204cc1f3021e04d42b580690baa1e6c26f868706ce181c2a980990bea01f41b48341133614a427884350422048c861409980d2043c0f985d5026a15ac14483670cfe137c3cd826104ce026410284b50d3a11f417181db09e20472102c2110c0e10d421c8e9706d2155c111833283e7043c09a856b00d201240f982930f36137c2c686071a421fdc3fc87cb1022166c8cf837909e210d411d874c83e7043c02485fb026a15ac034879b09be07cc3a68205096a0b8a0f9c1350ad61e6c08780490bf6098426f8211205610d421c824d06d1043e09a856b03e60784034879b030e218c26f810f09e210d43a6869d08fa154c3a583ac83e704d42b581f2840b0d9409a856b040907ce0f080690f36206426f810f09e210d434e874d0cfe12bc23e805303e50ede88a8b64875b1af449043958cc6431209ac135072a1a841ce43a98d0a21fc82a897f09fa21e21ced04903d63c4c34085cb0bf20a9c07c846b1d1206ec1a480051f2e3a641314135872a01a435085cb0bf20a9c07c846b0682001416f83690bfe3494419880481eb1a1407a81351305079e34286dd13260da40df858f0ee21f2c448859b03c20de40f38048873702741c5807a872b0e542fc839b0d020adc78982d503d60e748c380f9070202cc1d3c1930e5902ce34e82b705aa07ac78988ad111a02cc78f82fa873b0e548c3839500d203e41a783510682116c16f85ff086a3c721cdc39500d2461c07c834f06a20d04342813d18e21d342e1919f1e3a205c2ff87c505be112c22b863316590e5635085ca870b2fcc3a343818a121cea1b3c74d233e203c3d387cb18e21a142e1877707020d9c578438198e21ddc5968e8d0b3a195424e82cd15e10d9e1658b9e86cb0ee418387df11a626d21a2c54d186e0e5406942058d0a01a435080710d4e205c3e2880d1d2a203c3f187a7173e0d941b3838103c209841088205068a02b44fb918f18150d160348ab915fa42441a283a686cb0b2c1b2438198223074603436780d21a9c40787cb222a32d45f98a7706722bf48488be286cb1e9c3e591150b3a32d432a833d059a12745584345977a0b8a144c0830791))))) (q (q (q (ReplayFast.packedGroup 6 0x16dc36b886d00ca02b45a38b3b16aa2c7423b858d066a0262056cf0d09e21b5c43680650d36241c05680c1022e035678684f10dae21b434d890701aa222c5a58b4f0f222caa06ac67d0bf63052060c677138e273419a8898815b19dc5a18b19167e2ce419a8182812b2b2432a870e80fb1a343478b4a804b0adc03e802505b203dc03fcb851e3e458417c80cd029101f615b90491e26048408d8fe3170900e62f98094804b05ec010c02116fe22a45c2402185f20bdc23d802480031b5c34d8001056e412407b8f5110da2e12000c57b0b923c34288807f037a029c0dc800111f2007403e8341069e07dc069857b1e1a184c1da83c1078e0f3447c86d7037213c434d867d05ba1dd401091c50bfa0f8c224855700722d647228b54807319dc443878f0a6e391459f40218c2607bc00191c5004217f41f1841519ce06340398039015a35e40a981570e5e35d2056cafd03ca2b9a01cc613007242740aa80df04663d5c6ef401d8372007203fc07f01531a6c4538ecb06ae03ac17c897705e9029e28b8f0c80ff000447c88a7045e3b2c786857b079a07bc36b869b0cfa21b428b807f06820d443388021014e06645208ae115be2b748b18ad4814f04b44e5823f0f12269a000c57b0b920002048c351028a0bd203fc69b00fe0824256816880ff00b41608760800301943ba800080fb1b5c1ae8169112a3ef200ec895003a0d5c0b4405593920dec4e5401d837a3ef2000c6d700021704786857b0a2e01fc43684f10b6e007433b834700a9007633b84e1003a01f40f2889915e901f656f8ae515ba0bc45744055965a007644c8b2a800703044e040019e1a15ec28b812d07820f3436b886d03de000400e801b00aa1a6c11d8b850cda000c2f980a68003229478685170dae21b433e8677012202c4001807d11e60d0400080ad02ca1a3446e40018dae15ec43680910162000c03e8351038603540358f0d11120d042f980a90cfa145c47986c5025a0f341e385cd03de13c434d800104f6071416081e3170a11d40ea823f00e6059c6f98f611be9059e0f784e10dbe0a640b340038d3606c41608003170906c6032823b045603340d840918af63c341da83cd078e145c36b886d00ca07bc27885b70d3619f401682c30476216c1af834f06a23b842c58ecb01a619c406a8091015a38040b28d5f213a2482048c61b025a07bc0488d651bee37c43dc8df8812307bc09680010c3623cc2e684e11cca1b7c56c8ae90cee10840e4870f105a1d0437f80908393072472a8216847f07bc47480c1081508ee4538208846737bc6f58d931ae908162d3827683f718241bf91210e1107ce2dc91150c0e391467587c90f9609e474a87f718fe18a4315855b1c19079e44181bf144229f20eec5f503ba08e40f0826704c2021c10881890e462eb20eec7550eba1d9c3938bad031208440438fb283b730f434e842c83630d3c0b4416386aa338c0b18ce083470b0c616402191123ba40104065857e0d240328ed68343098c13381cf11f905a642d8abe82bf17cc0b4815f0091026e1c5809b12dd061e28a8f0c82d317cc148815f9e0a05b41cf41358d3619f4335866f06bd04be33b81828247305c29b8c0280b7079402d410f8cee3b0440482cf0f9a1ea442f410d89362fa419e8a9e81fb14d43178aac80ff1ce43d1807f0045032e0f281708187181c8c440ab9ef215f204cc171059e0a6203fc84b03ca255c4218ba0805715140154049a16a041c0088f050ee606c4192402b88fe233a013c1071e0a42d4307861102d21dcc37940198be642d41f481b4801700ac005802901060064013807f016e030c0f888b901324124496812f015606fc0248847113e00046f982ad218d02ae0348099001602ac01588b90032009c040892d025e1d3476b80cb10ea0d9476c40cb80fe02042aa81948133215c005c0990056002c34082b71e26412406281f11ea2074c06584f1037e2f3c20b805c819700ac00582b70132032c01580990016412406281f103a63d4436e8f13056e01a44b08ccb05ea0d041a7835108b234cc2d140f5a09203140f881d31ea23c4c15b8681179e0d7c333805d0a26032e0df84d680bb1b74665832905ea0d3c1a884a48017026436e802b00ba002c27881bf03de08fc024854d08be157a005c02b013206fc034812300d202648cf880f0f961a1402e802b037e04b40f7804918e214fc7328bf30b4216741b483790932162c0d185f31a7a21ec005405d80ba13c404c81bf005607bc024817d19ca1594086837907b60da450984de80bb00ac0f78099037e01240658307026a01a40be919f15de203c3f1824d00b9032e04c802b00d204d40608685233e2fcc40783690f9616742d0858b06f207bc0df804902fa002a060c1e51385017657e858f00ba084c2b38780815f19dc7bb4099805602bc0629049035a07c40e980990d021b8c21a4099815e412401580c503e2074c7ec911f03c23c4c08880690d0a467c5f9880f0f961e9c88a859d0b4219541bc80990182127456e871b163103063bb80c116c9026603487cb222a00ac21180cb0132125a065c069035e3b62057c0af0e9a02bc015806901960d9409140cb81b6032c057802b00d21a1441440cb815e00ac03480db01ea032c2de8b9e81eb0c1c01580f513c214dc4f240f5860e01a407a8a1b233e203c3e5831281eb) (ReplayFast.packedGroup 6 0x476a8f2d0a360f640ff882080571bdc3ed80f7005604aa061c6db1189030634e8f13056e1a0417b80c1018617e41d340c3a092031434081f1035a074c37140c1856e1a7417d814313221b6c78980c50d02223425185092056033a059c00d0db600148248f130002002c46280b31daa046c0dc8aa700420d24333854910cd02ce36d9049118a3c4c05982a701f217e40f58145114e3b2c03581a90ce24164665826308b60c5416f82030a6502ce82481e11e26031415b81f11fb2135c79281d3223e24340cf8965018100360008f890166001400680010016036c061869d000a3c4c08d8ed52092078406282b700021a0400585cb01ba07ac2b4814f03c6184c13e86fd128e39ec42888c9124244fa06ec00520920784062800100163f8c3c28991068210a419b8b2681b71a7476a80c520920adc3408c0f01b61214139910302be259c75d86e911c623aa061d04903c20adc34081710b162f3a059c005001a3b5400080c52092002c03880c3016603740f585691daa01c428d85cb0042199412780fd8bea0fbc0da833281bb001476a800100e2146c82481e1018a002c7ec911f0b9603747378337061e10a2061ced500e2146c78980c52092303c06181eb0ad217ec0c740c3818a41240f88fd901f6172c12740b39e263b54088904903c205c432a858d05323372006c0011f120014000800b018600340028f13018a030c3998ed7056e135c000800b016601c406e8339158626fc55b807b157503760388c891422320403d8c82801b3c4c456800d022241240f080c50d0232d40b887bf0b161954371800d00e20a645128ccf156e101c66240c38002001478980c52092002c08f80c303d60e040a280fd01ba23944b240fd8002002c52b8339164d037682481e1056e05c42c580c081870014000904903c2031415b800b03e23f640e9911f033e021c060ccb502e21efc2c68961147a3424567840719ed0016000800b11ee0012056c53701a9022e08890de810f2d6c29d8a5680c7343c29b8ce280b7338429b8d0c809b2d6c29b8b44800b00040058005160100967e2835c800b0094000800b011600140df89d90dee16dc02d81db16da0134593405b8be216dc031890b0c1e1de2026caeb0426163c0f28a57022608e43ad87450fce01341fc8b36800b022c01280010016016c15385f901f206fc0dd81c106920d3c08680d308ba0b7c00285ff088e068404386e5077e295c5b68b450a7e3494392818880b7022c012800b0002016c0df89d9168a045c57581e714ae14fc099405b8002002c0b38aeb015a076c02d40ad8a9619fc084408b804a0004005808b015a1bdc4ec8b5b15d605245a240ad815a000401280f906a20d3c1a085f9054e022c36d800b13b22d6c5a281170a6e25cc0618b51037a034c2ed8360815b022c000800b13b22d6c5758b45022e14dc056408b8002009400580c10dee19fc36d89d916b62bac0458a570aa6188c4c48b2716da03f429c80dc81fb084c159833b0cee459473682248117044c29d83f7011603764be8b368183009409e80c081870d24593833513b20d441a7834114ae3b2c089867103ba0682060c0250002002c33f86db13b22d6c57581e50182295c2a9862313122c9c5b6858f0426092c448827f010e1f2408881950ece072a060c1130a7602b202dcb6d00b62c9a056c33b02650096000800b004a2c0203dc5370d1e1564056402581fa0004005867713b2037401281bf14ae044c19e80c1168a14fc35d872900f63e24087407b8a7e0de41bd8b3716f601ea060c1bf0dba264c0948145087a033a012c00100162dbc4ec8b5b01822d142808024818300040058b5b01ba2dbc11a80c1023a3e24000800b16b62dbc33b902b166e14e422680c316d10476000800b11ea23c416581f316d10376000800b13b22bac0f2833b01ba2d1408b81d716b606fc52b853f1f12047206ec00b000203f40ab81bf14ae152c5758f89067603742a090f5166d055e000800b15d60cec0f280fd018211f4000800b1f122dbc5ad89d90cee3c6c59b8539104a04743e2815d062103060008963018103f607e84f10002002c5808157168a14345a884770c4e059e0df8a5682af144c07ec4f10002002c07e8b45160227645b78b5b004b0524575853702ae2c9c88f909104222db430180251949055e0a48aeb0a6e045c33b833502fe262c14c819b03ae1efc23a837906f6166459b84450bf61c445b6414983ca0cec0eb40fd89e21424060c001001619dc5808b6f16a22d6c06085590d1e03f452b8145164e0cd444b8b370bf60e2404f841b07b60fa45b6858f0c0625e20a2c2bf223e0d248b681a481fb0cf476f40c18002002c575833b03ca2d6c5b78b510cee156444b8b370ae605f41268111164e2db47c481e8805319dc44c4025867a0cd452b80db164d0006000802901323c3428c8001117e019446382b3066a1b5c42b886d11b6234429b88d508ee0f8447340018d36090c0004021856e0094789802103d6412204cc0c11e25000604c80011e1a15ec28b83c7078203f4318877681d70dec08740d591320b34445409980020264789904903d6030615b869b0dae21b401040ad88ee15dc78387c102a61ec204cc0a70002026457b869b120e026478684f10dae21b457f8af515e6270c57d84770ab2181c06a81530589026678684f10af6)) (q (ReplayFast.packedGroup 6 0xf6c4898b68824714d45e6897102921ddc3ff816f037a01dc0dc807122061ba448280d281df1ffc3bb897101de052408280910d2217ec29a86b906863e347eb826902c2084403b88eb054e0ec2077c58f0ed61db43e687e70e1a224203bc149012214d45e687ff0eee25c404f86b9037a06540dc81111e7e055c0af80d1053e3fcc475821b0baa0f94108821d03c201dc0a1812301de3f5a0afc0a10cba00220a7c7ff0eee25c40a485350d7205143ee80890d0a12c4353880f101a1da474a814f02ba1ddc3ff8971219a05bc0de8f3f02ae155c7818341065e129c10e80a082bb244463d41578ffe06e40de877712e217ec0a485350a5a14bc87d866107c6146c81e872d01a622bc14388ea829f17ec1a18c8f0aae3f5c7c6821102c223ac141852c829325c406e8776828b335c29b8d028287320429b8c888277130445e8032826b05b42468f048267042c01e4129960e14dc5854125824a09d463a41258a6e20fa08fccd50a6e340208ec6910d720d0c366882f0ed23f5c4878f8c8227292c57981131395046e2aa80090ca214aa087c1751169029e092857280431a6c77e80a700410436000819c82132d4c5a4855916c20424527810d021e3c5a086cb53021a2d22084cb53169204345b08b5316920424087c7bd1d2a046a084cb6116a62d24084810f02372ef45ae410f96c62d24347883110221a9c034819c82132d845a98b490ab204245978871021b13ec4e8410996a62d242fd85c102121fa45b041098ab22d7c53a8701167a20d42798537170503f60dd900d06b903de22c83a30a1a0f5a07ac6070d223a543ea846705ca247206dc125070d03561a18140818b2c542728b0081870b9c6e040c19392273c3da89cc8167193449a40ab80020412054c00100f102960f78681015202942a48988815307bc340854f0212306c5dd40a5807a2eea04cc21304921d0c5d94091989a14dc630408d8cee0f7c649882306f207843f385d880ff02ac63f406789e6156429b9107074901860f29034808f1b5431c402b934e14fc4e5400d8cee19e459e400b961604dc5a340058a92233a000c00111c2003400580052092030c060400d80161a7400282b70d0241240628f131dfa172c059800d0122036c17d82f7069e00ac415804706423aec0f1831906da0dd41b880611a620f3c6ac83d480c3134449f404789b61334023836b0ead011e0de8f430d6d00ae34e868108fa3aec1c0400da2da23148b481cd1ea21afc11d819104c5002e006802b00d200140059049056e3c4c08d807f0d361a0c0888ed5000208f459e8061037e0bcc023400d805600140059049056e3c4c08d807f0d0601a476a869b00c21a9c40787a70cca04440278001167a172c033856903d606fc28d80fd0c263a2c22988b30019019e00080050056002c76a8b3d20920adc789811b00fe1a6c03080690d060444033804701ea0bca033c00500164124789804f1fb2447c088802b056e046c03f868300d23b5434d806100022cf42e5866700ce011c29b81bf0a362edc2718e6e808f1a9c40787a7008d019e316815e8057002c0028ed520920adc789811b00fe1a6c088800100561b6c46281b905fa0d040df84ca80c306fc038402b800a002c82482b71e26046c03f869b02223b5400081bf0055017615b869b00423c4c08f807f2091011e4598b488057340c689893919e2345c04687a48017001478980c520920adc00586dd0c2e23140d58f2d03660d3c1a88349062a1f6c22c802b09ae22b409d839d07220f4c7a990470a6500ae002904900161b74015400b800a3c4c08890490002002c0f58099008e017407c834116922d4c4b98b3c80bb3e2439a805d167a309c5a44047800a3c4c0a2897a8017412478980c5056e000426b81ad1ea23f64053911f10e6011c00581ab02ee0c8c273400b925e002a023c8730aa2011c02e8f891081002e7c4805d014a2e7a002c0050002185c03040058152019c005800101ee018400080050af63c34278824705e62d4c5a48b3d01aa226403d89f281ef0004053806081df3af411c406780ce02a60008f0f00c1019e00087590152000478684f10a2e1cd450e8b3d028a0e840338b4881bb151c31740db8d3a068a067c47500310076226801c80bb340c6788acb1476345c6898407220a2ef2005c0010eb2002c000861716c5002e02e800b015300045b1405d80021d6200ec5590aea441463f400b8d36241c053806500163c342bd800116a61f1c28883c1078e0ed400e8001000a1b5c0dc8f0d09e215ec2db835d06820d3c0de80d300ba17042aa861307c6112420a8557031a221c4678537026a33446698cd503f2081202ec00505e61fb44438d9d0f7e124c18885c7142a327c5488bee80173c3400085170a2201741a0800a80bb1b5c054835c801b33bc3018cec80172be45278b531692458c59e40058cf219ec5fd4001800a000400588f6800b0034002805d01671a7415b90490dba231404882fb05ee06fc446834f0a96416c252405d801a001402e81bf000a0adc36e9049118a3c4c0d581b3068207847c380010016135c09d839d01c603bc7c488ed0c2609f46cf81551c7d017636e90490057231478981ab03660c54289805c801b0014824800d018603040029049001a030c78980c5016606ac2db86f706920d3c1a881ad08b600ac0029049056e) (q (ReplayFast.packedGroup 6 0x1409c807b16a20c6c59b844d010232da074c001162a0d0c5b1861f00921a4430190f910663e242c3404996c6000458a869100861a0435f86c5009216a405c85fb16de2db459b80e90ec62d141bd80f7164e0d0c87c882f0f9615f45b440f79d8a095c86c40e980021afc3628043009216a45b7868101722db430185fb166e2d8c33b8b1501221504830807781d22c9a024c6c516c619dc0008b1500861a0457580f716de17dc4c48b3716da0124048854100ee45dc59340778bee2cdc2a08aeb067e2d8c33b8077219d01265b68aeb0086108c5a2804904a22c9a024c001162a24c402440f795d62d8c0008b1501de03d6593833701ab03545b440ef80022c545b1804301d33b140f08e6b16d103561a186071cd616e423380f5105e1fd43b4862b046e3f5a01dc039000e00ec068830516b503460008839146d00ee01c803b0602001c4e7403b8076001c57b403b800e273c01c800712123adc0808efd0d222d5433386690a2e07845a382d7000a2cec088867908ee463c3d28b530b1a39ac3f78b59056a15ac58e803b09ad02be28b80048073001c00080391615029e6238023189500e601c89090d3200045848017014e00e475b84f1015e19dc28b800100f62c1a067c001162503160008aed018a2c1a057ceb712121a640008c4f015e2f4c0628517188902be00089090d32313c75b84f10cd20b5c28b81111116311201cc001015e00e200ecc351896311c00e8c40818b14042ac8f0b23b901ee03d8898814f001c00280170162029c28b8eb6814f001429d85390002024461f80a7008502c600080af820a043204fc50b0535005e00089c4800f005c003880113b1005e0df800100f20432003c0170a1e001c021c00102d60312003c0170002143402182d705b60af479680070376051a021c0170a1a1b7404f8f2d008605640fa81bb038202bc37383ae815f034407b409f9d8a0eba021c0011e7d005e00081bf002e010c03c8b0c8087200401c801790020004180830516d20aa458088f704161a7c021801701372e2c7be40178a26049c23c8f870062392c38281d3002d010e4008305037e0c04580800102962d443838091168a11dc08a895309ee246c3d285571d2a1ebc26485430726026c7e9812b004e228c593886916de010c138409b9bd216ac6ee409181220c1452b409180022912041c00115ad02062ab833280ef044449b40718aae0df2031c0010db60a9c07e82de808b01147df405b88ce39b431540538b22182410982b501a901260df8b5a808b181c3018b64804f04b4095804f1d890046336866909520142004c4571b2d00163bb8005000204142508011000a04143ee87ff001208d409984c5008a009a008c005000204143ee83030ffe002411a8133098a08f40088828808b01243ff40278ffe002411a813302ba0d0c0028805023a20bc0138769008901262ff8453026a0122026c00102d500462fb86db1d5216dc03b8088800b01343bb80050042004457b853715e5001602d87ff0b82014c3ff8b8d0f1e00241098efd0ffe1ad40948793127a0ad43008ab90d2a372c3f3880702c211d40dc800480b700443ff8009046a016c099807080b71ffc0048235037204944258001007a05bc2e882b9069608a474340118ffe002411a801105e60514099815d05661ffc004823505e604cc0ae85c1004e084c5c6811f00b60d0c00087dc80b7180c35c831d02821dbc327883721f1009e67f853719a500463ff8009046a14d40318a93181e04cc01380110286002402d82130d72020c3f5876f1fae0202041c05b0286002411a871302ae058a040c001012100460138063002207d43ff85351526303c0048235026a04cc04d80b1020e17fc0a1811d0073000458a40118ffe14d45498c0f026a004404180390093041c04d80b0802304d400881d90cd619b432f86650102026c0f140398ffe14d45498c0f001208d409981430566177c607800903ca2da4067868d015d009e29a87ff00c62a4c0048235181e04cc0a181e505921ae436d81fd1d5230dc01385b70132016c08380490c2218d401c409985660794448821309b21f241498767202e0d72013c5350ffe2a4c60786db1d5230dc8e28009046a04cc0a1802700ee016c0fb8213013101de0fe86db07d224a4024889308ae00e2013c5350ffe2a4c60786db1d5230dc0fe8077004e24a4139851f007101de29a87ff15261b6c60791c5001208d4099814300b6084c03b864517a202660f78d5280ef1ffc0048235181e04cc0a1805b0bfe33ec04c40638eee002411a87ff0d7204cc2f985f700e20acc029858f0426018c1a084530281018e2fb85f309d6018a038cb1d0a6e2c62031c00903ca114c04c4053968214dc5ab400980021ddc4b885fb0ffe14d403183e9021600245e680e900e210ec029865f04d5014e1f4810b179a01c404f896f026a17ec8e280770022088c0778053070604ea077c35b0ba901de33686650b2a178c37e826480e3027c4b7813507d217ec08384890bd619ac336865f0cca087c782811b0dfa097a031c535179a25c40a486b9029e0414048869100b6163c0918143068603bc2db807100ee05847c6876f106e1b3487c85ff1a2a018a0abc5371a1d01c60a4809106860ad434886b50d7201c40b08f8d0ed61dbc3f8883709223c0c2b78cce80e3052429a80711fe2) (ReplayFast.packedGroup 6 0x15ac458405f802600ac4e5803f13a219dc02f807d139e3bf44e684f31131020612089c080fb0134032805e80d302a44ec40658dba274428c89d304320784011401380c6004c02fc06513b1004e00989d100fa01a42e4866f009a274c78d805f139101a6009807d19fa01a203ec03f13a2027c10a873f139a273c026812f13a501a601f89d10cee172402688d913a5019605489d080c7004c4d3854121ea272201fc9d100fa018c4e4803f1396004c4e88eb713a6172402e4063807e29d44e5403f80ca274424780690b6e41ac4ec803f13a624242dc8669009a08f437b84d6807f01a483589d913a2274c2dc804d1a3e27342db80650d72018c4e08337138e3adc40090cf09e200fc4e7406393a2274c034906b13b216e40268d1f139a16dc369848f00aa1ae42fc80e3091e273c03184f302a101f605589d880d301a403cc9d900ef02ac4e84069891e01944e88efd0dae00844e689c513a601f423b858d00d2271c19b8339056a27044d3910d0e9e078402a839505a901a64e8858d08ee019415c8ec5219e078408881fb223201444ea89cf0c5a2722032c9c30676270419e89a7008619f436b806513aa17d48e2406593860cd44e3833d134e0cec4e08069139e010c03289c50562274436b867d041e272435c858f00f2272c02a80770b6e1fcc4e684770d2e13cc1b1407993a20bbc02e89d280ef270c19e89a713a20cd44e38069139e010c36b867d041e272416890a30fee1f443d681c7139a347c026895d0b3e274a034c9c3067a425a031c9cf1396001423b899480bf187c02ec517009a16e42c6805d0daa181c67283790b36017c3e4844b1d2a08042c4405d87e601344e7895d19ca0de412940598be227542fc89c10bee272433b84b504260174001806300b2269a02ec5f9138217c44ea84b500ba00b44e240638bf227042f889d5066e17dc33b8609037e0302030c67d0a6a018c4e4853d0a82272c4d3847f0a2a33947678379138618644e080610f923a543f0840313aa17c4339406386fa1b542fb8465109e172412240098c46002424b404d80022c4c0198aff0602275a01fc111111500ce0198b6f1dfa2d3c5b386930002082c589804d16b2275c0a5803f09f604dc5a185170ec6386452a82e50a761cda02bc53d014500be609802e80a71b1407940518a7a2402026c1bf13ae295436e88ef00a20134088805315fe2d9c28c86171002086477c8b130b6e0784333803f16c22d0c2c684111c862ba44018b350b3a1504200405380a20134164812d030e0c04589405180662dba026c0cf06022bfc01f809b168500fe16e8efd169e052c5b3820b09ee04dc34b803f08ee1eac3d287cf0f5e131c26485570ab22d6428c880106fa38642db8b350b5a03645b0403f9dfa2d3c27b8b670dae19f44a98a55238a2d8401f8b350732083c5b58ae9164a00b619b80528027004c28b89d88027004c01680338002120a016c02d00d200cc01680890be21b6c818403380f22742016c0ab0a1228a401980ab005a144c27886890d4e203c33a86c1136e156449588ff214a17fc22582df13cd00ce0198763138500ce164804c805b144c28b80d08027144c28b80d1015613c4342802d0d4e203474a80130a1228545148701049a28e2009c4f1002600b62df89d080271a1435240098db6151c2fb90bd0026014400480570a4e00b200dcaed15ae0794586400988c20022001c00313a100262fb854700260024028801b006501462fb854707d224540ec80fb0bd6043c0b9861101c2115c04940338bee106401983ec803705bc00d88b68067039c614402da152006e33183308027151c2fb801307d2006c363886107c6198c606832d0d623f24306401b8a4e1b1c3408056802717dc56885f7180a19842a38579086e004c23284690385004e33085790012151c2fb80e4801317dc2a38013003610fc36d839910aa0a9c004826704c2025c10e832508ae1922004c01b0bee151c36d86c70732215421f8013005a087412a8008805b0a9c33188550bee098c19580970cb2253a00dc0130bee151c29383e3003642a433182a7181a0cb419886b1012e11a4031401b80260f941f18527010a17dc016801b058e1bd460683310d620a8404b82670db60e648e940138a8e2494009805100ae023c01940518a8e17dc2eb852a8067151c27780130bee015c1f183e5073201440b982a1006607b40e84033844e00cc19381eb1e5d018e2fb826304ce314c11086f880a3151c009805705721a041f284ef0bee0cc42968d3f0442199c335803303da027416d826700a218ec62940498d1e11dc3db401f80861a04024801f16de1b6c03b91c501f20004040871f08d6018a040cb6316d2163437b8681219e04440ff813d030a2cdc5a28139030101de00f8b6f0092010c340807701022c9c15c90a90a8a135a040c0430092000400f8b6f00ee02445b186db0cee2c5434084d315d60cfc043881d0d761c5439481ff168a257c08a818880ef1b6c34091c4803f2d8c0008b150086007c575807701ea3b14867804f1fb2436203bc01f16c6000458a8043012201dc575833f16c6000406a8b14803f2d8c024867700022c540218681003e02440778b27030a021c830860716d1007e5b18001162a010c03b80430ec62d1447b8569003e00c45b1867700022c543488681068603a45b686cb16b6)))) (q (q (ReplayFast.packedGroup 6 0x2bc2003cf1b19ca0de401f800715ed010657c801b8dae3abc2e4804d00823c3458686d700323abc00d860706f216dc2be87c90f963a543fb805a8037010436b90e11e1a2c2400d8f0d0dae3be433380170032010433d8047067a0b2c0118a87037e46cc62c91191889011e00c86070dae3abc2db8ef90d06011c29a8048808f006430386d71d5e16dc77c86830cce3c34255862f0092011c0df87a080373c3436b801900820b2400d8023161901268be87ed1299011e29a84ab0009006600c8f0d161e0106180800280331b5c75785b70032010457d821903c2011c668804b11220122025c04715f6010400c86d71d5e172466d85b71df21a0c3e587710093007466c404795f608640f086d71d5e172477c866905ae3c344608041037e16dc341866721fe152c023881f0822390c1bc83bd039e400c2ab803316ba16843e48e9504161b3c1a0835d21260a4c0d78ca71d82012461d85411511012614780c307fe31da023c6d721c23c340d3404195f6006436b8ef90cce010478d8b3e80832cc45aa804100322cfc36b8eaf0b923be410c85b70d0619940198b5d0ab2113476d85ff03c23fac39d8ce503d6073c1bc85fd0bde16841ed87d10f321ff200cc01900831b5c8708b4a803b1b5c77c8669037e150c09f84d68033123c00b86d71d5e16dc23b801d043217240f0803b0032341c6888047008232ca00ccb5d0dae3abc2db80170432078423b8019166201061bd8c6500ad006636b8eaf0b6e005c2e4821903c23be401d848f21c2011c00c85a111220de40208d0480331a0c33286670dae1f2c3b880191a09011e36b8ef90cd206fc02384d6807721ac3d387bf0a6e13cc60e401d9e1a1b5c8708ef90cce005c5ea801d14ee2f5424789c3025a04dc48d84f71bce155c2ac912713022bda00ec477002e06fc57b855910d61e943d78ee51385005e36b8ef90cd2044416b801715f6022c00b86d71df219a408882d702ca06fc33d803b003a0c0450f8a3309e602b201dc0170dae0444870803b21be32fa01dc6d71df219a408882d721c2005c60381171455005e00b86d71df219a408882d7007605e40458112807f181c2db8559177a01fc41986eb01da2cba01dc03b002e044486f8a4a8077005c00e86d71df219a408882d70cce077c5798301139500b610691d506b9005e01d802d037e1b5c77c866902220b5c521853f022a005a01dc6d721c200ec01f8ef90cd2044416b8af4807f045c01d86d721c2273201dc6d71d5e00ec2e4804c8077123c00286d71df219a408882d7005a2bdc2798559220e2ef2016c11700050076786801d007600b408c8117135900b60458f0d160d007601f808b12b21b5c77c866902220b5c8708f0d0cfa06fc002802d1882312c59d89fb09f6311400e8023218a006a016c1bf12b200fc01d86d721c23c3408b89fd005a27fa01fc08b00763c346238117140500ee78686d71df219a408882d715d900b608b8f0d140e181c033402ba29208a4116402981fe41640c580268027163406540098a960e34240400784a6001c22585570519001e28a854b00fe3e94136837908960e4c32984b2800701e433e80170a6a004c4e88001138a1b5c00480b90006001c0268e6b13a5001e003895100f1002600380790dae005c4e889d50052271c015800900c2274a015c00700f2275401489c70056005c29a8a930dae19f42fe820f00c500ae03c86d70cfa005c29a82951392150429c8069134d00a64e8858f00f200044e28691002e14d401f8677068600a44e08619009a3d6487c882f0ed21f8c103831f0ba611d40b083db0a6100a600089c5005a274a003c0790cfa005c00989c3007e27444e5802b000a14f436a89c9041e271c86289c1000e17042db809913a9005e009804313a200a400b803b007e272c4e4801301d6270a014c89b0052274400b803f0076272c02a8094807700ec03c804b0092044428b82eb03bd00ee03c804b0092004c4a890e6805316dc01d8059139a274401f802880b301e402586d31761012e4e88677007e013403c881d10121f5c3f6882f00b2004c4e189d10d321a6c4e989cd138a163402585b918fe12f46c2405980f21b5c01f89d10cee20243e680490026270c16780590d59012600b89c90026274402189d30092145c4ac805c80932744009804313a6163436b886d139a270c00089c50562005c33b89cb00aa012202cc9d10b6e44544e9401780ee276400b8013138600fc4e8867700b2000c35d875f0002271415882d302220e3c873405980ee016200bc013002e17040214017807e274433b89d500be270412889c704261aec3b78fd7002d01a60df89ce80bf27444ea858f007e0234044805981ba2762009c9d100260164026805f00d201dc4ec807d0b821b5c16a89d513a60e54040407d80ee2764034807d00be2744009803f03c2324c2e089d480d301a4009805f109e036c002407d80b201344e885b913a501a602c804d00ca01e202fc9c900f20164026801313a2019477e8763139e27344e982f11395016603c80130d022744369805f0a9e18dc03486670cd21a64850861513a6273402c89c7216608c42b0857900620d4a034c13100bf241c4e78013007e274433b86830d321a6c5c689d3139a27144e485590a723dfc5ce82e1068218244e3909304522752009c9d100d2017c00985c91212) (ReplayFast.packedGroup 6 0x5c86780070a2e00a415c8331002e3b14867804f0dae00640c9803e8013005c00385170026241c2e480090ad619a4332810109ae029400e834d005e00f200ec017120e19a400385170b920b5c46086671dfa004c00a801d0546014c014852c803b005c2e488c10ad6241c33480070a2e135c0db80508037005c00383cd003d003e00b80131dfa1b5c1a0835d01e2007402c80171dfa1b5c0038021029a00b41a0835d01e2145c00780430a9200d400d866f055e19a415c852d121200a42db82db03c2096c81b802311021b242d84023802e01042e08017000e145c010804d003a0f6c2788efd002600e40118b4b1876316c3cb8c6c8047005c36b9115004616343e4805518a900e67558c631872011c01c80c6808300741ed8021161a005c36b804118d6008c637404190de147200dc017001e00d436b80430a92007401088c1000e004c28b800506820d7407884f105aa0b5c02d81e11da202d4088818b02420ab4197852d050a11d43338373121221942db83c7038a006c0208045009a12743d587cf052e005c010800709e23bf4009804a808b005c77e86d70042053401682e505ce011470e401b802e1b5c1a0835d01e20ab41428efd0042053400e8f531fda00b42fe85cd00be220417282e7003635dc7018e171c1e037c6e7404d802e1b5c0538c4480973aac0268c4e806b005c36b834103723bf400e8f53004223041ae8b8d120e18fc2e482a308b619a41f5801f0c960b5a007c0170dae0d041ae80f1000e145c00988a7001e0ab426b8669120d003e00b86d706820d7402e82db04ba005c36b8efd000e00840a6801d1ea60d041ae80131f8a0b6c7af8fed0a2e40b401a8101078e0b5400781111d9603e42768235032e00b416480570096017c06182e71c2638740368e1680bf005c01080070a2e13c477e801316162c1c0268b0880af005c77e834101f2001c36b8013021200840a6835d1f8a04042db8e710e3200b41498517000a13c406480570b1a2c3a02ec01700261b5c1a08ecb06ba03e42768fc51ce21c6477e801d07b600840a680f103c23b4412d91491526151c290847300ba0b5c334866d121218842db80330212000c02280730a3a1e0a02ec01700260d0407c86d706ba03c40038ecb08e63bf400e8f531da23f1473887192292078427682930a2e001427888ad0c961f942db86210b16015e019810902e216742ae87d10f961f143fb85770d9218aa00ec0170dae0d041ae80070a2e3bf4009801d00d639c4299866f091a0b5416b84d703da04aa00ec549002e004c00e8efd00ae001c28b805d00520b5c337852a80bb005c009801d1dfa015c297401d802e1b5c1a081b900422304003835d01e2034c00e805d08860ed4484866905ae41640c9852e80bb005c36b834103720084460835d01e201741568b8d120e172422d86690202007c1e9906505ad017600b80211182001c2b4805b0cd217741e0890880b7005c36b834106ba0b5416b825b03262a4a010c021002d01660508057819a3c4202ac67908ee1a3c3f74025817e02ec05e80b7004a01460dc86d08027004c00b40098db60022026c5371115012e0588308802f02c400b404799160d0c63340418aaa0102008cd671add003e00780108087003c8e24041801e3f7a01fc6c7001f1a04007867d00f100e63038c668063003c001402b8bc21694140401b885e006a00fcf2d020100761ae8ec50056424a00dc01b0866109473f401b9cfa109c742401984ae3f6200bc01f00f1003e0078301060a007c00384f1002e15b428b8efd15e60ecc002807b15e9005e0078301060a007c0098af6801f003c0008b0e801f010c00780138a32001a007c0430026006c77e8517008600e43548013001e0cf40008005120e01345868b0b025e2c22007c0430cfa004c000800f002e2914585801b0dae0bb458285391dfa145c0628b08802f000400b400f8002003c00bc1bf1489003e021867d002600e42db8001148a2c0c36b8017161a003c04185f90fd1003e19a8099001e1c2c58840178086004c00d868d00022c0c19a86d70cf600e42db804d0c0e02bc024401380022bb2007c33b0025002605e80bf08de0aac05940078dae3abc2e486d7000e3be43348017037e002401884d68013007430986d721c200640038f0d1d5e08640f0804d004600fc00b8b4911823be433482d7037e002479686070b6e1a0c0078639101601041a086cd053a20c422587d707a20e4c2d9859116bd010636b90e11e1a052c0df8219041619f41ae88af0d5e070412d84b90afe220200ec007002e0074018c6d721c200640038f0d04163abc10c81e1009a008c01f801716923cb40a586071df219a416b88c10b6e199c208854b21fe3c941d583bd0aae31fc41986eb0c560a4c1ae902300ca04dc03a8d88801300c400488ac802f001c10c81e100321b5c026802321c22d24003821903c2006436b804d0046181c77c86830cd23c3400b83a50d9a0d04755835d00560caa00bc0070432078400c86d7009a008c7578ef9002e16dc33390e100822d4c01d8b3c8083181c78d876316a620d43e288330dd603b44c7403f800e08640f080190dae01340118f0d1619001e00d8f0d15da006c4e1801b0dae438457a804d008200642c6801b002e1b5c75785b71df2199c09b8607000e2bcc23b84f700a2019c57b82c500e2)) (q (ReplayFast.packedGroup 3 0x235c009800709e2145c002801d005a00ac2e486070065002600b8013000e145c002800309e23bf40a586d7005a003c0048019036e404400f83cd076a003400e801102a6056c6be8d890b5e35da008c01102aa37746f585af1bc5003600b80070a2e007c00685b71dfa004c0048019002a00cc00284f11182003c08890590e3e00742a4852d00be19bc24582d50ad2078400b86950dae181c735804915c60cdc58f401f802e3bf40098019002a2424333866905ae416429685490e3d00765a5910916a9006600b80070a2e3bf40098ec5219e013c00c8027115a1ccc081806b1d960ae4198852d0a66151c11483f08033) (q (ReplayFast.packedGroup 2 0x74238825d022200440068015001638946bd8dc70b5600dc06b806f1c5a1bbc1e083c7206e1bec71184d51c4d002e00b8003000e145c77e82e90016223c01d8b08802b38440aa8d8e8023005c0038517001e000c00d847100523bf47a98397076a24243338532801b005c0078efd0296000c00486d70036) (ReplayFast.packedGroup 1 0x310002005c00780130dae001c77e802d029613c428b8003000a0024012835d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32858 : (runProg 6 (evenMask 217) (s32858,get4 s32858 0) p32858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h76 h80 h84 h94 h96 h100 h109 h114 h115 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z942 u20 20),(R (R Z4807 u76 76) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1942,Z5379,Z1942,Z1942⟩,⟨Z2826,Z7158,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z4955,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7827,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4200,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1397 28),(R (R Z5086 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2255,(R Z5840 u114 114),Z2255,Z2255⟩,Z3380⟩,⟨⟨(R Z674 u16 16),Z4612,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R Z1736 u36 36),Z5208,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u80 Z2487 80),Z6759,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R Z4864 u76 76),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5408 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2884,Z7229,Z2884,Z2884⟩⟩,⟨⟨Z294,Z4086,Z294,Z294⟩,⟨Z1212,Z5002,Z1212,Z1212⟩,⟨Z2162,(R Z5732 u114 114),Z2162,Z2162⟩,Z3071⟩,⟨⟨Z483,Z4248,Z483,Z483⟩,⟨(R Z1472 u61 61),(R (R (R Z5110 u20 20) u84 84) u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u109 Z2326 109),Z5958,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3447⟩,⟨⟨(R u7 Z723 7),Z4715,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1793 100),Z5270,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2586 u54 54),Z6884,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3959,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1084,(R (R Z4904 u20 20) u84 84),Z1084,Z1084⟩,⟨(R u71 Z2019 71),Z5464,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2924,Z7308,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4130 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2206,Z5757,Z2206,Z2206⟩,(R u126 Z3202 126)⟩,⟨⟨Z519,Z4330,Z519,Z519⟩,⟨Z1553,(R (R Z5153 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u62 Z2368 62),Z6134,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3524⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u100 Z1858 100),(R Z5301 u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6904,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4011 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),Z4927,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2068 100),Z5492,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2952 121),Z7615,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4168 u20 20) u84 84) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1343 28),(R (R Z5066 u20 20) u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2234,Z5784,Z2234,Z2234⟩,Z3319⟩,⟨⟨Z599,Z4563,Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R (R Z5180 u20 20) u84 84) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u109 Z2429 109),Z6720,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3581⟩,⟨⟨Z864,(R Z4774 u76 76),Z864,Z864⟩,⟨(R Z1897 u45 45),(R Z5334 u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2757,Z7044,Z2757,Z2757⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4811 u76 76),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1950 u54 54),Z5386,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u63 Z2836 63),Z7204,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z265,Z4055,Z265,Z265⟩,⟨(R u71 Z1169 71),(R Z4961 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z7847,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4216,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R Z5093 u20 20) u84 84),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u100 Z2270 100),(R Z5845 u115 115),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3386⟩,⟨⟨(R Z678 u16 16),Z4659,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u100 Z1749 100),(R Z5216 u114 114),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2501,Z6763,Z2501,Z2501⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,(R (R Z4870 u76 76) u114 114),Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5413,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7261,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z298,Z4106,Z298,Z298⟩,⟨Z1224,Z5008,Z1224,Z1224⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,Z3105⟩,⟨⟨(R Z487 u76 76),Z4260,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1490,(R (R Z5138 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u109 Z2339 109),Z6022,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3458⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4734 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1846 100),Z5274,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2621,Z6889,Z2621,Z2621⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u54 54),(R (R Z4910 u20 20) u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2024,Z5469,Z2024,Z2024⟩,⟨Z2928,Z7393,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4146 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R Z5044 u114 114),Z1288,Z1288⟩,⟨Z2213,(R Z5769 u115 115),Z2213,Z2213⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z541 u76 76),(R Z4350 u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 Z1580 96),(R (R (R Z5159 u20 20) u84 84) u114 114),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6158,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3534⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1862 100),Z5308,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u100 Z2709 100),Z6913,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3775⟩⟩,⟨⟨⟨Z141,(R Z4022 u76 76),Z141,Z141⟩,⟨Z1129,Z4933,Z1129,Z1129⟩,⟨Z2072,(R Z5497 u114 114),Z2072,Z2072⟩,⟨(R u121 Z2957 121),Z7632,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4174 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1349 28),(R (R Z5070 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,Z3328⟩,⟨⟨(R u109 Z629 109),(R Z4570 u115 115),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1692 65),(R (R (R Z5185 u20 20) u84 84) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2440 109),Z6736,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3591⟩,⟨⟨(R Z888 u20 20),(R Z4780 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u109 Z1905 109),Z5338,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2767 u125 125),Z7051,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z4824 u76 76),Z1023,Z1023⟩,⟨Z1969,(R Z5398 u115 115),Z1969,Z1969⟩,⟨Z2855,Z7218,Z2855,Z2855⟩⟩,⟨⟨Z270,Z4060,Z270,Z270⟩,⟨(R u71 Z1175 71),Z4969,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2137,Z5582,Z2137,Z2137⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z440,(R Z4231 u114 114),Z440,Z440⟩,⟨Z1450,(R (R Z5098 u20 20) u84 84),Z1450,Z1450⟩,⟨(R u100 Z2276 100),(R (R Z5854 u114 114) u115 115),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3424⟩,⟨⟨(R u80 Z689 80),(R Z4682 u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1763 u114 114),(R Z5229 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2518 57),Z6815,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,(R (R Z4883 u76 76) u114 114),Z1074,Z1074⟩,⟨(R u7 Z1996 7),Z5427,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2907,Z7274,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z315 7),Z4114,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R Z5016 u115 115),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,(R Z5743 u115 115),Z2187,Z2187⟩,(R Z3121 u92 92)⟩,⟨⟨Z491,Z4280,Z491,Z491⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5143 u20 20) u84 84) u115 115),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6050,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z4740 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1850 100),Z5281,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2633,Z6894,Z2633,Z2633⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3983 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R (R Z4916 u20 20) u84 84) u115 115),Z1105,Z1105⟩,⟨(R Z2053 u36 36),(R Z5476 u115 115),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2940 57),Z7569,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4152 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1305,Z5051,Z1305,Z1305⟩,⟨Z2222,(R (R Z5774 u114 114) u115 115),Z2222,Z2222⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z548,Z4407,Z548,Z548⟩,⟨(R u96 Z1585 96),(R (R Z5163 u20 20) u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2391 126),Z6198,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1866 100),Z5320,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2738,Z6931,Z2738,Z2738⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4027 u76 76) u114 114),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1139 7),Z4942,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,Z5504,Z2076,Z2076⟩,⟨(R (R u121 Z2964 121) u125 125),Z7708,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4181 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1386,(R (R Z5077 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2242,(R Z5805 u114 114),Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u109 Z638 109),Z4579,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1701 65),Z5194,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,Z6743,Z2459,Z2459⟩,Z3606⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4790 u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1920,(R Z5368 u115 115),Z1920,Z1920⟩,⟨(R u126 Z2800 126),Z7082,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1049,(R Z4859 u76 76),Z1049,Z1049⟩,⟨Z1974,(R (R Z5403 u114 114) u115 115),Z1974,Z1974⟩,⟨(R Z2875 u127 127),Z7223,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z290,Z4067,Z290,Z290⟩,⟨(R Z1205 u20 20),(R Z4974 u115 115),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2154,Z5713,Z2154,Z2154⟩,(R u121 Z3047 121)⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨Z1461,(R (R Z5105 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u100 Z2285 100),(R Z5864 u115 115),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3430⟩,⟨⟨(R u7 Z716 7),(R Z4694 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u36 36),Z5261,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2576,Z6875,Z2576,Z2576⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1078,(R (R Z4890 u76 76) u114 114),Z1078,Z1078⟩,⟨(R u71 Z2012 71),(R Z5458 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2917,Z7288,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4124 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),Z5025,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z5750,Z2196,Z2196⟩,(R u62 Z3193 62)⟩,⟨⟨Z514,Z4299,Z514,Z514⟩,⟨(R u62 Z1510 62),(R (R Z5148 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2362 62),Z6090,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3506⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R (R Z4746 u76 76) u115 115),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u100 Z1854 100),Z5294,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2667,Z6898,Z2667,Z2667⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z4921,Z1114,Z1114⟩,⟨(R u100 Z2061 100),(R Z5488 u114 114),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2947 57),Z7601,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4163 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1339 u94 94),(R (R Z5059 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2228,(R Z5779 u115 115),Z2228,Z2228⟩,(R u126 Z3304 126)⟩,⟨⟨(R u28 Z556 28),Z4543,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5175 u20 20) u84 84),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u63 Z2407 63),Z6705,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3566⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1870 100),Z5325,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6988,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4036 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z4948,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z5544,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7796,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u92 92),(R (R (R Z5082 u20 20) u84 84) u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2248,Z5811,Z2248,Z2248⟩,Z3372⟩,⟨⟨Z652,Z4596,Z652,Z652⟩,⟨Z1712,(R Z5202 u114 114),Z1712,Z1712⟩,⟨(R (R Z2478 u16 16) u64 64),Z6752,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3633⟩,⟨⟨Z917,(R Z4797 u76 76),Z917,Z917⟩,⟨Z1931,Z5375,Z1931,Z1931⟩,⟨(R u126 Z2813 126),Z7094,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R (R Z4808 u76 76) u115 115),Z943,Z943⟩,⟨(R Z1945 u54 54),Z5380,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u63 Z2827 63),Z7175,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4044 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z4956,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5557,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7830,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4211,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),(R (R Z5088 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2258,(R Z5841 u114 114),Z2258,Z2258⟩,Z3382⟩,⟨⟨(R Z675 u16 16),Z4615,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1739 100),Z5211,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u80 Z2489 80),Z6760,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,(R Z4865 u76 76),Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R Z5409 u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2885,Z7257,Z2885,Z2885⟩⟩,⟨⟨Z295,Z4094,Z295,Z295⟩,⟨(R u96 Z1217 96),Z5005,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2169,(R Z5733 u115 115),Z2169,Z2169⟩,(R u28 Z3080 28)⟩,⟨⟨Z484,Z4254,Z484,Z484⟩,⟨Z1484,(R (R Z5111 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u109 Z2330 109),Z5962,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3451⟩,⟨⟨(R u7 Z725 7),Z4716,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1796 100),(R Z5271 u114 114),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2616,Z6885,Z2616,Z2616⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1087,(R (R Z4905 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u71 Z2021 71),Z5466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2925,Z7330,Z2925,Z2925⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4132 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5040,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5758,Z2207,Z2207⟩,(R u126 Z3204 126)⟩,⟨⟨Z535,Z4332,Z535,Z535⟩,⟨(R u63 Z1566 63),(R (R Z5154 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6138,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3527⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z4752 u20 20) u76 76) u84 84),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1859 100),(R Z5303 u115 115),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6905,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),Z4930,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2069 100),(R (R Z5494 u114 114) u115 115),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2953 121),Z7624,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4170 u20 20) u84 84) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1344 28),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2235,Z5786,Z2235,Z2235⟩,Z3322⟩,⟨⟨(R Z621 u45 45),Z4564,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1666 1),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z6731,Z2432,Z2432⟩,Z3583⟩,⟨⟨Z873,(R Z4775 u76 76),Z873,Z873⟩,⟨(R u109 Z1899 109),(R Z5335 u115 115),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2758,Z7046,Z2758,Z2758⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4815 u76 76),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1951,Z5387,Z1951,Z1951⟩,⟨(R u63 Z2840 63),Z7206,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z267,Z4056,Z267,Z267⟩,⟨(R u71 Z1171 71),Z4962,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5574 u114 114),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z3022 57),Z7851,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4219,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5095 u20 20) u84 84),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2271,Z5847,Z2271,Z2271⟩,Z3388⟩,⟨⟨(R u80 Z679 80),Z4667,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u100 Z1751 100),(R Z5217 u115 115),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2507,Z6794,Z2507,Z2507⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R (R Z4871 u76 76) u115 115),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z5415,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7262,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4107,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1228 96),Z5010,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2183,(R (R Z5738 u114 114) u115 115),Z2183,Z2183⟩,Z3118⟩,⟨⟨(R Z488 u76 76),Z4274,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5139 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6029,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3489⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4735 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1847 100),Z5275,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2623,Z6890,Z2623,Z2623⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u54 54),(R (R Z4911 u20 20) u84 84),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2030,Z5470,Z2030,Z2030⟩,⟨Z2929,Z7492,Z2929,Z2929⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4147 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1299 28),(R Z5045 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2217,Z5770,Z2217,Z2217⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z543 u76 76),(R Z4352 u115 115),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1581 96),(R (R (R Z5160 u20 20) u84 84) u115 115),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u126 Z2386 126),Z6162,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1863 100),Z5310,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u115 115),Z6919,(R (R (R Z2714 u84 84) u114 114) u115 115),(R (R (R Z2714 u84 84) u114 114) u115 115)⟩,Z3776⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4023 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),Z4935,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),(R Z5499 u115 115),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2961 121),Z7639,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4176 u20 20) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1358,(R (R Z5071 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2239,(R (R Z5802 u114 114) u115 115),Z2239,Z2239⟩,Z3335⟩,⟨⟨Z631,Z4574,Z631,Z631⟩,⟨(R u65 Z1694 65),(R (R Z5187 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z6737,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3593⟩,⟨⟨Z895,(R Z4785 u76 76),Z895,Z895⟩,⟨(R u109 Z1908 109),Z5363,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2769 u125 125),Z7052,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z4849 u76 76),Z1032,Z1032⟩,⟨Z1971,Z5399,Z1971,Z1971⟩,⟨(R (R Z2872 u115 115) u127 127),Z7219,(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨Z286,Z4062,Z286,Z286⟩,⟨Z1182,Z4970,Z1182,Z1182⟩,⟨Z2145,Z5710,Z2145,Z2145⟩,(R u57 Z3032 57)⟩,⟨⟨Z452,(R Z4233 u115 115),Z452,Z452⟩,⟨Z1455,(R (R Z5099 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u100 Z2279 100),(R (R Z5855 u114 114) u115 115),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3425⟩,⟨⟨(R u80 Z691 80),(R Z4683 u114 114),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1765,(R Z5230 u115 115),Z1765,Z1765⟩,⟨(R u121 Z2550 121),Z6818,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R (R Z4884 u76 76) u115 115),Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z5428,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2909,Z7275,Z2909,Z2909⟩⟩,⟨⟨(R u7 Z316 7),Z4115,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),Z5017,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,(R Z5744 u115 115),Z2188,Z2188⟩,(R Z3123 u92 92)⟩,⟨⟨(R Z492 u76 76),Z4286,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1499 u125 125),(R (R Z5144 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6066,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R Z4741 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1851 100),Z5282,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2634,Z6895,Z2634,Z2634⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3984 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,(R (R Z4917 u20 20) u84 84),Z1106,Z1106⟩,⟨(R Z2055 u36 36),Z5477,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2941 57),Z7576,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4154 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1313,Z5052,Z1313,Z1313⟩,⟨Z2223,(R Z5775 u114 114),Z2223,Z2223⟩,(R u126 Z3301 126)⟩,⟨⟨(R u28 Z549 28),Z4516,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1591,(R (R (R Z5172 u20 20) u84 84) u114 114),Z1591,Z1591⟩,⟨(R u126 Z2393 126),Z6354,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3551⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z4763 u20 20) u76 76) u84 84) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1867 100),(R Z5321 u114 114),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6947,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4030 u76 76) u115 115),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1141 7),Z4945,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,Z5532,Z2080,Z2080⟩,⟨Z2965,Z7780,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4182 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1387,(R (R Z5078 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2243,(R Z5807 u115 115),Z2243,Z2243⟩,Z3355⟩,⟨⟨(R u109 Z641 109),Z4580,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1703 65),Z5197,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2465,Z6744,Z2465,Z2465⟩,Z3611⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R (R Z4793 u76 76) u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1924,Z5369,Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z7083,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1050,(R Z4861 u76 76),Z1050,Z1050⟩,⟨Z1975,(R Z5404 u114 114),Z1975,Z1975⟩,⟨(R (R Z2876 u115 115) u127 127),Z7224,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨Z291,Z4082,Z291,Z291⟩,⟨(R Z1206 u32 32),Z4975,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2157,Z5714,Z2157,Z2157⟩,(R u121 Z3048 121)⟩,⟨⟨Z472,Z4243,Z472,Z472⟩,⟨Z1464,(R (R Z5106 u20 20) u84 84),Z1464,Z1464⟩,⟨(R Z2291 u76 76),(R Z5866 u115 115),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3441⟩,⟨⟨(R u7 Z719 7),Z4710,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u36 36),(R Z5262 u114 114),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2581 u54 54),Z6879,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3903 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z4892 u76 76) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5459 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2920,Z7289,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4126 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),Z5027,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z5754,Z2198,Z2198⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z515,Z4302,Z515,Z515⟩,⟨(R u62 Z1518 62),(R (R Z5150 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2364 62),Z6094,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3517⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4747 u76 76),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u100 Z1855 100),Z5296,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2668,Z6899,Z2668,Z2668⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3992 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,Z4922,Z1115,Z1115⟩,⟨(R u100 Z2062 100),(R Z5489 u115 115),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7602,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4164 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5062 u20 20) u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2230,(R Z5780 u115 115),Z2230,Z2230⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u28 Z560 28),Z4554,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R Z5176 u20 20) u84 84),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u63 Z2411 63),Z6713,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3568⟩,⟨⟨(R u65 Z854 65),(R Z4768 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5329,Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z7032,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4038 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z4949,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z5545 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7817,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4192,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),(R (R (R Z5083 u20 20) u84 84) u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2249,Z5812,Z2249,Z2249⟩,Z3373⟩,⟨⟨Z657,(R Z4602 u115 115),Z657,Z657⟩,⟨Z1729,(R Z5203 u115 115),Z1729,Z1729⟩,⟨(R (R Z2479 u16 16) u64 64),Z6755,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3635⟩,⟨⟨(R Z938 u20 20),(R Z4803 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1935,(R Z5376 u114 114),Z1935,Z1935⟩,⟨(R u126 Z2818 126),Z7107,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,(R Z4809 u76 76),Z954,Z954⟩,⟨(R Z1948 u54 54),(R Z5384 u114 114),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2828,Z7202,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4050 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z4959,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5566 u114 114),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7831,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4214,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1404 28),(R (R Z5091 u20 20) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2261,(R Z5843 u115 115),Z2261,Z2261⟩,Z3384⟩,⟨⟨(R Z676 u16 16),(R Z4651 u114 114),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u100 Z1740 100),Z5212,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u80 Z2493 80),Z6761,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,(R Z4866 u76 76),Z1058,Z1058⟩,⟨(R u7 Z1986 7),(R Z5410 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z7258,Z2888,Z2888⟩⟩,⟨⟨Z296,(R Z4098 u114 114),Z296,Z296⟩,⟨(R u96 Z1222 96),(R Z5006 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2171,Z5734,Z2171,Z2171⟩,(R u28 Z3091 28)⟩,⟨⟨Z485,Z4256,Z485,Z485⟩,⟨Z1485,(R (R Z5112 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u109 Z2332 109),Z5978,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3455⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4723,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1817 u115 115),(R Z5272 u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2619,Z6887,Z2619,Z2619⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3975 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,(R (R Z4906 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u71 Z2022 71),(R Z5467 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2926,Z7335,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4134 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R (R Z5042 u114 114) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,(R u126 Z3207 126)⟩,⟨⟨Z538,Z4336,Z538,Z538⟩,⟨(R u63 Z1569 63),(R (R Z5155 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6142,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3531⟩,⟨⟨Z811,(R (R (R Z4753 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨(R u100 Z1860 100),(R Z5304 u115 115),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6906,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4931 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,(R Z5495 u114 114),Z2070,Z2070⟩,⟨(R u121 Z2955 121),Z7630,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4171 u20 20) u84 84) u115 115),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u28 Z1346 28),(R (R (R Z5068 u20 20) u84 84) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2236,(R Z5796 u114 114),Z2236,Z2236⟩,Z3325⟩,⟨⟨(R Z625 u45 45),(R Z4566 u114 114),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1672 1),(R (R (R Z5183 u20 20) u84 84) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2434,Z6734,Z2434,Z2434⟩,Z3585⟩,⟨⟨Z882,(R Z4777 u76 76),Z882,Z882⟩,⟨(R u109 Z1902 109),Z5336,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2761,Z7048,Z2761,Z2761⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z4816 u76 76),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1954,Z5388,Z1954,Z1954⟩,⟨Z2848,Z7211,Z2848,Z2848⟩⟩,⟨⟨Z268,Z4058,Z268,Z268⟩,⟨(R u71 Z1172 71),Z4963,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5575 u114 114),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7852,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4220,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R (R Z5096 u20 20) u84 84) u114 114),Z1447,Z1447⟩,⟨(R u100 Z2273 100),Z5848,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3390⟩,⟨⟨(R u80 Z680 80),Z4668,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u100 Z1753 100),Z5218,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2509 57),Z6795,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,(R Z4873 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5421,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7263,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4108,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1231 u84 84),Z5014,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2185,(R Z5739 u114 114),Z2185,Z2185⟩,(R Z3119 u92 92)⟩,⟨⟨(R Z489 u76 76),Z4276,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5141 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6030,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3491⟩,⟨⟨(R u71 Z742 71),(R Z4736 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1848 100),(R Z5279 u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2629,Z6892,Z2629,Z2629⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u54 54),(R (R Z4914 u20 20) u84 84),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2044,Z5471,Z2044,Z2044⟩,⟨Z2930,Z7508,Z2930,Z2930⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4148 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1300 28),(R Z5047 u115 115),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2219,Z5771,Z2219,Z2219⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z544 u76 76),Z4356,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 Z1582 96),(R (R Z5161 u20 20) u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2388 126),Z6166,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1864 100),Z5317,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2719,Z6920,Z2719,Z2719⟩,Z3778⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4024 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1135 7),Z4938,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),(R Z5500 u115 115),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2962 121),Z7659,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4178 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,(R (R Z5073 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2240,(R Z5803 u114 114),Z2240,Z2240⟩,Z3351⟩,⟨⟨(R u109 Z632 109),Z4575,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1695 65),(R (R Z5188 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6739,Z2454,Z2454⟩,Z3594⟩,⟨⟨Z907,(R Z4788 u76 76),Z907,Z907⟩,⟨(R u109 Z1911 109),Z5366,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2770 u125 125),Z7065,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z4853 u76 76) u114 114),Z1044,Z1044⟩,⟨Z1972,Z5400,Z1972,Z1972⟩,⟨(R (R Z2873 u115 115) u127 127),Z7220,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,⟨(R (R Z1203 u20 20) u32 32),Z4972,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2147,(R Z5711 u114 114),Z2147,Z2147⟩,(R u57 Z3033 57)⟩,⟨⟨Z453,(R Z4236 u115 115),Z453,Z453⟩,⟨Z1458,(R (R Z5100 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2280,(R Z5858 u114 114),Z2280,Z2280⟩,Z3427⟩,⟨⟨(R Z703 u94 94),(R Z4687 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1787 u36 36),Z5233,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2551 121),Z6855,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3674⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z1076,(R Z4885 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5454,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2910,Z7284,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4122 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5018,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z5745 u115 115),Z2189,Z2189⟩,(R u62 Z3189 62)⟩,⟨⟨Z499,(R Z4290 u114 114),Z499,Z499⟩,⟨(R u62 Z1507 62),(R (R Z5145 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2348,Z6074,Z2348,Z2348⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R Z4744 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1852 100),Z5283,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2635,Z6896,Z2635,Z2635⟩,Z3750⟩⟩,⟨⟨⟨Z87,(R Z3986 u76 76),Z87,Z87⟩,⟨Z1108,(R (R Z4918 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u100 Z2057 100),Z5478,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2945 57),Z7587,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,(R (R Z4156 u20 20) u84 84),Z334,Z334⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5057 u20 20) u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2224,(R Z5776 u114 114),Z2224,Z2224⟩,(R u126 Z3302 126)⟩,⟨⟨(R u28 Z554 28),(R Z4531 u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1605 u127 127),(R (R (R Z5173 u20 20) u84 84) u115 115),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2394 126),Z6394,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3563⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1868 100),(R Z5322 u115 115),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6955,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4032 u76 76) u115 115),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4946 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7781,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4183 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1388 u92 92),(R (R Z5079 u20 20) u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,(R Z5808 u115 115),Z2245,Z2245⟩,Z3357⟩,⟨⟨(R u109 Z644 109),Z4582,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1704 65),Z5198,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),Z6747,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3613⟩,⟨⟨(R Z915 u114 114),(R (R Z4794 u76 76) u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,Z5371,Z1925,Z1925⟩,⟨(R u126 Z2807 126),Z7084,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,(R (R Z4862 u76 76) u114 114),Z1051,Z1051⟩,⟨Z1976,(R Z5405 u114 114),Z1976,Z1976⟩,⟨(R (R Z2877 u115 115) u127 127),Z7226,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨Z292,Z4083,Z292,Z292⟩,⟨(R (R Z1207 u20 20) u32 32),Z4976,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2159,Z5715,Z2159,Z2159⟩,(R u121 Z3060 121)⟩,⟨⟨Z473,Z4246,Z473,Z473⟩,⟨(R Z1469 u61 61),(R (R Z5108 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u109 Z2323 109),Z5869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),Z4711,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5263 u115 115),Z1791,Z1791⟩,⟨(R Z2582 u54 54),Z6881,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3911,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1081,(R (R Z4896 u76 76) u115 115),Z1081,Z1081⟩,⟨(R u71 Z2016 71),Z5460,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2922,Z7290,Z2922,Z2922⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4127 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z5036 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,(R Z5755 u114 114),Z2200,Z2200⟩,(R u126 Z3200 126)⟩,⟨⟨Z517,Z4306,Z517,Z517⟩,⟨(R u62 Z1519 62),(R (R (R Z5151 u20 20) u84 84) u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2365 62),Z6114,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z4748 u76 76),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u100 Z1856 100),(R (R Z5298 u114 114) u115 115),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2671,Z6900,Z2671,Z2671⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3994 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z4923,Z1118,Z1118⟩,⟨Z2064,Z5490,Z2064,Z2064⟩,⟨(R u121 Z2949 121),Z7603,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4166 u20 20) u84 84) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5063 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2232,(R Z5781 u115 115),Z2232,Z2232⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u28 Z562 28),Z4556,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R (R (R Z5178 u20 20) u84 84) u114 114) u115 115),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2423 u45 45),Z6717,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3569⟩,⟨⟨(R u65 Z856 65),(R Z4770 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1893 u45 45),Z5330,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2746,Z7040,Z2746,Z2746⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4039 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z4950,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z5547,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7824,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4195,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1392 u92 92),(R (R Z5084 u20 20) u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2252,(R (R Z5838 u114 114) u115 115),Z2252,Z2252⟩,Z3375⟩,⟨⟨Z660,Z4607,Z660,Z660⟩,⟨(R Z1734 u36 36),Z5204,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6757,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3642⟩,⟨⟨(R Z940 u20 20),(R Z4804 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R Z5377 u115 115),Z1937,Z1937⟩,⟨(R Z2821 u114 114),Z7113,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z4810 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1949 u54 54),(R Z5385 u115 115),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u63 Z2830 63),Z7203,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z247,(R (R Z4052 u20 20) u84 84),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z4960 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5568,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),Z7846,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4215,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1410 28),(R (R Z5092 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2269,(R Z5844 u115 115),Z2269,Z2269⟩,Z3385⟩,⟨⟨Z677,(R Z4654 u115 115),Z677,Z677⟩,⟨Z1743,Z5215,Z1743,Z1743⟩,⟨(R u80 Z2498 80),Z6762,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1060,(R Z4869 u76 76),Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z5412,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2897,Z7260,Z2897,Z2897⟩⟩,⟨⟨Z297,(R Z4099 u114 114),Z297,Z297⟩,⟨(R u96 Z1223 96),(R Z5007 u115 115),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2173,Z5735,Z2173,Z2173⟩,(R Z3092 u64 64)⟩,⟨⟨Z486,Z4259,Z486,Z486⟩,⟨Z1487,(R (R Z5113 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u109 Z2336 109),Z5994,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3456⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1845 100),Z5273,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2620,Z6888,Z2620,Z2620⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,(R (R Z4907 u20 20) u84 84),Z1093,Z1093⟩,⟨(R u71 Z2023 71),(R Z5468 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2927,Z7338,Z2927,Z2927⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4136 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5043 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z5768 u114 114),Z2212,Z2212⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z540 u76 76),Z4344,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1574 u32 32),(R (R Z5158 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6150,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3533⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1861 100),(R Z5305 u115 115),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6908,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4016 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4932 u115 115),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,(R Z5496 u114 114),Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z7631,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4172 u20 20) u84 84) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1347 28),(R (R Z5069 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2237,Z5798,Z2237,Z2237⟩,Z3326⟩,⟨⟨Z628,(R Z4567 u114 114),Z628,Z628⟩,⟨(R u65 Z1689 65),(R (R (R Z5184 u20 20) u84 84) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2438 109),Z6735,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3589⟩,⟨⟨(R Z885 u20 20),(R (R Z4778 u76 76) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1903,Z5337,Z1903,Z1903⟩,⟨(R Z2766 u125 125),Z7049,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u115 115),(R Z4819 u76 76),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1957,(R Z5397 u114 114),Z1957,Z1957⟩,⟨Z2854,Z7215,Z2854,Z2854⟩⟩,⟨⟨Z269,Z4059,Z269,Z269⟩,⟨(R u71 Z1174 71),Z4964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5581,Z2136,Z2136⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z436,Z4227,Z436,Z436⟩,⟨Z1449,(R (R (R Z5097 u20 20) u84 84) u115 115),Z1449,Z1449⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,Z3422⟩,⟨⟨Z683,(R Z4679 u114 114),Z683,Z683⟩,⟨Z1756,Z5220,Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z6809,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,(R Z4874 u76 76),Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z5424,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2905,Z7264,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z306 7),Z4110,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R Z5015 u114 114),Z1235,Z1235⟩,⟨Z2186,(R Z5741 u114 114),Z2186,Z2186⟩,(R Z3120 u92 92)⟩,⟨⟨(R Z490 u76 76),Z4278,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5142 u20 20) u84 84) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6034,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R Z4737 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1849 100),(R Z5280 u115 115),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R (R (R Z4915 u20 20) u84 84) u114 114),Z1103,Z1103⟩,⟨(R Z2052 u36 36),(R Z5475 u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2939 57),Z7518,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4150 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1302 28),(R Z5049 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2220,Z5772,Z2220,Z2220⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z545,Z4362,Z545,Z545⟩,⟨(R u96 Z1584 96),(R (R Z5162 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2390 126),Z6181,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3547⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1865 100),Z5318,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2735,Z6925,Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4026 u76 76) u114 114),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),Z4941,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z5503,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2963 121),Z7683,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4180 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R (R Z5074 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2241,(R Z5804 u114 114),Z2241,Z2241⟩,Z3352⟩,⟨⟨(R u109 Z635 109),Z4576,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1698 65),(R (R Z5190 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2455,Z6741,Z2455,Z2455⟩,Z3596⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R Z4789 u76 76),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u109 Z1914 109),(R Z5367 u114 114),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2771 u125 125),Z7067,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z4855 u76 76),Z1046,Z1046⟩,⟨Z1973,Z5401,Z1973,Z1973⟩,⟨(R Z2874 u115 115),Z7222,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z289,Z4064,Z289,Z289⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4973 u114 114),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2149,(R Z5712 u115 115),Z2149,Z2149⟩,(R u57 Z3034 57)⟩,⟨⟨Z456,Z4239,Z456,Z456⟩,⟨Z1459,(R (R Z5104 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u100 Z2282 100),(R Z5860 u114 114),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3428⟩,⟨⟨Z705,(R Z4688 u114 114),Z705,Z705⟩,⟨(R Z1788 u36 36),Z5258,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6866,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z4887 u76 76),Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z5457,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2911,Z7287,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4123 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),Z5019,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z5748,Z2194,Z2194⟩,(R u62 Z3190 62)⟩,⟨⟨Z503,Z4298,Z503,Z503⟩,⟨(R u62 Z1509 62),(R (R Z5146 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2360 62),Z6082,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3505⟩,⟨⟨(R u71 Z751 71),(R (R Z4745 u76 76) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1853 100),(R Z5292 u114 114),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2666,Z6897,Z2666,Z2666⟩,Z3754⟩⟩,⟨⟨⟨Z88,(R Z3988 u76 76),Z88,Z88⟩,⟨Z1109,(R (R Z4919 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2059,Z5479,Z2059,Z2059⟩,⟨(R u57 Z2946 57),Z7598,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4162 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5058 u20 20) u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2226,(R Z5777 u114 114),Z2226,Z2226⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z555,Z4539,Z555,Z555⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5174 u20 20) u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,Z3564⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1869 100),Z5323,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6978,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4035 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4947 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5537 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7795,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,(R (R Z4184 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1389 u92 92),(R (R Z5081 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2246,(R Z5809 u115 115),Z2246,Z2246⟩,Z3359⟩,⟨⟨Z646,Z4594,Z646,Z646⟩,⟨Z1706,Z5201,Z1706,Z1706⟩,⟨(R (R Z2477 u16 16) u64 64),Z6751,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3620⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z4796 u76 76),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1928,Z5373,Z1928,Z1928⟩,⟨(R u126 Z2812 126),Z7088,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,(R (R Z4863 u76 76) u115 115),Z1053,Z1053⟩,⟨Z1977,(R Z5406 u114 114),Z1977,Z1977⟩,⟨Z2878,Z7227,Z2878,Z2878⟩⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,⟨(R u96 Z1210 96),Z4977,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2161,(R Z5719 u114 114),Z2161,Z2161⟩,(R (R Z3069 u115 115) u127 127)⟩,⟨⟨Z476,Z4247,Z476,Z476⟩,⟨(R Z1470 u61 61),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u109 Z2325 109),Z5954,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3446⟩,⟨⟨(R u7 Z722 7),Z4714,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1792 100),Z5264,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2585 u54 54),Z6883,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z4901 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5462,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2923,Z7292,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4128 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R Z5037 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2204,(R Z5756 u115 115),Z2204,Z2204⟩,(R u126 Z3201 126)⟩,⟨⟨Z518,Z4308,Z518,Z518⟩,⟨(R u62 Z1520 62),(R (R (R Z5152 u20 20) u84 84) u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),Z6118,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3521⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4749 u76 76),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u100 Z1857 100),(R Z5299 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2677,Z6903,Z2677,Z2677⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),Z4926,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2067 100),Z5491,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2951 121),Z7604,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4167 u20 20) u84 84) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1342 28),(R (R Z5064 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2233,Z5783,Z2233,Z2233⟩,Z3318⟩,⟨⟨(R u28 Z566 28),Z4562,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1659,(R (R (R Z5179 u20 20) u84 84) u114 114),Z1659,Z1659⟩,⟨(R u109 Z2428 109),Z6719,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3570⟩,⟨⟨Z859,(R Z4773 u76 76),Z859,Z859⟩,⟨Z1894,Z5333,Z1894,Z1894⟩,⟨Z2755,Z7042,Z2755,Z2755⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4040 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z4952,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5548,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7826,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4199,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R (R Z5085 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2254,(R Z5839 u114 114),Z2254,Z2254⟩,Z3378⟩,⟨⟨Z669,Z4608,Z669,Z669⟩,⟨(R Z1735 u36 36),Z5206,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u80 Z2484 80),Z6758,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3644⟩,⟨⟨(R Z941 u20 20),(R Z4806 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1939,Z5378,Z1939,Z1939⟩,⟨Z2825,Z7117,Z2825,Z2825⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32858 ok32858)
