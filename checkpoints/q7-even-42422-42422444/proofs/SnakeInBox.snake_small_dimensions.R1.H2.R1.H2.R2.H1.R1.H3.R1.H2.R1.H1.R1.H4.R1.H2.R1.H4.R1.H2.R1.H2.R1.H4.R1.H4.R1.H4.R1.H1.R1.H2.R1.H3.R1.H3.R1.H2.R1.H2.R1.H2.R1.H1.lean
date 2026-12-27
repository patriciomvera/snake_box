import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s42586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 7969786161343779700768) (lf 57349)) (node (lf 88253503491431971867082756) (lf 9150620972045170425880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377182403) (lf 9371900851529957670964) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504023779) (lf 1130514566271811592) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 7453367408067613327408) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 9371720700947792756776) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167996941) (lf 9150566945342316298294) (lf 5167996941) (lf 5167996941)) (node (lf 876621) (lf 1130507971080994852) (lf 876621) (lf 876621))) (node (node (lf 14295670931) (lf 1008922873824018516) (lf 14295670931) (lf 14295670931)) (node (lf 11879702695) (lf 9150566937645734903848) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 9150566957436944203852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007269) (lf 134704670769240) (lf 2007269) (lf 2007269))) (node (node (lf 120407060603027) (lf 9371720692151699734552) (lf 120407060603027) (lf 120407060603027)) (node (lf 991257) (lf 8486466138791496826924) (lf 991257) (lf 991257)) (node (lf 122610245066955) (lf 9150639020528540401750) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 7969849200743446724620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3162439) (lf 999887085186564128) (lf 1335443)) (node (lf 125906229502117) (lf 8412490002516081475612) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504854511622) (lf 8412724202890844700724) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 134155788370084) (lf 1130512367516958732) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 139275) (lf 963853892201398296) (lf 909831585313407038) (lf 139275)) (node (lf 90068884532267569981440010) (lf 7896026211044618059816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827023) (lf 9371999931821271629878) (lf 1827023) (lf 1827023)) (node (lf 110620845065368920025317422) (lf 1130534359494672422) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519273092) (lf 1026943869403299936) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 7583703057) (lf 8855491090059883266088) (lf 7583703057) (lf 7583703057)) (node (lf 122609976533143) (lf 9372026965513663807564) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264484952) (lf 6493947543058389352456) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10537361549) (lf 7822239225953552613400) (lf 10537361549) (lf 10537361549)) (node (lf 12685107373) (lf 9371954890327439704108) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 8855491117547673960538) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7010483406417541988374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 7453277330577507614758) (lf 13221601413)) (node (lf 96218610196643) (lf 9150404801462079504412) (lf 96218610196643) (lf 96218610196643)) (node (lf 1777861) (lf 9150666023434607001652) (lf 1777861) (lf 1777861)) (node (lf 130857387475110) (lf 1130514567211335702) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1695919) (lf 1116985075625295912) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 9371783751342576058408) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679505) (lf 8634058113476532584506) (lf 1679505) (lf 1679505)) (node (lf 140203773485263) (lf 1103500667773452336) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 963870385950048390) (lf 7526974227183351070744) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959873587) (lf 7527091331768779194412) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865689) (lf 9150593983432754987092) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007229) (lf 7969786148149640167432) (lf 2007229) (lf 2007229))) (node (node (lf 6375596059) (lf 8855355973274968883224) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192430) (lf 7822239241346715402292) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025195727) (lf 9372026976508780085344) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 7969849206241004863510) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740061023700435124228) (lf 3457383) (lf 7453277332776530870314) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 9150620974244193681436) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 8855355989767643299894) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960523) (lf 1130534358689366042) (lf 7449960523) (lf 7449960523))) (node (node (lf 11879587985) (lf 837769590141796359) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 8855392010868080934952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 9371999934020294885434) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 1130525565414785092) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119307817394327) (lf 8855193843688383250456) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282282134) (lf 8265060173910305767468) (lf 12282282134) (lf 12282282134)) (node (lf 16711885013) (lf 8855419057754612645974) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118423230) (lf 7969669056758351577100) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 123156108116120) (lf 8412697165899917639704) (lf 123156108116120) (lf 123156108116120)) (node (lf 14161584323) (lf 9150422829054728552500) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818520) (lf 9150666053121420951658) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227943) (lf 7453277323980437848090) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3440955) (lf 8191210140623480274976) (lf 286731)) (node (lf 99517145063587) (lf 9150666008041444212760) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369674949) (lf 8486466143189543338036) (lf 15369674949) (lf 15369674949)) (node (lf 15772475619) (lf 134699302060040) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 3187075) (lf 909823888732012592) (lf 95118293082253)) (node (lf 792726454291169416) (lf 7896017203845363302440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758931085) (lf 9150593966940080570422) (lf 13758931085) (lf 13758931085)) (node (lf 925741) (lf 1130525563267301412) (lf 925741) (lf 925741))) (node (node (lf 12147957893) (lf 1144030862645379156) (lf 12147957893) (lf 12147957893)) (node (lf 12819226795) (lf 8634085125178692206632) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 8486529206778466173004) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 138003608305758) (lf 8121147495) (lf 8121147495))) (node (node (lf 119857237680274) (lf 7822230218754297856024) (lf 119857237680274) (lf 119857237680274)) (node (lf 1414164371814629418) (lf 9371909854331165917228) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029609626) (lf 8412724223781565628506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 7969903243938975268876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3293511) (lf 765702103586127908) (lf 1089541)) (node (lf 8412526040113757855906) (lf 9371720694350722990108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777987) (lf 9371954894725486215220) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 134699570495500) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 1053925882802143239) (lf 8781623061066245931070) (lf 647185)) (node (lf 129204227498147) (lf 8486322021404397453352) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 8043699252721969889338) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 1130512369530224682) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517438318590189256710) (lf 1117018060974129252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849705) (lf 9372026945722454507560) (lf 132503030849705) (lf 132503030849705)) (node (lf 972895731106496662) (lf 8412679184486756958292) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712106200) (lf 7453205256490795139080) (lf 16712106200) (lf 16712106200))) (node (node (lf 14832378013) (lf 8412535036313332006936) (lf 14832378013) (lf 14832378013)) (node (lf 12684992669) (lf 9150611975841031946284) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034767) (lf 9372026973210245202010) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 720658410730946582) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3490139) (lf 7453367402570055188518) (lf 73735)) (node (lf 127005338443943) (lf 8412634117704157593628) (lf 127005338443943) (lf 127005338443943)) (node (lf 118760544960648) (lf 8043618185729653817398) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731273498665) (lf 1130491477735243802) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731789) (lf 1026915282100977708) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 8265060171711282511912) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974497) (lf 9150593969139103825978) (lf 1974497) (lf 1974497)) (node (lf 9372026984762366017742) (lf 1130534360165761072) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 48930482233367) (lf 8855139800492854706200) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347856932) (lf 8633895976193365557292) (lf 169328347856932) (lf 169328347856932)) (node (lf 14564384981) (lf 9150611997831264501844) (lf 14564384981) (lf 14564384981)) (node (lf 69826975227999) (lf 8191210127429340741640) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1318945) (lf 8412670144302153367576) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 8412535051706494795828) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202833862863) (lf 9371981942711529554020) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473693) (lf 7969903249436533407766) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92919001391241) (lf 3244399) (lf 855777394668585002) (lf 92919001391241)) (node (lf 7046766631) (lf 9372026939125384740892) (lf 7046766631) (lf 7046766631)) (node (lf 129207314784459) (lf 8412670160794827784246) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355938164155175485482) (lf 1130507970812559392) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1812127763) (lf 1035927978913873974) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 8265105207707556298792) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 8412670172889455689804) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 1130514570432561222) (lf 974931) (lf 974931))) (node (node (lf 14563877001) (lf 6715389545532692463640) (lf 14563877001) (lf 14563877001)) (node (lf 8120623157) (lf 8855355984270085161004) (lf 8120623157) (lf 8120623157)) (node (lf 15101272217) (lf 8486511197877514797142) (lf 15101272217) (lf 15101272217)) (node (lf 17249067249) (lf 7969714092754625363980) (lf 17249067249) (lf 17249067249))) (node (node (lf 2617548835) (lf 8486511163792654336024) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 8412634130898297126964) (lf 15235342531) (lf 15235342531)) (node (lf 193520556769312) (lf 1130480481410842632) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162411) (lf 8191210137324945391642) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 7969876233336327274528) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 6641584557038233780252) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 9371909858729212428340) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 1130488178260787212) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479093893) (lf 3383707) (lf 8781623053369664536624) (lf 112710479093893)) (node (lf 1400875) (lf 8486313014205142695976) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 9150611981338590085174) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1130507971215212582) (lf 1957999) (lf 1957999))) (node (node (lf 14295474309) (lf 1053959969609433174) (lf 14295474309) (lf 14295474309)) (node (lf 16040583343) (lf 8634103139577201721384) (lf 16040583343) (lf 16040583343)) (node (lf 103367511405016791359471638) (lf 9371972922318135263308) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 7453115184498247565320) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 8412526029114077249560) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 8634058105779951190060) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 8486529214475047567450) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 8191327223218675843084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 7969849213937586257956) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 8264952078723155656732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 9150611980239078457396) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 1130491477466808342) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647199) (lf 810733703893778460) (lf 8191327257303536304202) (lf 647199)) (node (lf 129205167022243) (lf 9371765736944066543656) (lf 129205167022243) (lf 129205167022243)) (node (lf 1695949) (lf 9150503897146556252218) (lf 1695949) (lf 1695949)) (node (lf 140203907735783) (lf 1130525563669954602) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615582834835) (lf 1117021359509012586) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030800529) (lf 7896017206044386557996) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348821) (lf 9150548947436481200212) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 6125057697579801018376) (lf 2056411) (lf 2056411))) (node (node (lf 14832345229) (lf 9150404799263056248856) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 9371981911925203976236) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 8855464099248444571744) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 7453232285785140805654) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3342687) (lf 7969903258232626429990) (lf 1122439)) (node (lf 127005875364007) (lf 8634031075386093895708) (lf 127005875364007) (lf 127005875364007)) (node (lf 50032947060803) (lf 8855274924974350483510) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 1130500273828397082) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 918833289090400308) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 8855355982071061905448) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069697327248) (lf 8855464078357723643962) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 9372026984762097385646) (lf 1103492972131467326) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797321) (lf 6715371531134182948888) (lf 2214797321) (lf 2214797321)) (node (lf 4228309031) (lf 8043618180232095678508) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930391) (lf 8855491114249139077204) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563509310) (lf 8191246156226359771144) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6509830173) (lf 9150539907251877609496) (lf 6509830173) (lf 6509830173)) (node (lf 401441) (lf 9150404814656219037748) (lf 401441) (lf 401441)) (node (lf 140202699579599) (lf 9150666049822886068324) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211553) (lf 972859989864153110) (lf 3211553) (lf 3211553)))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 8191264189316566958122) (lf 6198790635083801870468)) (node (lf 2751766537) (lf 7822194198753371848744) (lf 2751766537) (lf 2751766537)) (node (lf 981897982156300482) (lf 8265105215404137693238) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 129207851638955) (lf 1130514567882424352) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403111059) (lf 981886982408585274) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 8855401018067335692328) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 8043744298613848326220) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056437) (lf 134703462809670) (lf 2056437) (lf 2056437))) (node (node (lf 50031738724379) (lf 7895981166252251250712) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120623129) (lf 8265096202707324796972) (lf 8120623129) (lf 8120623129)) (node (lf 1794139) (lf 8634103164865969160278) (lf 1794139) (lf 1794139)) (node (lf 17248952545) (lf 7453232280287582666764) (lf 17248952545) (lf 17248952545))) (node (node (lf 11476967587) (lf 9371954879332323426328) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9150503893848021368884) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 1130491476527284232) (lf 17248821471) (lf 17248821471)) (node (lf 3309867) (lf 8781559990880253329434) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 909815092638990368) (lf 1597573)) (node (lf 99517145063557) (lf 8412471988117571960860) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687948871) (lf 8634058110177997701172) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 1130496974353940492) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918820095555379332) (lf 3506559) (lf 7453376422963449479230) (lf 918820095555379332)) (node (lf 90067113590792198824411146) (lf 9371756729744811786280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 9150620988537844842550) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 1130514568285077542) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848893111255172) (lf 1053962166686400519) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 3288702993) (lf 8634112146776456478760) (lf 3288702993) (lf 3288702993)) (node (lf 122610110881943) (lf 8855491109851092566092) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7453160220494521352200) (lf 7986667575) (lf 7986667575))) (node (node (lf 156132597514252) (lf 9150395792063801491480) (lf 156132597514252) (lf 156132597514252)) (node (lf 9224227824150619963546) (lf 8412724198492798189612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 9371972930014716657754) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7010456384819777716246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122437) (lf 3539285) (lf 909817291662245924) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 9150395794262824747036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13356277897) (lf 9150620987438333214772) (lf 13356277897) (lf 13356277897)) (node (lf 131407143297191) (lf 1130500273559961622) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 819747500218302504) (lf 999917871512141912) (lf 1433745)) (node (lf 1053944578930204834) (lf 8486340035802906968104) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1974479) (lf 9371909862027747311674) (lf 1974479) (lf 1974479)) (node (lf 140203907735727) (lf 1103489672657010736) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 819738705199775878) (lf 6198808653873847435288) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1080961229026328720) (lf 8633886968994110799916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348761) (lf 8412724220483030745172) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056381) (lf 7453232278088559411208) (lf 2056381) (lf 2056381))) (node (node (lf 4228128799) (lf 9150422813661565763608) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 9150666019036560490540) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658228184424664121374) (lf 9371981940512506298464) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 7453277321781414592534) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8191327237512327004198) (lf 1122313)) (node (lf 8486322024707362447494) (lf 8634103132980131954716) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99739700883462732043010058) (lf 7896125297933001785398) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040680) (lf 1103492969715548186) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1187981) (lf 1035926879402246196) (lf 1187981) (lf 1187981)) (node (lf 97318390243469) (lf 8265096200508301541416) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 8855473085556978401338) (lf 6107619411) (lf 6107619411)) (node (lf 7584210993) (lf 138001460822078) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805780631) (lf 8264898033328603856920) (lf 10805780631) (lf 10805780631)) (node (lf 105015642742935) (lf 9371783753541599313964) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043033) (lf 9372062998708729348180) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358756543) (lf 8781559980984648679432) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863938201) (lf 8855401009271242670104) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 8264979113515059462196) (lf 5033730115) (lf 5033730115)) (node (lf 1144037465621446862) (lf 9150639029324633423974) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195173) (lf 7969714100451206758426) (lf 3195173) (lf 3195173)))) (node (node (node (lf 614411) (lf 3506547) (lf 972870984980430890) (lf 614411)) (node (lf 57727649128457) (lf 8412490009113151242280) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053962173398212802) (lf 8412697182392592056374) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1126029114627145898) (lf 1130534359092019232) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 12147957907) (lf 1144016568994218042) (lf 12147957907) (lf 12147957907)) (node (lf 4228243495) (lf 8412697174696010661928) (lf 4228243495) (lf 4228243495)) (node (lf 14564368595) (lf 8855401037858544992332) (lf 14564368595) (lf 14564368595)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 85232590831888008332066826) (lf 8486276976612030644248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120606761) (lf 9150539918246993887276) (lf 8120606761) (lf 8120606761)) (node (lf 1558297154224209946) (lf 8855473100950141190230) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 7969786150348663422988) (lf 3195139) (lf 3195139))) (node (node (lf 15235113123) (lf 9150611964845915668504) (lf 15235113123) (lf 15235113123)) (node (lf 14295802051) (lf 8412670159695316156468) (lf 14295802051) (lf 14295802051)) (node (lf 17248821409) (lf 1130500272620437512) (lf 17248821409) (lf 17248821409)) (node (lf 3309873) (lf 7453232291282698944544) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 8191147090228696973344) (lf 155653)) (node (lf 88255274378863047984037892) (lf 8855491081263790243864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295867589) (lf 8043744285419708792884) (lf 14295867589) (lf 14295867589)) (node (lf 15772459235) (lf 1103500665089097736) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 7453376415266868084784) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 6715425583125804515368) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980293) (lf 9371927874227233570870) (lf 13758980293) (lf 13758980293)) (node (lf 876589) (lf 1130512369127571492) (lf 876589) (lf 876589))) (node (node (lf 10537345157) (lf 1035944471588290644) (lf 10537345157) (lf 10537345157)) (node (lf 12819243183) (lf 9371927866530652176424) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 8412724216084984234060) (lf 1761367) (lf 1761367)) (node (lf 2007253) (lf 138003205652568) (lf 2007253) (lf 2007253))) (node (node (lf 120409073885339) (lf 6715425574329711493144) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120508441) (lf 8634040091381441675308) (lf 8120508441) (lf 8120508441)) (node (lf 120410684874907) (lf 9150666042126304673878) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 855760901994168332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3211591) (lf 7453232293481722200100) (lf 1597587)) (node (lf 125905692565637) (lf 8633850931400998748188) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 8634085131775761973300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 1103492968776024076) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 139271) (lf 981868290710913048) (lf 8781560010671462629438) (lf 139271)) (node (lf 102816082665643) (lf 8043600163634562908200) (lf 102816082665643) (lf 102816082665643)) (node (lf 1958095) (lf 9150666024534118629430) (lf 1958095) (lf 1958095)) (node (lf 110621361578709332567638062) (lf 1130500274902138922) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 9150638995239772962856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917878962176198) (lf 9372062994310682837068) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140754200461528) (lf 7453178234893030866952) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 14832345243) (lf 7896026202248525037592) (lf 14832345243) (lf 14832345243)) (node (lf 12685107357) (lf 8486529189186280128556) (lf 12685107357) (lf 12685107357)) (node (lf 8265136760400524181660) (lf 9150639022727563657306) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211535) (lf 7453205264187376533526) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1351813) (lf 3359067) (lf 792724800862027814) (lf 1351813)) (node (lf 100616656707747) (lf 9371765730346996776988) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613961) (lf 9372026952319524274228) (lf 1613961) (lf 1613961)) (node (lf 1071983720075411622) (lf 1130522263792844822) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 113261375783046) (lf 918828891043889196) (lf 113261375783046) (lf 113261375783046)) (node (lf 3288703019) (lf 7822338313941447966760) (lf 3288703019) (lf 3288703019)) (node (lf 16175079629) (lf 9150566947541339553850) (lf 16175079629) (lf 16175079629)) (node (lf 140203773485231) (lf 1130522265537675312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 7895909108658213191704) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 7896026213243641315372) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769369) (lf 8486529211176512684116) (lf 66526963769369) (lf 66526963769369)) (node (lf 1810621) (lf 792708308187611144) (lf 1810621) (lf 1810621))) (node (node (lf 4228112407) (lf 9150503878454858579992) (lf 4228112407) (lf 4228112407)) (node (lf 139650796044470) (lf 7896026217641687826484) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862875) (lf 9372063005305799114848) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375389) (lf 8191210135125922136086) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061028098481635332) (lf 3178857) (lf 792726999885283370) (lf 9740061028098481635332)) (node (lf 3288670247) (lf 8855491083462813499420) (lf 3288670247) (lf 3288670247)) (node (lf 120410416455883) (lf 9150503894947532996662) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960491) (lf 1130494776672829472) (lf 7449960491) (lf 7449960491))) (node (node (lf 1319057) (lf 954863185621057590) (lf 1319057) (lf 1319057)) (node (lf 846773498580123788) (lf 9150539916047970631720) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698602707) (lf 9150666026733141884986) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 134703328591940) (lf 16175194289) (lf 16175194289))) (node (node (lf 119307280507017) (lf 9150341748868272947224) (lf 119307280507017) (lf 119307280507017)) (node (lf 104465886920854) (lf 8412634126500250615852) (lf 104465886920854) (lf 104465886920854)) (node (lf 14564368537) (lf 9150566962934502342742) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099197104318) (lf 6493947545257412608012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 123156108116112) (lf 9150566928849641881624) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235326147) (lf 7822338320538517733428) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 9372026982006338224234) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260711) (lf 7969786158045244817434) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 855771897110446112) (lf 286739)) (node (lf 125905424130211) (lf 9372026936926361485336) (lf 125905424130211) (lf 125905424130211)) (node (lf 14295801989) (lf 8634040095779488186420) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 137997836943368) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3219847) (lf 8781560002974881234992) (lf 112710479126669)) (node (lf 92919873962120) (lf 8043591156435308150824) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832738445) (lf 8486529194683838267446) (lf 14832738445) (lf 14832738445)) (node (lf 827469) (lf 1130534359360454692) (lf 827469) (lf 827469))) (node (node (lf 14295441541) (lf 981902375571374166) (lf 14295441541) (lf 14295441541)) (node (lf 16040452267) (lf 8855446054063609479208) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 8634103159368411021388) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 1130534363252768862) (lf 8121147479) (lf 8121147479))) (node (node (lf 119859250954395) (lf 7896017195049270280216) (lf 119859250954395) (lf 119859250954395)) (node (lf 1414164371814629402) (lf 8265123224305089069100) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224362949183415074970) (lf 8486511200076538052698) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 8191264172823892541452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3342663) (lf 792723701350400036) (lf 872488965)) (node (lf 8412490009117514285188) (lf 6715425576528734748700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430101703) (lf 8486529193584326639668) (lf 14430101703) (lf 14430101703)) (node (lf 61029942616103) (lf 137998105378828) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253963) (lf 1080947480969019399) (lf 7969903275824812474438) (lf 253963)) (node (lf 129205167038635) (lf 8633895973994342301736) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 8486421110491804434490) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735787) (lf 1103492970789290026) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517546404981246148614) (lf 1144040758250029158) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318390276241) (lf 9372062974519473537064) (lf 97318390276241) (lf 97318390276241)) (node (lf 999917878962077846) (lf 8486466160781729382484) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140754200461528) (lf 7969714090555602108424) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 103914654638221) (lf 8486322012608304431128) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 9371972904725949218860) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 9372063002007264231514) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 7453223278585886048278) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3539291) (lf 7453376409769309945894) (lf 188423)) (node (lf 127005875314855) (lf 8633995046589074866204) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8412553067204515938358) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 1130493676758532122) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 3288473613) (lf 3288473613)) (node (lf 3288703013) (lf 8412634124301227360296) (lf 3288703013) (lf 3288703013)) (node (lf 1843345) (lf 9371954898024021098554) (lf 1843345) (lf 1843345)) (node (lf 9372026984762366017710) (lf 1130511271360757822) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910025) (lf 9150287705672744402968) (lf 1677910025) (lf 1677910025)) (node (lf 12685058213) (lf 8855256905078282829868) (lf 12685058213) (lf 12685058213)) (node (lf 136903762043093) (lf 8634112170965712289876) (lf 136903762043093) (lf 136903762043093)) (node (lf 69826438225983) (lf 855758702970912776) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214830105) (lf 8486457120597125791768) (lf 2214830105) (lf 2214830105)) (node (lf 516145) (lf 8486322028001467220020) (lf 516145) (lf 516145)) (node (lf 122610245099727) (lf 8855491123045232099428) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490077) (lf 909809595080851478) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10268844169) (lf 3285391) (lf 7453367404769078444074) (lf 10268844169)) (node (lf 57727112241161) (lf 6641602578033813061672) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509461699) (lf 8634031089679745056822) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962059) (lf 1103490771094913056) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1237139) (lf 1053942377423388726) (lf 1237139) (lf 1237139)) (node (lf 3288719403) (lf 8412679160297501147176) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 8486457149184428113996) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 1103500669249847366) (lf 974899) (lf 974899))) (node (node (lf 972865490711134344) (lf 6862963498122637312024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 450601) (lf 9150503889449974857772) (lf 450601) (lf 450601)) (node (lf 136904298930329) (lf 8855446079352376918102) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249067233) (lf 8191075021639542636556) (lf 17249067233) (lf 17249067233))) (node (node (lf 2885984291) (lf 8634085116382599184408) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8486421107193269551156) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 1130485978969063432) (lf 15101321437) (lf 15101321437)) (node (lf 3195179) (lf 7969903251635556663322) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 7453376406470775062560) (lf 1106053)) (node (lf 99517413531813) (lf 6715371533333206204444) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 8265123228703135580212) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 1130491476795719692) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552835717) (lf 3408255) (lf 999895881279586352) (lf 112711552835717)) (node (lf 58827831877675) (lf 8633886966795087544360) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 9371972910223507357750) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 1130511269750145062) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670941) (lf 1117010364392734806) (lf 14295670941) (lf 14295670941)) (node (lf 8781505959783715651750) (lf 8855464068462118993960) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215052822) (lf 8634112166567665778764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800631) (lf 7969624018563054534664) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 8486313005409049673752) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844155546) (lf 8855419034664868462636) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 8634103167064992415834) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 972854492306014220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 855774096133701668) (lf 4630618117)) (node (lf 1368103) (lf 8412526031313100505116) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9371972909123995729972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 1130493676490096662) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 819740903148535836) (lf 972888577166475338) (lf 647215)) (node (lf 837765199746654370) (lf 7822257249148155150376) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15101190349) (lf 8412670162993851039802) (lf 15101190349) (lf 15101190349)) (node (lf 132507192058063) (lf 138000118644778) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118207768879251) (lf 1144042957273284714) (lf 118207768879251) (lf 118207768879251)) (node (lf 797232803100295312) (lf 8043591158634331406380) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526426882133) (lf 8265123246295321624660) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 7453223270889304653832) (lf 2056379) (lf 2056379))) (node (node (lf 8117414157133615939724) (lf 9371765728147973521432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341879) (lf 8855491092258906521644) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 9150612004428334268512) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 7969741119849947774998) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3375457) (lf 8191264187117543702566) (lf 1237127)) (node (lf 6715398561535624495238) (lf 8412724189696705167388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979623499) (lf 9150422830154240180278) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227497) (lf 1130507970409906202) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731940489) (lf 963869285364187188) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 9150503887250951602216) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9150611983537613340730) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 1130514569895690302) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 48930482233353) (lf 7527028270378879615000) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309015) (lf 8412553061706957799468) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509721) (lf 9150639019429028773972) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884026638398) (lf 7969903241739952013320) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6509830169) (lf 8043744270026546003992) (lf 6509830169) (lf 6509830169)) (node (lf 175926021586976) (lf 9371765743541136310324) (lf 175926021586976) (lf 175926021586976)) (node (lf 1008928926708973774) (lf 9372026978707803340900) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244321) (lf 6493974574551758274586) (lf 3244321) (lf 3244321)))) (node (node (node (lf 106507) (lf 3359091) (lf 909820590197129258) (lf 106507)) (node (lf 7046766629) (lf 7895981175048344272936) (lf 7046766629) (lf 7046766629)) (node (lf 1053955576194228418) (lf 8486466144289054965814) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1126030764498763978) (lf 1130522264463933472) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 9150548923247225389096) (lf 3154468903) (lf 3154468903)) (node (lf 186922882998354) (lf 8265105227498765598796) (lf 186922882998354) (lf 186922882998354)) (node (lf 2007267) (lf 138001997692998) (lf 2007267) (lf 2007267))) (node (node (lf 32437673615379) (lf 8043555118842196099096) (lf 32437673615379) (lf 32437673615379)) (node (lf 434217) (lf 8412670155297269645356) (lf 434217) (lf 434217)) (node (lf 52232909840411) (lf 8855464093750886432854) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157564758855909600) (lf 7453250294686092181516) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 15235063971) (lf 8486529178191163850776) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 7896161325630509187124) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 1130494775062216712) (lf 15101321377) (lf 15101321377)) (node (lf 3326251) (lf 8191327230915257237530) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8781559994178788212768) (lf 1204359)) (node (lf 125906229469349) (lf 8486258964412544385052) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664488512300269574) (lf 8855419039062914973748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6778560549) (lf 1103478675124649996) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 3539327) (lf 7969885257028256448574) (lf 918828891648401540)) (node (lf 90068884478223274941366282) (lf 6863008542915004121128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9371981917422762115126) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 1130522264866586662) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087519273106) (lf 1053962168632688730) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 7583703085) (lf 8855473075661373751336) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 9150639015030982262860) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929))) (node (node (lf 156132798865420) (lf 9371756720948718764056) (lf 156132798865420) (lf 156132798865420)) (node (lf 1126003273486385306) (lf 8634085127377715462188) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101304989) (lf 8634112174264247173210) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7453178242589612261398) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 8191327236412815376420) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 6863008536317934354460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777863) (lf 8855491096656953032756) (lf 1777863) (lf 1777863)) (node (lf 130857387704518) (lf 1130507970141470742) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1695889) (lf 1008898684568207400) (lf 8781650096957661364312) (lf 1695889)) (node (lf 1053944579064422562) (lf 8633913988392851816488) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079631) (lf 8265123232001670463546) (lf 16175079631) (lf 16175079631)) (node (lf 140203773485287) (lf 1103490772168654896) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 963853893275631750) (lf 6346382606463792283672) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1080961229026295952) (lf 8855247897879028072492) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426882073) (lf 8486511196778003169364) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105589) (lf 747672311913824264) (lf 2105589) (lf 2105589))) (node (node (lf 6375612447) (lf 9371783742546483036184) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866551) (lf 9372062976718496792620) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658228184424395685918) (lf 8855491120846208843872) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 7969786155846221561878) (lf 3195163) (lf 3195163)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 972868785957175334) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 8855464061865049227292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 8043699250522946633782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004648) (lf 1130514567479771162) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10805715081) (lf 1053941277911760948) (lf 10805715081) (lf 10805715081)) (node (lf 103915728511117) (lf 8412670153098246389800) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 9371981919621785370682) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 1130534361105285182) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893321) (lf 8412471985918548705304) (lf 10268893321) (lf 10268893321)) (node (lf 104465886920854) (lf 7822338316140471222316) (lf 104465886920854) (lf 104465886920854)) (node (lf 15101272277) (lf 8412697199984778100822) (lf 15101272277) (lf 15101272277)) (node (lf 140203773386943) (lf 8191327221019652587528) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863938193) (lf 9150548914451132366872) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 8412553066105004310580) (lf 5033746499) (lf 5033746499)) (node (lf 1144036915530088654) (lf 9371999958209550696550) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227941) (lf 7453223280784909303834) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155085) (lf 3539315) (lf 7453340386469849055280) (lf 1155085)) (node (lf 7046766601) (lf 8633850937998068514856) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 8486484158687564480566) (lf 1679437) (lf 1679437)) (node (lf 9224444022773874507946) (lf 1130494776941264932) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14295441555) (lf 954875280248963148) (lf 14295441555) (lf 14295441555)) (node (lf 7449468967) (lf 8486484150990983086120) (lf 7449468967) (lf 7449468967)) (node (lf 14295916741) (lf 9150548943038434689100) (lf 14295916741) (lf 14295916741)) (node (lf 1859795) (lf 138002266128458) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 8633850929201975492632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120606745) (lf 9371900847131911159852) (lf 8120606745) (lf 8120606745)) (node (lf 1558295504352788506) (lf 9150621006130030886998) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3219847) (lf 792710507210866700) (lf 3219847) (lf 3219847))) (node (node (lf 1017906985415508131) (lf 9371972893730832941080) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 15369543875) (lf 8634031088580233429044) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397716005191840) (lf 1130507969201946632) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375413) (lf 7453250305681208459296) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 7453340377673756033056) (lf 286725)) (node (lf 88255274414891845003001860) (lf 9150638986443679940632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 8265105214304626065460) (lf 15369609413) (lf 15369609413)) (node (lf 15369789635) (lf 1130522262853320712) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 7969903263730184568880) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 7527082322370501181480) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758980237) (lf 8412724203990356328502) (lf 13758980237) (lf 13758980237)) (node (lf 925797) (lf 1130514568150859812) (lf 925797) (lf 925797))) (node (node (lf 12147990681) (lf 1053958870097805396) (lf 12147990681) (lf 12147990681)) (node (lf 16040468655) (lf 8412724196293774934056) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 8634085144969901506636) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007221) (lf 1103512765085892696) (lf 2007221) (lf 2007221))) (node (node (lf 120409073868947) (lf 6862999526919656341528) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8855401020266358947884) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 9372026971011221946454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 7453367388276404027404) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3227975) (lf 747687705076613156) (lf 1597603)) (node (lf 125906229436549) (lf 8855211860285916020764) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165251) (lf 8855446060660679245876) (lf 13893165251) (lf 13893165251)) (node (lf 134155788124324) (lf 1130514566540247052) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 253969) (lf 1008889888475185176) (lf 8191327250706466537534) (lf 253969)) (node (lf 129204361732267) (lf 8264961092519480180776) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 9372026953419035902006) (lf 13893198023) (lf 13893198023)) (node (lf 110621361578709332299202606) (lf 1130507971483648042) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832447000599) (lf 1117015861950873696) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524526761) (lf 9371999924124690235432) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191327264458147414166) (lf 8043744303011894837332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17181909236) (lf 7969687068957837836296) (lf 17181909236) (lf 17181909236))) (node (node (lf 10805813389) (lf 8043600154838469885976) (lf 10805813389) (lf 10805813389)) (node (lf 12685058221) (lf 8634103141776224976940) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 9371999951612480929882) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7969714098252183502870) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1613957) (lf 3391835) (lf 7453340380972290916390) (lf 1613957)) (node (lf 127004935774371) (lf 8043618171436002656284) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564237449) (lf 9372062981116543303732) (lf 14564237449) (lf 14564237449)) (node (lf 62129454243941) (lf 1130525562327777302) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 981879282806915079) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 7896125290236420390952) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173905) (lf 9371927876426256826426) (lf 15101173905) (lf 15101173905)) (node (lf 140203773452495) (lf 1130525564072607792) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143619768329) (lf 8412417942723020161048) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498008) (lf 8634103163766457532500) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1153058959936684220) (lf 7453340364479616499720) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 6375596055) (lf 7896161310237346398232) (lf 6375596055) (lf 6375596055)) (node (lf 139650796044462) (lf 8043600170231632674868) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025162959) (lf 8855473108646722584676) (lf 123710025162959) (lf 123710025162959)) (node (lf 3391773) (lf 855766399552307222) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061028098951421958) (lf 3342697) (lf 8781442906086034505770) (lf 9740061028098951421958)) (node (lf 26940786663433) (lf 9150638988642703196188) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 7896161326730020814902) (lf 120410282221763) (lf 120410282221763)) (node (lf 7181262891) (lf 1130496975696117792) (lf 7181262891) (lf 7181262891))) (node (node (lf 1450129) (lf 963870384875814966) (lf 1450129) (lf 1450129)) (node (lf 846771849111306380) (lf 9371900844932887904296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134467) (lf 9372026955618059157562) (lf 14430134467) (lf 14430134467)) (node (lf 17248952497) (lf 138001863475268) (lf 17248952497) (lf 17248952497))) (node (node (lf 10805780617) (lf 9371702677753190219800) (lf 10805780617) (lf 10805780617)) (node (lf 450613) (lf 8486421102795223040044) (lf 450613) (lf 450613)) (node (lf 136903762026649) (lf 9371927891819419615318) (lf 136903762026649) (lf 136903762026649)) (node (lf 1148555359906676926) (lf 7453178237092054122508) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123156108083344) (lf 9371927857734559154200) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 7896125296833490157620) (lf 13624729795) (lf 13624729795)) (node (lf 193520556818464) (lf 9372063010803357253738) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309863) (lf 7453340374375221149722) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 8781505950983259668512) (lf 548883)) (node (lf 99517413499043) (lf 9372062965723380514840) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 8855401024664405458996) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 1103512759717183496) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3416479) (lf 8191327243009885143088) (lf 112711552868493)) (node (lf 96768366002312) (lf 8264952085320225423400) (lf 96768366002312) (lf 96768366002312)) (node (lf 990904631520952460) (lf 8634103147273783115830) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 827437) (lf 1130496976098770982) (lf 827437) (lf 827437))) (node (node (lf 14295670937) (lf 1008923973335646294) (lf 14295670937) (lf 14295670937)) (node (lf 12819226791) (lf 9150593959243499175976) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151174) (lf 8855464088253328293964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 134706147213416) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983818403986) (lf 8043591147639215128600) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1414164371814563866) (lf 8412697176895033917484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956382669815962) (lf 8855446081551400173658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 909804097522712588) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 8781442902787499622436) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 7822230220953321111580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 8634103146174271488052) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 1130534357749841932) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253959) (lf 1116976279532273688) (lf 999907975907491910) (lf 253959)) (node (lf 102816082649251) (lf 8855256902879259574312) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714439) (lf 8633995063081749282874) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090831) (lf 1130514568553513002) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279848181766) (lf 1144040757645852683) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833321) (lf 6715425585324827770924) (lf 132503030833321) (lf 132503030833321)) (node (lf 999917328870719638) (lf 8634040113371674230868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 8191075019440519381000) (lf 2089211) (lf 2089211))) (node (node (lf 121506840682637) (lf 8633895965198249279512) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341815) (lf 8634112148975479734316) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701911) (lf 8486529217773582450784) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 7969732112650693017622) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3277151) (lf 7969885243834116915238) (lf 319495)) (node (lf 100617059360931) (lf 8855355975473992138780) (lf 100617059360931) (lf 100617059360931)) (node (lf 50033081294923) (lf 8486340043499488362550) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243881) (lf 1130494776270176282) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214731785) (lf 1144008872412823596) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 8486421100596199784488) (lf 97318390292645) (lf 97318390292645)) (node (lf 1974417) (lf 8486529196882861523002) (lf 1974417) (lf 1974417)) (node (lf 8855513644349823500462) (lf 1103490773108179006) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 48929945346057) (lf 6346436649659320827928) (lf 48929945346057) (lf 48929945346057)) (node (lf 134153036538020) (lf 9150404810258172526636) (lf 134153036538020) (lf 134153036538020)) (node (lf 119311441764505) (lf 8855473099850629562452) (lf 119311441764505) (lf 119311441764505)) (node (lf 1720444884563640414) (lf 7453367386077380771848) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 53328528777241) (lf 8634031073187070640152) (lf 53328528777241) (lf 53328528777241)) (node (lf 516129) (lf 8633895980591412068404) (lf 516129) (lf 516129)) (node (lf 140202699612375) (lf 9150639028225121796196) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522845) (lf 8781559988681230073878) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11342585993) (lf 3309935) (lf 7453376411968333201450) (lf 11342585993)) (node (lf 3288670245) (lf 6715389554328785485864) (lf 3288670245) (lf 3288670245)) (node (lf 129207314800843) (lf 9150539923744552026166) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 1130512368859136032) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269907) (lf 1116992772206690358) (lf 1269907) (lf 1269907)) (node (lf 3288719399) (lf 8486466136592473571368) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 8634031101774372962380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 1130522267014070342) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 7527046284777389129752) (lf 1269787) (lf 1269787)) (node (lf 450585) (lf 9371864818334892130348) (lf 450585) (lf 450585)) (node (lf 16711884953) (lf 9150593984532266614870) (lf 16711884953) (lf 16711884953)) (node (lf 17249018097) (lf 7453223273088327909388) (lf 17249018097) (lf 17249018097))) (node (node (lf 2886000675) (lf 8855446045267516456984) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 8633995059783214399540) (lf 15235375299) (lf 15235375299)) (node (lf 15101321433) (lf 1130488177992351752) (lf 15101321433) (lf 15101321433)) (node (lf 3244331) (lf 8191264180520473935898) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 7969903254934091546656) (lf 1204357)) (node (lf 95119098552453) (lf 7527028272577902870556) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 8412697181293080428596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1130493675819008012) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3441023) (lf 7453367415764194721854) (lf 112711552966797)) (node (lf 58827831894059) (lf 8855247895680004816936) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8634112154473037873206) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 1130512369261789222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295670917) (lf 1144031962157006934) (lf 14295670917) (lf 14295670917)) (node (lf 1450033) (lf 9150611973642008690728) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 8855473095452583051340) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 5903633718300100444168) (lf 7986798679) (lf 7986798679))) (node (node (lf 156132798865434) (lf 8633886957998994522136) (lf 156132798865434) (lf 156132798865434)) (node (lf 1126004373065261226) (lf 9150566939844758159404) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853149) (lf 8855464095949909688410) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 5903651740395191353366) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 7969903257133114802212) (lf 4630814725)) (node (lf 56628540153895) (lf 8633886960198017777692) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630405) (lf 8634112153373526245428) (lf 1630405) (lf 1630405)) (node (lf 131407143526567) (lf 1130494776001740822) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 963856091224653852) (lf 8781623067663315697738) (lf 81605370723245044590002182)) (node (lf 1053937981860438178) (lf 8043618178033072422952) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16174932173) (lf 9150539925943575281722) (lf 16174932173) (lf 16174932173)) (node (lf 132507192058031) (lf 1130534359763107882) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782161559) (lf 1117024658043895920) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328744) (lf 8412526040109193527340) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 48934106603545) (lf 8412697198885266473044) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105595) (lf 738665112659066888) (lf 2105595) (lf 2105595))) (node (node (lf 2214846491) (lf 8043618169236979400728) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705591) (lf 9150638997438796218412) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 9371972933313251541088) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 7453250300183650320406) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3408225) (lf 909818391173873702) (lf 1368199)) (node (lf 8486285992611741450374) (lf 8634085118581622439964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979639883) (lf 9371783759039157452854) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500738601) (lf 1130511268944838682) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715085) (lf 981883683873701940) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059277) (lf 9371864816135868874792) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839167571) (lf 9371972912422530613306) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1130522266477199422) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 7822176175558769311768) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 8633913990591875072044) (lf 3691307031) (lf 3691307031)) (node (lf 16711885015) (lf 9150666041026793046100) (lf 16711885015) (lf 16711885015)) (node (lf 141304358887647) (lf 8191264170624869285896) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 87046200935750735069642768) (lf 8265105198911463276568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 7822257255745224917044) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479638) (lf 9372063007504822370404) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277089) (lf 7010483408616565243930) (lf 3277089) (lf 3277089)))) (node (node (node (lf 221195) (lf 3391859) (lf 8781559999676346351658) (lf 221195)) (node (lf 3288670217) (lf 8043555127638289121320) (lf 3288670217) (lf 3288670217)) (node (lf 1053962173398221003) (lf 8634040096878999814198) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1126030764498763946) (lf 1130525562998865952) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 14161240211) (lf 1053944576446644282) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 9371909852132142661672) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647172) (lf 8412679180088710447180) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 8264916047727113371672) (lf 50031738740763) (lf 50031738740763)) (node (lf 434201) (lf 8634031084182186917932) (lf 434201) (lf 434201)) (node (lf 1558297154224275530) (lf 9150611998930776129622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162371) (lf 765688909446594572) (lf 3162371) (lf 3162371))) (node (node (lf 11476983971) (lf 8634103130781108699160) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512599404548) (lf 8043735278220454035508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101304993) (lf 1130496974085505032) (lf 15101304993) (lf 15101304993)) (node (lf 3178801) (lf 7453223284083444187168) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8191327234213792120864) (lf 1335431)) (node (lf 125905424130181) (lf 8855193845887406506012) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736546106338197510) (lf 9150566944242804670516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909316706469) (lf 1130500272888872972) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918828892453732493) (lf 810731504870522904) (lf 8191246185913173721150) (lf 918828892453732493)) (node (lf 90068884532267570048622602) (lf 7527091329569755938856) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695947) (lf 8855491097756464660534) (lf 1695947) (lf 1695947)) (node (lf 69826438291535) (lf 1130525563401519142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087250788484) (lf 1117012563415990362) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 62125695672337) (lf 9150620980841263448104) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631495) (lf 9371999943915899535436) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147497) (lf 8191029983444245594120) (lf 8121147497) (lf 8121147497))) (node (node (lf 10805813403) (lf 6863008534118911098904) (lf 10805813403) (lf 10805813403)) (node (lf 1126004372998013082) (lf 8855446056262632734764) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 8855473103149164445786) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 7969687076654419230742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3424599) (lf 972867686445547556) (lf 1155205)) (node (lf 88859811120685952419553286) (lf 8043600157037493141532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630345) (lf 9150639001836842729524) (lf 1630345) (lf 1630345)) (node (lf 130857387704486) (lf 1130512368188047382) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1433735) (lf 1035920280117379083) (lf 1071975465952804952) (lf 1433735)) (node (lf 1417261) (lf 8855274917277769089064) (lf 1417261) (lf 1417261)) (node (lf 1843405) (lf 8412697184591615311930) (lf 1843405) (lf 1843405)) (node (lf 131407411994831) (lf 1130512369932877872) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7896026202252887867526) (lf 6641530511643681980440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961228892078224) (lf 9150395803058917769260) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526963769429) (lf 8634085149367948017748) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 7453250292487068925960) (lf 2105565) (lf 2105565))) (node (node (lf 2080595991) (lf 7822338305145354944536) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866543) (lf 6863008549512073887796) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658223678075989245982) (lf 9150639026026098540640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244315) (lf 7305766419586253045782) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79790579942186610048679940) (lf 3539297) (lf 999890383721447462) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 9150611967044938924060) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918090) (lf 8412634131997808754742) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196226605860044840) (lf 1130525562596212762) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11879456905) (lf 1116991672695062580) (lf 11879456905) (lf 11879456905)) (node (lf 103915460010125) (lf 8486457129393218813992) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698586323) (lf 8855491099955487916090) (lf 14698586323) (lf 14698586323)) (node (lf 7584161841) (lf 1130514570298343492) (lf 7584161841) (lf 7584161841))) (node (node (lf 14563877015) (lf 8486258962213521129496) (lf 14563877015) (lf 14563877015)) (node (lf 12752183462) (lf 7896125292435443646508) (lf 12752183462) (lf 12752183462)) (node (lf 136904298930389) (lf 8486484176279750525014) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153061709118554334) (lf 972852293282758664) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 88521156264080) (lf 9371909843336049639448) (lf 88521156264080) (lf 88521156264080)) (node (lf 13356277955) (lf 8633913994989921583156) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 9150666050922397696102) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7453232287984164061210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 24740152582149) (lf 3252619) (lf 7969849220534656024624) (lf 24740152582149)) (node (lf 97318121824421) (lf 8855211866882985787432) (lf 97318121824421) (lf 97318121824421)) (node (lf 5167996997) (lf 8634058111277509328950) (lf 5167996997) (lf 5167996997)) (node (lf 925803) (lf 1130496975964553252) (lf 925803) (lf 925803))) (node (node (lf 12147990675) (lf 1144026464598868044) (lf 12147990675) (lf 12147990675)) (node (lf 7449600047) (lf 8634058103580927934504) (lf 7449600047) (lf 7449600047)) (node (lf 14832836821) (lf 8634058123372137234508) (lf 14832836821) (lf 14832836821)) (node (lf 137455329886418) (lf 1130534361910591562) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 85232590957989897410068490) (lf 8855211858086892765208) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 335897) (lf 8043744281021662281772) (lf 335897) (lf 335897)) (node (lf 122610379350171) (lf 9371981935014948159574) (lf 122610379350171) (lf 122610379350171)) (node (lf 3252619) (lf 8781442889593360089100) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 8634112137980363456536) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 8855392017465150701620) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1130512367248523272) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7969759139746015428640) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 7969849211738563002400) (lf 548869)) (node (lf 95119098552483) (lf 9371999915328597213208) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758931077) (lf 8412679166894570913844) (lf 13758931077) (lf 13758931077)) (node (lf 15369789603) (lf 1130525561388253192) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017453136398098442) (lf 3506553) (lf 8191264192615101841456) (lf 81000834017453136398098442)) (node (lf 96768366002340) (lf 7822230227550390878248) (lf 96768366002340) (lf 96768366002340)) (node (lf 112713566560397) (lf 8634085132875273601078) (lf 112713566560397) (lf 112713566560397)) (node (lf 925773) (lf 1130522264732368932) (lf 925773) (lf 925773))) (node (node (lf 14295474329) (lf 1117009264881107028) (lf 14295474329) (lf 14295474329)) (node (lf 11745452199) (lf 8486511172588747358248) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 9150593979034708475980) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 1130534362850115672) (lf 8523817079) (lf 8523817079))) (node (node (lf 102265051635858) (lf 7527082313574408159256) (lf 102265051635858) (lf 102265051635858)) (node (lf 34638576050203) (lf 9150548925446248644652) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 9372062999808240975958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 7453376395475658784780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 873787397950718084) (lf 3260743) (lf 7453250307880231714852) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 9150359765465805717532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036163) (lf 9150593965840568942644) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 1035911484024225799) (lf 972881980096708670) (lf 385041)) (node (lf 102815948431523) (lf 8412535045109425029160) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 9372062982216054931510) (lf 14966972619) (lf 14966972619)) (node (lf 110621361574202983892762670) (lf 1130511270018580522) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84022336846697872777953286) (lf 1144037459715145824) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849709) (lf 9150666016837537234984) (lf 132503030849709) (lf 132503030849709)) (node (lf 999917878962176150) (lf 8265105231896812109908) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140754200461528) (lf 7010483398720960593928) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12684894365) (lf 8264961083723387158552) (lf 12684894365) (lf 12684894365)) (node (lf 12685058205) (lf 8855464070661142249516) (lf 12685058205) (lf 12685058205)) (node (lf 53332690034775) (lf 9150666044325327929434) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 8191075027137100775446) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 7969849215037097885734) (lf 13221798021)) (node (lf 100617059377319) (lf 9371783744745506291740) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777801) (lf 7527109351664846848054) (lf 1777801) (lf 1777801)) (node (lf 66527500755045) (lf 1130534358420930582) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 1008900883591462956) (lf 1140957193) (lf 1140957193)) (node (lf 3020251149) (lf 8043699242826365239336) (lf 3020251149) (lf 3020251149)) (node (lf 16174915729) (lf 8634085135074296856634) (lf 16174915729) (lf 16174915729)) (node (lf 140203773452463) (lf 138000521297968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214797335) (lf 8633778871607937433624) (lf 2214797335) (lf 2214797335)) (node (lf 3557187621) (lf 8412535047308448284716) (lf 3557187621) (lf 3557187621)) (node (lf 123709622509781) (lf 8855464092651374805076) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089087) (lf 7969849198544423469064) (lf 2089087) (lf 2089087))) (node (node (lf 6375858207) (lf 8265096191712208519192) (lf 6375858207) (lf 6375858207)) (node (lf 139650796011694) (lf 8264961099116549947444) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202833862871) (lf 9150621013826612281444) (lf 140202833862871) (lf 140202833862871)) (node (lf 3440925) (lf 7453367393773962166294) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11342520453) (lf 3457387) (lf 7453340383171314171946) (lf 11342520453)) (node (lf 2751782921) (lf 9150666010240467468316) (lf 2751782921) (lf 2751782921)) (node (lf 129206375243971) (lf 8265096208204882935862) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 1130500274231050272) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 8043744278822639026216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134419) (lf 9372062984415078187066) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541424) (lf 1130534361507938372) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14563942553) (lf 6641602569237720039448) (lf 14563942553) (lf 14563942553)) (node (lf 3691421721) (lf 8633995055385167888428) (lf 3691421721) (lf 3691421721)) (node (lf 16711950553) (lf 8412724221582542372950) (lf 16711950553) (lf 16711950553)) (node (lf 17249067257) (lf 7453205258689818394636) (lf 17249067257) (lf 17249067257))) (node (node (lf 1335331) (lf 8412724187497681911832) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 8265060178308352278580) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 9372063014101892137072) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326247) (lf 7969849208440028119066) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 7453367399271520305184) (lf 548899)) (node (lf 125905692565667) (lf 6346436651858344083484) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 9150548929844295155764) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442819) (lf 1130534357481406472) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293049477) (lf 3359103) (lf 972874283515314224) (lf 95118293049477)) (node (lf 96768365985928) (lf 8412526037910170271784) (lf 96768365985928) (lf 96768365985928)) (node (lf 1695823) (lf 8855464076158700388406) (lf 1695823) (lf 1695823)) (node (lf 630829) (lf 1130500274633703462) (lf 630829) (lf 630829))) (node (node (lf 12147990661) (lf 1035945571099918422) (lf 12147990661) (lf 12147990661)) (node (lf 16040452263) (lf 8486529186987256873000) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 9150611993433217990732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 138004682096744) (lf 8523800679) (lf 8523800679))) (node (node (lf 119859250946194) (lf 8264952076524132401176) (lf 119859250946194) (lf 119859250946194)) (node (lf 1414162721943142426) (lf 8486484153190006341676) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 9150593986731289870426) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 8781559983183671934988) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 7453340379872779288612) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 8043591149838238384156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 8855464075059188760628) (lf 15503909063) (lf 15503909063)) (node (lf 61029808136231) (lf 1130488178931875862) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 1143997877296545816) (lf 8781650087062056714310) (lf 385055)) (node (lf 129205167055019) (lf 9150404808059149271080) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 8855355991966666555450) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 1130522265135022122) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546408279781031942) (lf 1080992560946429959) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 8855401042256591503444) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 720650714149552136) (lf 2056427) (lf 2056427))) (node (node (lf 12684861581) (lf 8855256894083166552088) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 8855473077860397006892) (lf 4228341791) (lf 4228341791)) (node (lf 52232909938767) (lf 8634103170363527299168) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3318163) (lf 8191246172719034187814) (lf 581639)) (node (lf 127005875298467) (lf 9150503880653881835548) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829174317131) (lf 8633913996089433210934) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500754985) (lf 1130496975293464602) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288473609) (lf 819754097288069172) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511147) (lf 8633995053186144632872) (lf 103915728511147) (lf 103915728511147)) (node (lf 16175079569) (lf 8634103149472806371386) (lf 16175079569) (lf 16175079569)) (node (lf 9372026984762365821102) (lf 1130512370872401982) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5972893719) (lf 6641584554839210524696) (lf 5972893719) (lf 5972893719)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 9150621005030519259220) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884563640382) (lf 7453376393276635529224) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214830097) (lf 8855392002071987912728) (lf 2214830097) (lf 2214830097)) (node (lf 4228259873) (lf 8855256909476329340980) (lf 4228259873) (lf 4228259873)) (node (lf 140202699612367) (lf 9371999957110039068772) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 8191327228716233981974) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11342651529) (lf 3342703) (lf 7969903260431649685546) (lf 11342651529)) (node (lf 26940786647049) (lf 7527046293573482151976) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8043744286519220420662) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 1103492970118201376) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1728659) (lf 1144014369970962486) (lf 1728659) (lf 1728659)) (node (lf 4228259887) (lf 8634040089182418419752) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 9150539935839179931724) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 1130525565549002822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 50029725442067) (lf 7822194189957278826520) (lf 50029725442067) (lf 50029725442067)) (node (lf 991287) (lf 7896161321232462676012) (lf 991287) (lf 991287)) (node (lf 9150593986187843240088) (lf 8486529212276024311894) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018081) (lf 738667311682322444) (lf 17249018081) (lf 17249018081))) (node (node (lf 11208532131) (lf 9150593950447406153752) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 8855355988668131672116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1103469878763061256) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260715) (lf 909811794104107034) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 8191264183819008819232) (lf 1335429)) (node (lf 125905692598437) (lf 8264898035527627112476) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 8486484157588052852788) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 1130494775330652172) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907479523460) (lf 3473791) (lf 7969876249829001691198) (lf 774704907479523460)) (node (lf 58827831861283) (lf 9150395800859894513704) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 8855473083357955145782) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 1103492970520854566) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 810733705035399300) (lf 1035947770123173978) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3288703017) (lf 9371972902526925963304) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881991) (lf 9150621000632472748108) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 7010438362724686807048) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635340) (lf 8855247886883911794712) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1126004373065261210) (lf 9371927868729675431980) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15101305045) (lf 9150612001129799385178) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 6493947550754970746902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 8191264186018032074788) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 8855247889082935050268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564253893) (lf 8855473082258443518004) (lf 14564253893) (lf 14564253893)) (node (lf 127008828350631) (lf 1130496975025029142) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 1116978478555529244) (lf 8781650089261079969866) (lf 1187975)) (node (lf 1053944579064430763) (lf 8412553059507934543912) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1843407) (lf 8043744288718243676218) (lf 1843407) (lf 1843407)) (node (lf 140203907735759) (lf 1130507971886301232) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 118209782145171) (lf 1144050653854679160) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 8486313016404165951532) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769431) (lf 9150566961834990714964) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056413) (lf 6494001586253917896712) (lf 2056413) (lf 2056413))) (node (node (lf 2214846487) (lf 8412553050711841521688) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 9371999926323713490988) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105784551419033653416149022) (lf 9150621011627589025888) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326231) (lf 7969759134248457289750) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3440993) (lf 8781559997477323096102) (lf 1630343)) (node (lf 8486322021408760414342) (lf 8486529180390187106332) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 58829979607107) (lf 7822338321638029361206) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642281) (lf 1130512368456482842) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 1008905281637974068) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 7896161319033439420456) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 8634112156672061128762) (lf 6107603027) (lf 6107603027)) (node (lf 7584211049) (lf 1130525565012131902) (lf 7584211049) (lf 7584211049))) (node (node (lf 5972893705) (lf 7895963151853741735960) (lf 5972893705) (lf 5972893705)) (node (lf 34638307581975) (lf 8855274919476792344620) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384921) (lf 9372026969911710318676) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 909801898499457032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88521223381137) (lf 8412679151501408124952) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 8043618184630142189620) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479630) (lf 8855491124144743727206) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178789) (lf 7453205266386399789082) (lf 3178789) (lf 3178789)))) (node (node (node (lf 352267) (lf 3424627) (lf 8191327239711350259754) (lf 352267)) (node (lf 7046832169) (lf 8264916056523206393896) (lf 7046832169) (lf 7046832169)) (node (lf 1053962173263995074) (lf 9150548930943806783542) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1126030764498567338) (lf 137999447556128) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10537345171) (lf 1116994971229945914) (lf 10537345171) (lf 10537345171)) (node (lf 7449468971) (lf 8265123222106065813544) (lf 7449468971) (lf 7449468971)) (node (lf 186922882998340) (lf 8634040108973627719756) (lf 186922882998340) (lf 186922882998340)) (node (lf 2056419) (lf 1130522267282505802) (lf 2056419) (lf 2056419))) (node (node (lf 85231410240267290920763402) (lf 8412490000317058220056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 991285) (lf 8855392013067104190508) (lf 991285) (lf 991285)) (node (lf 1558297154224275482) (lf 9371972927815693402198) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3187075) (lf 7453277316283856453644) (lf 3187075) (lf 3187075))) (node (node (lf 15235080355) (lf 8855464059666025971736) (lf 15235080355) (lf 15235080355)) (node (lf 13758931139) (lf 8265096207105371308084) (lf 13758931139) (lf 13758931139)) (node (lf 15101272225) (lf 1103478674856214536) (lf 15101272225) (lf 15101272225)) (node (lf 3211569) (lf 7969732118148251156512) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 972865487422292000) (lf 1597575)) (node (lf 99517413499013) (lf 9150341751067296202780) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 9371927873127721943092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 134155788370116) (lf 1130507969470382092) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 918828892453707908) (lf 819738704125280280) (lf 7969903271426765963326) (lf 918828892453707908)) (node (lf 90068884532266470469812234) (lf 7822239234749645635624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695943) (lf 9150639002936354357302) (lf 1695943) (lf 1695943)) (node (lf 110621361578709332567834670) (lf 137999850209318) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087519223940) (lf 1144034161180262490) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 7583703081) (lf 9371981909726180720680) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 9150666036628746534988) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032793) (lf 675614717875765256) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223397517) (lf 7527091320773662916632) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107381) (lf 9150593961442522431532) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 9371981937213971415130) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 8191048005539336503318) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 9371999930721760002100) (lf 14564253833) (lf 14564253833)) (node (lf 127008761233574) (lf 1103492969447112726) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1695879) (lf 1053934680841994280) (lf 1071978764487688286) (lf 1695879)) (node (lf 26941055131685) (lf 9150422822457658785832) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974477) (lf 8486484160886587736122) (lf 1974477) (lf 1974477)) (node (lf 131407411994799) (lf 1130514568956166192) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 963870386017198214) (lf 6715317487938654404632) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3959857203) (lf 6863008545114027376684) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 8855446078252865290324) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105533) (lf 7453277314084833198088) (lf 2105533) (lf 2105533))) (node (node (lf 4228112411) (lf 8412634115505134338072) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833775) (lf 7527091336166825705524) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195735) (lf 9150666047623862812768) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 7453340372176197894166) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9739988966106397196292) (lf 3424615) (lf 8781650069469870669862) (lf 9739988966106397196292)) (node (lf 2751782949) (lf 8634112140179386712092) (lf 2751782949) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 8633995060882726027318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 137999044902938) (lf 1925227) (lf 1925227))) (node (node (lf 1187977) (lf 1144013270459334708) (lf 1187977) (lf 1187977)) (node (lf 846773498580123812) (lf 8634031081983163662376) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916739) (lf 9150639005135377612858) (lf 14295916739) (lf 14295916739)) (node (lf 17248952559) (lf 1130522266879852612) (lf 17248952559) (lf 17248952559))) (node (node (lf 88520954929289) (lf 8633832914803465977880) (lf 88520954929289) (lf 88520954929289)) (node (lf 12752183446) (lf 8043699245025388494892) (lf 12752183446) (lf 12752183446)) (node (lf 123709622493337) (lf 8634058128869695373398) (lf 123709622493337) (lf 123709622493337)) (node (lf 1153061709118554302) (lf 7453160222693544607756) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1008894837687255184) (lf 8265123213309972791320) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13624713411) (lf 8855274923874838855732) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 9372063008604333998182) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 7453250302382673575962) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217805837) (lf 3375481) (lf 8191210149419573297200) (lf 42334217805837)) (node (lf 92919941079177) (lf 9150359772062875484200) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 8855419040162426601526) (lf 42336231399437) (lf 42336231399437)) (node (lf 876645) (lf 1130500274499485732) (lf 876645) (lf 876645))) (node (node (lf 14295474323) (lf 963886877550231636) (lf 14295474323) (lf 14295474323)) (node (lf 11879702699) (lf 8855419032465845207080) (lf 11879702699) (lf 11879702699)) (node (lf 14564368581) (lf 8855419052257054507084) (lf 14564368581) (lf 14564368581)) (node (lf 2040053) (lf 1130525566756962392) (lf 2040053) (lf 2040053))) (node (node (lf 102814874558611) (lf 9150359763266782461976) (lf 102814874558611) (lf 102814874558611)) (node (lf 991273) (lf 8412679162496524402732) (lf 991273) (lf 991273)) (node (lf 121510733439179) (lf 8855491115348650704982) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 7453340366678639755276) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 8855473066865280729112) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 9150539922645040398388) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 1103492968507588616) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 7453277327278972731424) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p42586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc439680c1061a0c248c78ea11d6a3c2c0f685db07860d3c11b87df0ef61fac14c91911cc2464e076818ea3231cd439886f1037a05d47238519026a1c9c4b983811729463e3998731038a07048c6ce471cc2462e078818ea31302d43fa918791121e828c2c03d012d460e398872f092e124c8c0cef5222a3bf28bfc7330e5a02f41e44a758e621cb437c8a8114ea25342d885ab14e629dc2a98526a2fb1ccc39680b9079145ee0f78252a2f31cd43788724a2ef015418681ef04a945d605c83c4a2e31c1c3a790d3a1a61c828b1d1630dee1bc4220861ea2c7458c8b851738f0e39828b8c7350e621cbc37b86f10c3e1c8c20283fb176a2e545b5847708a63bf23c6c7370df21bc43c6516f81b601c23c6c4090a011e1e3998731031d15763c3916b0aba2ea43c691639e0e1c7c787478d8dee14bc8b1863d049629e41c1856912ed15763c38731171a1cb45d583ab22de1d4c447878d106245c429785510aba2dfc5b984d909e545c639a86f10e4d45be3988b8d0e5a2eac39a86f10b622dfc8b6c5510e4d1e1e3988b8d0e5a2eac5cc85ab1e161e1c06085d6a2d71ccc39683c2a2d31ccc8b3c72d22cb0c441e251638e5a2eac1d58ba30e1e1cbc5d286990e9e223c3c688310e622e341c0837712ee2cd4086914116e5455e3b486b10ebd44ce38184030b3a14023c3d1330f0e0f028a6c7030a961c9a8a1c1f70df9424637f85610e451e2e3c58886908701bc1464789839a178a3c3d143175244cc5a983ab173216943c487870a7a150c5b9897722ae041c51090910b9a2e340b8914d0f1a2014421916187161bb42bb509197320eac2d28bab106a223c3c688530bc91e1e5a98787078a0c341c08977119304d41b04787919217342e883bf171a030c2d290910bc621543c387c506ee0e0459a8977020a28848aec171032942460e481d312ee04d42ab806b02d520d638387508ffb22343fe4789906a44cc8a383bf22862ea489991470eb62dfc3858b990a6e23248ae88570f12220c3909091174e12848afc4cd0185424636a86d70d0e1b748488b6309820ce28aecb7f22ba2e6241acb7f22862ea45cc88350f12215c8aec53722ab16942f04835973214dc41a838112ee158c5b984d509e5450e8aa914516fe2e642d2856116e6450c0e9915ca28713542979142a2bb15b44bb5155a28a1bfc89991470eb21c9a8a3c3c5018217628a2c5550e5144ce1d58b990b4a1ccc8a28b4707762eac8a391550f1a223c3a887530dd21c1c3878ba9174645745b991330a5e15644bb81d3228713cc8a185e2a26745145a383bb17560eac2d291550f1a223c3a8870717521bfc3878ba30ea644cc8a3873322b22e9c34a8ba50c121bf427185d7094e19ca8acc6ff22b1457637f84db0a961bf43048ba50d2a2e9c8acc76d0e4545565cc9145168e0ee48a383bb0b4a20c442991550bc607440e99157144225dc5b9813522b1456e1bb8b34a2b304142798b3509a645641bb86ff1751456639986fd22b2175c25585570a5145661d187330b2a060c2c5910d03f219c415a5155973214bc8aa8b730a7a2ea4394c6ff0e5145565cc915522af07440e98a21020e25da8aac853173216942f2514f83e6009a8a3d145168e0eec5d5873307562e642d28b7f0bb2175438884a70ea2223c3c687c310a6451c5b984dd0b22162c0b681831442452e0e88194a28f14c42f05145973216941a7836f1752452c51081d1229e2dfc8a283c70eb20d9459a91470dfe1c9c086852f16e6454e2f184d510ae454689e84f2a29f2e648a58a2103a20dbc5d485a5228e453c1b28b34a29f0e7c37f834f07561564393876717560f1c8a48309111e44343c6816d229b1f0c0ca514b86ca0db459a810512ed45263898750a28f0db44bb514581820ef42ec51439066223442a514189ae13ca89fc7c7227b221441a513b8dfe1c9289cc84910b6202a89bc831226b224442148778aee1bbc423888510ed20ee448883a872f1ccc1cb47ff910a1ffa899c6910b4a0eac3ad8753175544c601080230c2544be2d0808b03b606ca896c1f906160ad2895c7190a720494287512986120aca893c307056944962f091239106221442b51218e02187a88fc7670e4944760f8910ca2370e5c88681f122330c2415a511780a2037414180708beb0f942fa5115894a0f9423c511382b2444607581168e571dbc395510f86461f7444487f487371ccc1d0839aa21b1ccc1cd510b895614842e94827904e442643587b2a20f0e7c1a65105817e009a0f9c1f30df9440e06d815f03b9440625780c2a1ff03bc27650fd8df6149a87dc5710e5a43ac87750f981d6046287bc0b703c5159e2b3872aa1eb1bfc39350f38e5a1cbc3998ce0a1e303e410680268beb129423845f18bf217d43a245eb8be217ac3a250ef9c0215cc70350ed8e0a086c3124525886a1492873c3df21cd43ae2f990e98942175a873c48321cb127423850e3844a084401350e18b420ea43a250df8b421d1286ec1f50565436e2cc8744a1b3092c1b050d788a615ea86ac4b70996030a869c87f21a3224444750cf8df618fc31d830f04a543368668d3f0a6635aa866c5370a7a34ba865c4df09c2009a864d0c90d062c8410d8c3aa193432459d821b14f9432610b82211529431e1a083ad071143160fa830704b5430e2d384d90ae943061b7837f1559) (q (ReplayFast.packedGroup 6 0x1e843d287770efa1e3c4128e87a3ae0182466d1bf0dee190c05580a104ba01bc4668ee51d0d3c0e05a841d0f4a21f44124edf85a60ada743c06f014246fc05587350e661cbc22184470dce3a1c36d92071d653a1e39a86f10e461cdc37c85010dee187c399872f13fe37146a68ddd0a823abc7818edf06120adc30c82d31d0d3b968fa86f70c860bc439b87350df21bc422184470dce14043918ee50db627fc9018d4d1bba1fd42a087771d361f748e94ee5a3ea3bcc7728e9f09320f5c8e9841d24131f944278828a4071ccc3978dd719b20a4c19151f5809a013c74a48cd81a646fc37b86430156028406888cd23ea1cd4398872f0e5a128487586e722c639dc73886db0cce375a8fac0530e621cb425090eb01860c247324eff83ce0aea466c06f00a61be4223852301d604ea051c0a305e2233474e91d3088e1f7477f8f090eee1c7c36d88630cb9233605182f10e6a1be437888cd23a63a542238e9f0e4a3a6c291871f0a0a35ea8e9c1ed0471233605480a30fba1f943bb878310c620a446684471dda3bcc38f86db0cb9233620e842107ae141422184471dbd028612e91bf01563a3c46691d3014203148cd92091d4647d414651ff87b610728fac03703da462c72882fb23fe1f7c3f2877b0f0647d44148ec5094247e402687310e5a458c75f85db23e6140c75e862f07b6108a8ffc2fb009a48328fad1f90fd620b48fa91631d7e199c2b9829b08ba0af423d809aa2c71cc43979162a2e71ccc3969172a3e30f6c2858422a3a723348df8e8f0156480c9048ea323e2474c8ff51f183da0bec026825d23e2483611c920b8c563b1a8f9c7310e5a47ca8f8d18b1ca247e417d804d0e621cb43f0877d0f4a47c405a52098e661cbc903c309056e0b4c14352058c5e1072901c7330e5e01d403b8e511d461e1c184920180420aea8ffce3923f20bec026825d016a1e943be87e106aa0134399872f046e02b40f38ea323f70c2415d51d3a3f6474c8fec19f1ccd2336399872d119a0f0a8fdc1b5036e39448c58e38a3e714842ed48cda37e02ac74791af22de3a8c0f682fb04ba01341a782370fc21df43d28e1d00e647e48f980b50192399c4668360a3f31cc43978495093247de75f91151d79233670e80730e621cb48758ec5093602d40638df902be038c398872d21d6014c37c81e50bee03ac466813aa3eb126c24e849f1d7e3af433383db0ae6117a8f9c7310e5a0d848c58e5123e307040da8ec523df43ac73351eda22a3bba8f5c05d0006049a3fbc88b0fed47a624e80c2a3cf21f43d851e587a239b28f1c7350dcd47863d891df90fa1e928eec3d11c911fe63c187f8a3b709d46f651d9837a070472251d7800e10728eac07500ee393a8e9ce51037a38e28e8ce4f037a38da8e7c1a52309473644487aca30f017405a91870f1d463643587be8157463405587390e661cb48d382df23970c241e251c9891e030a8e3c2ed009a1ccc39680b50f4a1df41e187e1069e08da8e2c0ad23870d3c1e14295852a1f728e0c19103b946fe399872d22fd46ce0de8126a31b46cc8b5918d1cf21ccc3968159232946ce8d9918d1cf246a48de419f833e45b28dec1a503b946ee0d29102a37310b431d518da36602ac16c918ca36f22243ee51b580a201c28d9c0ab2363469c8d7c7390e661cbc17182e70612468a8d4c7330e5a45d28d1c1f1057502ae8b78eb50156468c8d38ec9058238b406a80ab22de3ad48d191a71d920b0471682bf1d1600fc8d48096a35b222441051ab91161e8a8d4cec90582069471651a78e661cb48d2c3030789468e73c83d123420c0c76451a18e66467e39683c4a2ff0c341e2516d8e661cc40c54b8b80a601541b0917e945303ac09c48c58efa1e4c032455d8f6621ac3f14321824e017414bc7ad052b22243c740ab8e661cb41e280ab061a0c0c75082631d9102ae055916f1d6a01dc39a87330e621cbc39686f10aba23145c88b51052e0a541e183c5069e02e4060830d06063a8476482370fc21df43d2919b07a239e41908b7d026a25cc0f2838122da2e52190c72d0e622e5c46285030bb63c2c8c185ad016a2e2c19084c91725233621e85228abb157439a87330e5a1bc41e183c5017203041818ec923360f4473c88cd171204d44c081e5070245b45dd48cd8e5a1ccc5ac918b1cc205c451488cd0e621cbc28185db1e16169c2b98ba11dfa076423c80230275466e399872d078a0c348b9c3610785458e24284748abb45cc8b1855d0e661cb41e183c5069e0d6417483091d423ad402681ed046e01dc3ef877b0fd619fc14d517381561ccc398872d1c8e466c78583c501820c242ed8eb50a06467c07380e922e5466e72380ab0e661cc42d8919b0ae639840c7916f01ce3ad48cfc04b0e661cb41e183c5069e0ba4186812f1d421ed40f68237233b1e0c3f2519b8b6216948b1855d0e621cbc37c8efd222a14b433f8b82a333063c0118479232f03041e25195878a46461868360a31f1f9405a87830f5146361e88ec8a3171ccc398918aa2df1ccc397823186120ada055c0ab231a39e48c78e61037a391c029825d2322056409c83591d42097c1338e8b1c1e010c8b742298452005c1185191837a03ac723518fa31a39e43998731033a062a055c7330e5a02ac1e2518d8e661cc40da81b7231902b60f68236815702bc05680ab0e66) (ReplayFast.packedGroup 6 0x1bc439a872f0e660ecc627835d04fa0d343928bdd06ee337a930c6f10e6a1cbc399918b06be313c1b7872519bd497e0ff925d24e60af4930918b21e61cbc399835f189e0ecc92f5273a4ba49969328e52a4e30a843f6887d0fc249be1d980aca4db469c728526b8e2216b43a852699da6125476d52618e5e1ccc930525f9d6e3a94160925ea4c71c9461e5261857200843c341ffa4c2498c1d683b103fd499e017806083ff1cb43978ca124ce392c39c86f10dee1cb4397834d187e18840ff8dcea4cf0eac1ae827d24cb0f2c7285263875a462c1d583b10e5a1cbc1af8ca0a4bf497c70f52618e621ccc92e91931ca5497e398873301da06840c6525ba4b60f1292ed1a124b70c4418180a0a4af0d041da838aa48303548e751e38912026a447c891111e20d253dc3150e5a1cbc92091690156495c5408a7b0d2a478c53e52599c9e199c72d5257a37e098c13b8e9ea4ab036c0af8070a1df43bc6f6525384c63a722dac1750b6a3972928c7310e5a43aa927c2771e11493637b872d0e5e492e31f86d2a493128c061524785d60bb47465245800a0182921c4af0bad490618a9169014148fe06988cca47b03b43c3523b80a248e606f8070a3bf477c71781b51c6146ae05a91ab0fd5466e44487e89cfb39f48cd8e18a46f034c03852358e621cbc75691151d51471e0f691c6a4670c24399872f0576079c8e352318e621cbc23a921d08f600ac041522f83da18bc11f522d809a02b411e862f1d5148ae05a910f015948a643e87e09cfb0b241608e7c8f2721f43c952278e621cbc24a84991d32445474a5225809602d48f0812ea447224440252218bee079290fc35519294876398872f222a11d42428e20a43718a46eb419f8e6a1cbc37b86e70c7a0c6c6eb862b1c56067c72f5219897a07928efc1b7037a39223fbc7eb0fee0c8a8cdc2bf1c290286050919a8ef71ccc396836107910286399872d23960282051ce990c5e3ba2050c0a3237e1dec05091df1d311e6e445879aa313462419151dfa37e02ac3978731222a47123bbc7ab1c2d028605591bf01461dec3bb80a104ba477c0558ef38c5e18ac7795215869e02b23bec7310e5e393472d862f222a395a3bdd18b014646fc055877b1c9a18ac72f477b81561ddc33380a3237e1dec3be8e9d22c6471674a91c38c523a7a3bdc0ab0eee462c8ea80a1058607b4026866705e20974399872d05361fac3bd87df23891df639a87310e5e1cb42b98da50d2e1b9c6d04777a316475405180ab01420bc412e91bf0e661cc4397872d1d1a393c026862f1d5244548b192151d5a3ac424a81c10ae602d43d187a50ef61df43dd882d0fc21ddc90c91c3046d486615e872f0e6218bc75491151d5a1254005800f03d205e422c8e7d032201fc70c921381b224be01f80968eef013424a82f1016a1e8c3bd882d0f421ddc3fa91c70646003c349845e8147462c05580a105e209748df87310e5e028c88a9163125e484c7468eb11c9e3ab424d921780f2485402691631d621ccc39681c1016a1e943be83c30fc20d3c11e5215819e10f46fa517d857a01e402687a30f4a1dec3be87bb105a1f8411e8239069e002c007917d02f211640c8847b00fe027470c52138e661cbc18482b7057647fe1038286925f028c8b1918b01560284178825d237e24bc8ef8667242239348ff8e9ca42301dc02681ed23a6483e14d87df2407222c3f551ff815646fc12e80a10146477c33387310e5e1bdc2b991f58c7a366a8efc07722c61cbc39891152316396c74c8ef9038207b424d91c7019e10f4700492f863624ba887d1df0fc124be8b1918b05e2097488784950cce1a84434877d0fc224bc74e91f3809a474a497c25d0e6a1b9c398872f125e36848e985731c99443e16082bd00ee1cbc398911505e2389474c804d23a61f843be87a5221d458e25591f2a21f1cbc39891152316396c17880d9093e47cc77c849b038202d406891cf1ce143ee34a8d9e9dcb3a6470091d3019e443a6a6c1b5032602d40418bb18f4222243cc48cd806e025a3c1c7330e5e1cb466d869519ad028e8df91f50dee190c05580a105e2097446691af22de028c70c8e8d1d52032c24c87831bea01bc39b87350df21bc422184470dce3acc3918eaf0a021b6c6a689ff0a8237723c1c02b1d0e018411c878f001e1ddc410841c8147462c46691af22de47548df86f70c8602ac05082f104ba1cc4397872d01463b943c1849d08ea12fc87d82c1175a2ec434a8baea1f747d470b8e211bd2474c24c8e869dcb09740378ee481470974398872d01a2033c0658e131bd243ac05148cda37e1bdc321918b0142097405588cd2406475490787830f5712748b1478385e21cc439787850f0603440678df11bda380487d86671b351e1624a84991dd11e0e8fa87330e621cbc3c18e951cae3ba48e986670fc2335c6cd877d02ea481a3c1c78523a61f9474387831c0220a48ff47858e661cc43978e4d1d32199c1ed8cd71b3610740ba882b016a1e143d54e878fba1f943bb87830f1e20a4743520fa37e480c8fa80ab01420bc412e8e8d1d5237d424c80cf01b2483c06091631d5a0f6c20e882110521ddc3c1878f0fca01840028238a41f462c72791d500a61ccc39683c901860d3c250823d1d621f840e0920d8efa481e3d280b4a4071ccc3978309056e0b4c14251d7816a))) (q (ReplayFast.packedGroup 6 0x334015847b1a9a0ba4177931b0d9d4ca625186f70e5a1cbc91c830b24954c9e18582baa64b3a1496ac0b504c200b496a53238e5a1cbc36792b50dc63af2990cf0b0a16391a983c6f9082e14b4398872f1dae38ec76d8e1f0a161eac9838d5ea63f1eac713531d8f5638b2975ced71c3e15cc97552bb9d6238642b992baa6371b8c75153199c76390498bd2f708bd4b4e3d3886b109a3a947548e651d623ad43a585b90bbe4b4a98ac74b25654c4e1c392f98cce4bdc97c53119c8a15cc720530f9c8e1254720530da46a125475a5305a5624c128c0c7310e5e4602985c7310e5e3b3c76b91150ae63b4a984d2350ae63ac2983c6671da54c1675282f71db54c0e23d8474a60301240a28128a5ff067c92c8e60a5fb3894716857308bf199c22f52b185ea4ac297dc4791d594be614e868f08b54ad6396872f25694bde17a8387001a003c0be845705414bd61e68e66a5e703a41a98126a5e309e48ebc04923ad4bbe88a8ef88f0b1e1477a84911df94bb63d080b4a5d71eac76952e980920192973c065109e1e5a972d2b905de3a92971d1d51c9e07b48c752e1879e3afa96fc7310e5e124c24b8ed325bb445476752dba5b60bec17e8e90a5b73a8417c8edaa3db47b477c52d9879e399296bc0b525ab1e84444878f00c14b4e21d8eaea5a31cc43968ea51d5a1d2c2b98d9ea59f01d47498e17005e064c04152cb8cce4b2a966c6671981463e8c78238a5970a6c347845ca593052c19052a78e621cbc24a8499254d4a9695280b490eb223443a86eea58f0ec454d52ab8e621cb439992ab075a0ecc66252c580920984016805ca5870514066826505da0c82960c6270da54afe75a92871d154af6024805ea5771eac75652b985ea0bac75b52b7879a39d295ac6390da54ace3338ef8a5630bf475a52af8e6a1b9c31c8ebd1cda0f3c76752ad86a63b4a190c04923d6213c3f282370016001419051eb80921e5c3da91eaa307126c8c1510fa21e08f2955c7310e5a1ccc954cc8307623122953ce71222a39b2952c7a7254721ac40752a184d63b6294fc2bd06654a7675b83571c714a6e396873306060f2294cc0e9037a01dc1c3835702ee4a0c8f387bca347213c3f84e7f8e5e1ccc73f91a31d454a1e0f89286a52f209420d529580a6146409d481f90fa207a949c2ff1d1920ae409882aa5231cbc39982d1056d2ec65d880b4a51f07c4113528d8f4602d2945cea3070e3ada944c3fb21c54a1e3978733059a0ae2721c1491c854a163c9879ca50703a40935281870e0a6293fc4d90b4e15da8dcc6b30dee46e293ec301066549ce17382e505fe0aea91cc72f0e6649828eec893100f223440347d3a3ce1f4a0ffc86b0fdd067e0cf918b03fe1cb439991dba32a0d7a0cfc19f24e639448ed91dd033e09740288039247147769398e51033e47740b291daa3bb49cc8ee8e50a4e707fc0cf825d24e6014401c80dd00e2056c8d3835ea4e749cc6f6527b904a107293cc733234949ce9398e5ea4ef1fc4427879ea4eb035c16c8332a4e709ec0cf526381ae0b64497526183ea0c1c15d4e738602094a0b0c6f90a5a05842914149829238c40a98dea829305340a48df09c87390c73981451c09496e1ed841a83ff20140ff51a98dc61b3a8bdc42f0a591e2e3c5883698eb0c048bd48bf91262116446884483ff07fc0cf4347a3ce1fb20ffc7330e5a0f0c37887310e6a1cbc1bf836b06fa327c6508c7d135a1c9c2ac856b18ea17542d88ed6833f1cc439991930e5a1cbc0ff8b250e662aec1d888bf1ca6469c1e183c51ca20d3c1748309061a0c447278e4d01560d1c160819e91072214441516b8f5202d245fc72f0e6607fc55d872d164a0ec445f923d1c9122fe92d872f03fe22fc4af926324c245ac449888d108a1cc439781ff15fa1cb45929273026a2bbc26c85b10aed22fe931925b0e5e07fc45f814302a249cc8c58ded007246a40385273a47a38ba41fc83f10b62262419c88d1065498e92d87330e5a0f0c0919194a4c31cc43978afd0e5a2c9439b873524c22c8c41a85a50b5616c45848aef0aa617ea930c72d0e5e2c9437887350e4e15642b58aef24d62c2292dd25b1cd1497e19f838aa4b7394c8c5872f0e6607fc55d872d164a496c92b835f1555496e397872d164a38ec3988afd0de21cd4406881b1136051c1af895f155645241b785b116462bbc2ac872683ff48f40ff520f9cd20f4475b4c6b8e621cbc39990f31982337c6638ccf19ae16ac3238f08900b1cbc399880524ee43ca5aac24706b90d1e0268e4f23aa07b490780ac83ff49cc0ff925d16aa1bc437b872d0e5e0d1c7298c6b065a20141d88de306ba09f41258e5f0c42376c3228dce98d70d1c7298b550e5a1cbc1d88bb6900b0eb4396872f076232821a3d18b06be2d54396872f068e0cb45db8b490762496c71d434786be2d54396872f068e0ec41d68ca0868f0d7c5aa86f10e6a1cbc71d925b16920d1c10b87251db2323464f865119390d1e398872f18fa1ce43788735069a3a045e6834706ee0dd41c58c9f135a20143938565112214bc63588312281496e39c86f10e6a1cbc1aa836506de3a4413e834d24c52d5639c86f10e5e1ccc8798b55064a468493a918b06be313c1d98e3b06aa0d947488bdd04fa0d320ffc72d0e66496c92f81ff24c249d293bc3b3189d49d672990f30e72) (q (ReplayFast.packedGroup 6 0x1cbc39882c3222a09e48c181c100ea012475a8e8d1d4a0bec3f49343241a1a9a3f4c2791d6a3a3417d80871d4a0c0c3f446a78fc20bec396873307920d3c133922c810f0b0c13c9183038201d402487390e621cbc35380c105d211d423c847b004a00641ea83df010e48e41808ea71d4600bc06792bb016a01ec3d082e311121e643c7881d010a01841fa8e7d04ba1854115408785861cc439786a7018211e401282e9017a1ccc47c82ff0572021c65cc7ab24f5021e15e82790e5e1cc416191150dee190c23c83df004611d48c181c100ea012439687330df202d43d087a7111221ac3c7880f1bb61d2c3d5808719c20edc66d834f0d2633942618ccb0b4e32e4296852302ba04e2043c075009202d43d088890f321cbc398847508f605c404392311c2e387431786d89bb701247508ec91dce099493348f984f23ad46ed80c725751a9e1618279268623e491c93092472460c03a81c100924ac405a87a9109e21b475a874b0d4e18a475946a79dc21a9a9a1c72f0e66031406392bb057600748f448f984f20eac96d872f0e620b0c8c181c100ea012439980b50f4222243cc88f91bb64cee15d80252663127423c4efb805602126edc74b04f2460c03a81c107564b6c02480b50f52213c436872f0e620b0c88a86f70c861cb49848e8d0c5e376c770c67d0d4923e603a87310e5e1ccc75a82b705760af401281f108ee3a2c23d8485005a021471642c38ae609e48c181c100ea0b0c47c8ead1dc23b4c186830324e24cc2770c57305863b84180934c9dc309e42b98efd0e9623e475683871d320d441d5872d0e660d7462a4bb186a20eda47cc279230601d40e082c305d201242b982ff1d7e033c91c8e991dfa0c24769874b0db218ac77d46d9816a1ea4427886d0db21a92161c2790ae63bf48c181c100ea01245d88ead05ee0b0c47c8ed324e202d43d187a5111621f43f587e1237e3b82938c0cf268523e6756872d0e660e1c3a588f90186039499d42c384f215cc77e8bb11d5a0bdc8c181c100ea012437b872d0e5e1ccc24f82c3016a033c75f91a71da60e1c3a58ce124e2127c774872d0e6646e477d862919b50b0e13c85731dfa2ec475682f70e5a1ccc3d2887d0fc24d0476983c9069e0b0c8df8e98a6831ea4427886d1dfa0bdc8c183870e964d029a6c3cb1d7d4d0624f8ee91dfa4d0436a86a50c523bea9a0c72d0e5e1ccc67086f724e33394349863b19b5389677e86f70e5a1ccc9384bb184f215cc77e9183038201d45d880cf018e3afc9488e24a6633a6475f932584ca471a938c6430146336a770c2f70e5a1ccc74c8ee11da60f241a782c29dc33a640f682f700ea0e1c9a0829897630124397873324720aec74c81f105f64c92161c04904ce02b213cc07500921cc43978bb1058609e4254932b08f23ac41ef8ee1005e1eac71380c721e60ba4182830f1d8a3a7416081ed04ca0a6403091d98f261fb2879c4a90e621cbc23c801f0e5a4cc4367427985862ec403a80491df209e41748305061e0c441858ec51d3a3b5c75880cf03da09940df91d91dde4d3422a927121e54d3602480b50f42222421a878f24ce3b828ecc491231e18b4784427989460b0c77c8bb100ea1cb439786cf0dc63b149968f091d6209e48ec81b500a639d49a5c0e3018509e61758279019e1cb439786d30c4e01249a28eef256a3a740f691d3231e1f8422a887d0fda0a829a2c0cf09224bc297dc04908394b56024872f0e6648e415d8e9d03e20be496a8e8885874bec185830f060a0ba4060857303822ec403a87310e5e0b0c88a84750f5611e41ea87e924f612fc024872d0e5e1b2431393491d2a3af41329344a693012424b920d1db949ee06780c71c393b76024927a8fd315cc0e0807500924aec75192351d1a031c015849704ca4b5a161c30b061e0c1417480491d5a3afc74c80cf03da099477d93471dd210d476e802f00c21e3c44487e905860a629a3c0cf092e18b4978534583da1cb439787330d92189c11c918f0fc216cc43e8ce50fda0c6c14c53418d060a8297dc5730e5a1cbc399934109461b3c97d933f8e621cbc99f5343a34e3afa9a0c5730e621cb439784a30d9e4cf499fc479003e4cc299ec4a30e5e1cb436786e32676030c02a805724994cb6397873305760074996533b9d7e038c99bc3cf1ce14cc6398872f266211d2996c7390e5e1ccc15b82bb018607c4996532f8836017c6a6c503028604ea5d8cbb11a9a02f4188932f1dad353639687331a9a0f1476b4d4d8e5e1ccc1c3932f1d62007415d4bb182e205d403a80491a9a4cdc174830506220c2c9758ea525be3adc063802b05822ec4040533789461cc4396872f0d9e4cdc23a8479098e4ce600f80c2a66f1cb46a685730e664bee1e28ed29a9b15cc398872f0e660e1c6a6801d003e02f405f82bb25f54cbe39c872d0e5e1ccc1c38eb106160adc15d81f109464cba99ac4a30dee1cb4397873306220f24369933386b218fa998c4c7018535362b987390e5a1cbc39983871a9a4c2418582b7057607c49958ee9093e4cbe36780c30dc64cb606c82e6a6571ccc397830b0576009439884a908f135361c3857302e205d403a80490e621cbc20b84971a9a038c25193291d5a4aec23a80c70056030c23d808305d22ec26a6c497082e15cc03a80490e621cb439784a326523ab473292bb08ea) (ReplayFast.packedGroup 6 0x12ac70ac0e501850b0e3d1888b0ef21e84444879900ea01247418e21005a0b0a0b7c075009202d43d1888b0ef21e8444487991c2a00b47428e991c2e0f6c0b74e85809218bc130918e9c2b1e8c44587790f4222243cc807500923a1470a83db005605be0b780809d4f0bf403a81bf009202d43d2887d104a1cc43968ead1d1a3b7c754916309563a9c71b4edf80921cc439683db1dbb18bc21185030942176a73ec0870d4a0eac75a8efd247239f43c284551db7458c1b188049cfb3ad491c8ea107564b6c0df807500921cc439680b50f421e94444887d0f1e209465c8ec904ca39f477a91630956391c753c5db01d20d5c28192249cfb0f6c02487310e5a1cbc399841b00c2140c015802d0bb638b474580c11dbd32e63d2887d0fc21e84444878f1d6a48e475083ab25b601243978733257e0bfc13081e9258a0aec11b8143003a00841a783570272391a352c1bf00ea0124396872f095e1a9491c830f256a1b3c7548ea71972209443e87a5016a0bbc98d46a58e621cb425785db037e1a947498e7d1d4e458c28b8e891d1a3abc7518e37029a09941ab83209d4f2ec49948ea89763105c2488bb09d270bbc17c8e8e9cfb1a9425781bf00ea0124396872f016a1e9443e88250fc232e47498ea91cfa0c2c9604e938e621cb425785db0a0606fc03a91631d123a3413c8e369d130c2c9964e7d80921cbc3998e951d523af418582bb04ca079c11c4cb98e621cb425785db0a06012492d841717634ca475646a58e5a12bc228c72f060a46a2165c0e1018509e607483572449021e39886f70e5e1ccc13c80871e160b2c88a8eef08a232e44798ed70d4a05d48d38ec5237e02849298e9d0c8618bc55c46a59e161a9417b849900ea01240f691a70c5e2ec48c748f3997201d40df838711e532e6063931e91e73c2c17b872f0e6244547778499009202d43d088890f3223cc76287ab093a203c71348f38e5e1cc488a8f0b1dde126417b8049016a1e84444878f0f4a21f441287e10f523c2c17b8eef0932012437b87331d3a190c0f6862f047e23cc20e8421069e0d5c00385031c8a017c592c143027d114613c80871e161cbc39882cb222a3bbc24c80751d6248e474e82fb0c5e32e42288ed7037e2c9265cc0871d620b2c067934305fe3b12592d2391d3a1cbc39891151dde2c948eb8bb184ca3b12592c2ff25a90b2e13c80871e161bdc39787331df20b2c06280cf018e3b1471391a71dae16d47588667070e23d459283010186127c777863b1e1218a466b4b259e163a74592862b1e112c9637b872f0e6618f466b48f99d3a3c2c37b872f0e663bbc321886d8c5e335a2dac2ff25210b2e13c80871e163be424a82cb1dae114475886670b6a1a968df8e9c8b6b09e404384511d6201d40b6872d0e5e1ccc8d38ec50142099459291c70b6a2aea228c72d0e66472a165c279010e3c2c24a8075009206fc17e80b50f46222c3dd87eb105a0b2c91c93131d610c4e150800b02ed0b2e13c80871e16125403a81bf00920bf405a87a311161fac74e82cb1d62199c1c381ed05410b2e0438e9d04f23c2c24a8075037e012417e80b506263b1413282cb0db63c22165c2fd0e5e1ccc8c482bd057207c41658e8886271e8c44587790f4222243cc808700ea0124397873305fe4a4415b82bb1c4e0af40f3802b05873bec040845102df05bc008408784f20b0c04383130d4a21b406391bf25d521b6043827905860c4c35287e905ee460c0e0807500921cc439780b50f4222243cc886d237e3adc47c92ea901f0b04407486d85860c4c3d4c3010d4d1a960e08075070e39f41808cb90e621cbc73e80c108f20f5418082f5052244548c180490e721cb439980b517621e943d4874b10fa213c412886d0f560b8c5ac8e930d4a4bec18d8ebc9d271ccc396872f19c21cd434986e719c939f602a872f0e62127423a8ccb8982030a5d8c3cb1d9123e6160849d101f4c0c77d4777805a0182189c087058609e447c83130eee031c975830319711dde13c82c3010e23e418987e90e621cbc060847907be0f5417491152306070403a8049016a1e843d2888910fa1e3c4128777060639f49a4862f1d1e3a4c017827500c11dde13c87e900924c2c9028e9086271cc439780c108f20f5417491150dee190c1489183038201d4024872d0e660eac1c38313101e02d4063921d263a1d2c66d862f0eed203e17486f70c860704396872f0e661e9c435880f17621d2c1db8cdb19c21a4c6728329158208d48e24bb18f4e21ac40787a510fa20948c180491d423bd45d885b1083523e616188f91996031c97591a71971332e043827911f21fa417b872f0e620b0c88a9183038201d402480b50f421e94444887d0f32332c73e87ab21ce127423a847908f6007c1ea80c31dba038c31792cf1cc539f67678e95264a3af2665c6a7058523e613c872f0e620b0c88a86f70c86021c0e080750e5a1ccc1c388f90e96336c670869319ca127499f48f991f2031c98e48f99d4207b417a872f0e62460c02480b50f421e8c444888b0f1e1fac14c86a71d92376c16083df1c5a121c23b46a78e5e1cc424e80e5267211e2043c72d0e66021c353923922fe3a92353c279010e1fa48c181c100ea1a9c47c82e906120bfc9858e911d6e18bc067826523ad23e635382c30e621cbc399933a8fd302ac76d46a7810e)))) (q (q (ReplayFast.packedGroup 6 0x6d40a980b50f421e94444887d0f1e209402f80070835439e20b8731010e1cb42eb85db02de01d439786f9061e1b4c8eb862724a243cc2f691df0a524cd475b92b91db24d147694e638f52105c773816f010e01d402487310dee1cb439990e70fd2190c24c82c31d4e209443e87a5016a06d40ba8ec71db602848758e630c5e099455c4edb8e621cb476d50e79dce105c8f790e70922021c398872d0bae05bc397920506221fd47695205882e49328f7c6f70e5a1cbc174924aa38f17b476a50e78f52105c04387310e5a3b9c2ed850300ea012487380b50f421e94444887d0f1e209420d83d5000e0f6c8d480611d7e099474c50e782de021c398872d036a49341888edba1d639a23d4c4170e62021c3968ee70bae176c0b7807500921ccc37c8edb0f520c0492890e70fd21e148eb82f723be02d48f791c71da5477e0b6872d0e6606d48ef8e6906b20f228f7c3db0a0601243d2887d252d475e91c87310e5a175c2ed87330df23a948e3c5ed07920d6429450e78602439a76dc4171dce05bc0438075009223d43f484991db60b0c412887d0f4a02d40da9251234e39a2161c499082e1cc439685db0a06012416183d507b646a40518420a3531cc439784789db70ba496d80e517172e2c06142c389320b0a66cc6d50e5a1cbc3998ce10d2e1e0e399878319b13a9e17882fb1d1d05be04387310e5a1cbc39983ab02de031406680cf018e3b1c74d83871db6128477b921d21d639c47368e6300ae458c75383631c6239e4770c3570cce313a76dc08702de03340638ee1019e3b1c74d8387018a3b9c77b87ab1db53bde02a830101853b86398872d21d6384a76dc4170e621bdc396872f0e6623d432190eb1ce239e4731866710d93b1e398872d23dd3a6e398872d21d639942da8e129c673ad42da8e2c91eb1bdc396872f1d3509ae341829882df09ac0b7444d861e43ca135c7310e5e38cc043416f82de0e1c0df808700ea0124398872d04d6123c2ed85030db21134774805722c6145c7208ef701d2053409487b310d61fbc47a90eb1ce20f3c75f83011dbd32b618792b491eb390424782f507561cb43998e9906c607b41ab82a118aa0c8434d82651dfa3a9c75f444d810e05bc13586d90e621cb424785d7070e0bd40df80750e5e1ccc24a844d08aa32b447a8edb1d8e3c1c3d984c3098a21ac66e80c30fde0c0414e831b1d913b1e1878ec69db71cbc39988f5091e0eac76d8ea70f0a471c750916306ae0d8c6274edb87563b6c7704ec78e5a1cbc26186ce9d4f1bdc396872f060a1b4c76f863e8db31cc4396841709221e14875933d1ce20c14970426b82de0bd40df808700ea0124398872d016a1e8c3d2888b10fa1eec3f5882d0f621b641358ea71dd2458c2558e410bb603a428185170252053477b426b8db205bc17a8075037e012405a87a510fa1ec41d580871e123c1c135872d0e5e0c3c36786d31d8e49449574f078e621cb478485db0a06012477a91c70a2e03a4094814d1e0d3b1e1808315264509ae39880870e5a3c242eb85db0a0605bc17a8075037e012405a87a510fa1ec4397877703da09e48e391a904d61324364426b8092189c8c7826504d63b1a8d4c3052351471e77a91631c8d09e60df807504f146a678490e71dea015c76f50e78e5a1cbc8d44f09895612bc77a46d982de0bd403a81bf009202d43d2887d104a1e8c4458387010e1cc439686d91dce176c281841b0fd601d4007866305413b9e25080869dbb00fc04f4ea7870e0bd40df807525f11b6675386d91dfa0c3c99e4ea79d4e05bc17a8075037e012405a87a510fa1f8436c8e991d7e09941a880ac9d4f3a9c18086d9267a3bf2753c417010e1bdc396872f0db23bf42578e9b860a492a36cc16f05ea01d40df8049016a1e9443e88250f46222c3f587bb010e4bdc36c416f810e05bc73ec7310e5e38ce253872d164b175c3fac4bd08e905be0df80870e621cb43528e7d02de12643c28495261a015c8b19239261e43ac91383571ce24b0c75f82ff1dbd05be73e82fd037e021c03a80490e621cb405a87a510fa20943d8816f24723ab43fa8ea922c612ac71b85db01d2140c28b8129029a3aba3fac3db0db31284161c0490e621cb476e416f9cfa0bf40df80871d4e05bc1618087037e0bf403a8049016a1e9443e87b10db21dde02487310e5a3a548b184ab1c6a176c07485030a2e04a40a68e9a8db30bf402480b50f4a21f43d887a111121fd41d587310e5a1cbc3998b250182176c2818ee122c6145c1b18ec304ca1ddc15c82bd0646201434986950db11dde3d2887d0fc21e84444878f0092079c0f8823706ae1ddc7194ec380924a747618e39029a04b2770cebd0e621cb41e790eb1cd92c963978733056e0aec15e81e703e22c94255932c964b1e8444487f50fae0bf475e8e8304ca00b4101868506450b0e17e8075037e012405a87a510fa1f8441287a111121e3c3978733082e0b0c74c80a31d7e099411c823d03ce003c002834f06ae0aec211805d1c8202f42818b24858701d402480b50f4a21f441287310e5a0f6c1618e8f04de030476ec5db0a06106a137c7a111121e3c024872f0e660aec0f88e7b005a09bc03042c387b6012405a87a510fa2094398872d1db905be03a8049016a021c397873305fe4a1c2da82b705760af400e81e702de3b7c1618ee89dbf) (q (ReplayFast.packedGroup 6 0x127c75b8ec9037e001c39a8e8f1d863b1471cc74b0dce1cc4396872f1b4a1bdc6d486930c7a367a02fc1531d6e06fc03a804923be3b2417e80b50f4a21f441280071c7248e402f4e399d9238e425082c2a3bf054c25180070e621cbc39991df23423a24751928b2499477e0a98eb7037e105c994805f80be3a8a8d0c7310e5e47da8c0c061000a45ce03a8049016a1e9443e87e1000e099411b834f25553b0e398872d0bb6148428185171d85443e7448f06a1f743ec6cd4e39882e1bdc32187310e5a3adc7478ec91d8a35363a5862f1b3d017e03a804902a64ae405a87a510fa20943d1888b0f761e84444878f0522001c3988733251623c40be80e7001a000c074841b00be353471c4f0780ea012405a87a510fa1f843d1888b0f761e84444878f000e3a34752826500c2000c002817d075a08da6cec7310e5a1cbc6d48da10d323672753ceb71dde3b22135d2db1d4e02aa0a9c15300aa0c04135848f1c2909ae0a9830104d606fc8ef91a724a23a0a135c15306021cb439983c504d6054c180923900aa001c70a8f038942128c65c8eed1dfe3bbc7574eff893e3b3a777c7310e5a1ccc1c3874b19893bb6251849f1de932e624f8ea884d7054c18091a102a60c0413580551c2909ae0a9923900ea012413584a3260a02d465c84a11dad32e63d1888b105a128c0a99239094223ca135c153060248e400380750092128c98280b50f46222c416826b1d4a1fa43538d5f1da509ae03a8049016a1e8c44587eb0f76001c398872f0e6632e41c38cc102fa002c1354cb982a60c0491c80070e621cb43978cb90e961a9c6d286611d593abe398872f0e663bbc7588f0b222a0e1c9668ef891e7001c03a8f0b1d6223cc77c8d5f87b6117a65dc7310e5a1cbc6af4cb78e621cb43998cc5197616b465b4d5f9abe108434c8d649d0706fc0e08ed69cdb001402e41538e5a49e40a947f5a21e02d222cc2f30159054e00387310e5e054c0728459091e0bc493487cf25b911660a980e5000e01d402487310e5a116476b8edb094206d417885db25b61f3c28180b51d9e1e948b1887d1c761ec48f0445982a60394748800700ea0124398872f0382116417892db0fd202d43d1888b0fd620b43e78ecf00ae445476980c305fe3a940f692ca8f9f1fa474887310dee1cb43978733082e18bc32189171b3632fc6cf80c30d2a0bfc6ce8ea5064e0a4c5c7445982a63a4403a8049093a127c2518ed31d9e4b6c3f483db0c5e3c0a0a9c00702a6123c22c82f10b7217b6398848f0e5a175c39787f50f09116624787310e5e11648c18f0b09321254977924688b3123c1784153837e01d4024845909420bc496d80b50f4a21f441287b102de0b0c3bb8459094206fc03a8049000e0bc496d80b50f4a21f441287b102de0b0c3d088890f9e1e3c398872d0bae177487585ed02a616e68b183632555054e7368eed02a60754962819103263a0c9318e2082df1cc439685db0a0601240b78f0688b3001c398872d0e663bfc17884591d3a3a843a580e5198a247c0618387252511660df807500923bfc17892db016a1e9c435884d000e1cc4396872f0e6645cc20b911508b216e41c38cc1262a33122dcc0570b7216f675880e5249516e602b81bf000e1d2c2de85b901ca030c17f80070e621cb439a843b1d5e43d429b8daa88b306fc03a8049016a1e8c445882d0fd61eec0038cb9230203941c381ed25ee11640bd829908f601fc0c882bd013a38b28b9d2db000e1cc437b872d0e5e1ccc321924722e618bc48b8d9b197e367c1c3874b0d2a3ac49188d9ca2e71e8c44587eb000e01d4398872f0e6632e41c381ed04d6330277fc4a325b63bfc24f91729dff001c39886f70e5a105c3218eff1d3a3a848e1c74b2386367a77fc1bf00ea012405a87a510fa1f8406080070e621cb4397873324a618bc65f8d9f070e0ed43a58eb11dfe08fa929c1bf00ea012405a80070e621cbc3998f0b197212749a08387249b1994660524b85fe030a923c7310dee1cb439787331dde3bd4321874b1b3e33146d2891f0d260e1c6d48ea924630bfc902520d809202d43d088890f1e0184002918ea40b1cbc39982b723cb0cbc06151d7808202622dec74b0b7945ce06080070e621bdc396872f0e663bbc74a8ef50c861d2c6628da51b3e0e1c3498ea91b524a1c15b832d1d0609845814ee79d421ea63168f0e82df105c20d842107aa0f6c8d480a31df9052670f85b51d49021e1ae813e800f021c0b78007019a033c76d91a71d8d001e3968733029245fc8b981492472001c773816f0e621cbc7678eb7222a32b497292690f5145ce0a48ee71cc7039477b4149800e1cc4043872d0292398c87591d722c645ca8f0c0e92601475e8f28ebc9cc7469c0a4c1490d22001c0b787310e5e3b3c731911524d105260b787e922d205228e3d1690fd10526043816f1dce1cc439685db0bae0bc400385dd0a0601d402c872f1d223b3c75b91c71db644548b18e8921d6491c0a481b51da638ec75287a908aa03a40f693010f5a1ecc444886b0f9e1fbc0ea81710541439e2a785289cc74b6c3d4c007010e1cc43968ee70bb6140c0b7807500923b3c8b185171c763b5407481bd029a114605a91e102510bc63968450800f021c398872d1dce176c28185d702de01d402487a91cc6439c3f491bf09323adc8e38edb05e2) (ReplayFast.packedGroup 6 0x245c6cf874b0b79016625182f1001a033c0038eb72556128c178800d019e017c75b83870e66001c39880c511e2030c187835c801b001c0a9800d091e02cc02c816f015646fc05081790932489c73f930d04ca11720b7d16900b300340a980070e621cb4397873302de01648c1817905fa0e1c6608cc50d36117a17ec00d00b2460c398872f24d23b5c88a85ec80b305bc006848f00b20154656830f21e60bf476784911da50bf6397872d091e1b3c87980070e621ccc1c3933d1982113c06184c7195101662dc800d0162123c02480590e621cb435286d925be3a4476b8ecf04ca176c76d90eb0a42145c2818e3b1c8603a498087ad11121e3c02e802f05f91b6600391728d4b16e40b7800d091e1cc4396872f0922125c3528ed7164a3b4a352c00d092e12440a98007070e1a9473e86d88d4b0a4439c87310e663be43d582e31c4e0b045a845b9801a123c0a985b9061e4c8c87984911d7d16e60a98eb7001a001c3528ebd2342124c2dc8ec48d4b00340a98491092e3afc73e8ec482df00340a987310e5a1cbc0b7918302f21a9424c84950fd643ac2f692a7222a0f3c76947eb8e621cbc8f646a58e621cb43f4845f9e1643ac135c3cf1cf105e68fc8ec882df00340a9816f1d4a05e491a844b09261a947584179892e2ec473e8eb082df123c744405f9d123a8a006c153000e017c006816f015646fc050826b02f209d422ec04900b21cc437b872d0e5e1ccc55a8b0315fa1a6414986670d2a2bec77291150c8505e60a9800d02de46fc13580a10156017c003807502da012439886f70e5a1cbc0bc8e7f1d1a09945818afd0d321a5457d8643082e48d490b91d1016a45f48c441798e5a0034399919682df45a4006c05f02a6001c03a80490e621cbc783816f24724b9405a87a311161eec3f5882d1b3a376c40788f30fd23b3c88a8ed30cce117c22e800d001e11ec0bc829b03220af41608e1f01b20272479cf0325ca3c1c03a87310e5e1ccc1c38cc102fa05ec00580e903220a6415e82c1057e487471093191dde199c75791631dd1203e6ed8d9d1e0e01d4024805f02a605bc91c92e5016a1e8c445882d0f4222243cc80070e621cbc47987e91abe3b4c3d5849d101e387a479cddb1b3a3c1c03a804900be054c0b7923925ca02d43d2887d104a1e8c445882d0fd61eec00387310e5a1cbc3998387198233140be817b001a002c0c88299057a0b0415f8e171c423bbc34c88f30846140c2ed4e219c5a484c7454e178e661cc400383870e5a331403a80bb0942127447992fd0e96025c0218e8a9bb7017c0b7923907963a926cecf0700ea012402f815302de48e497280b50f46222c3f587bb0e5a1cbc1878d9d1bb6128c3698cad0c4e3b3c9788ed89bb70c3c02a800700ea1cb4397838702fa002c14c82c1094643cc36980c3267a189c06c8e2b195a4d147104d9d861e48e4396872f09461b4c65686271d524bc475942fd886a3b2a0b7c16f1e0e01d40248e1725b602d43d088890f1e017c17e91de8eef1bdc31e42fd82de3c1c03a80491c2e4b6c05a87a510fa1ec40a980070e6a0bf475087771c723a7217ecf071c2e4b6c02f826500ea012405a87a111121e3c8c0416f9e0e01d40248e1725b602d43d2887d0fc21e8c44587eb0f761e84444878f00be105c0b782fd070e3a443f482650c5e474a17ec6f70c86054c00380750e621cb43978733198233140be817b197e002c0c886990532376c15e82c1008a38b4161c0d9012d05be70b86f7082e190c96d8f0700be001c03a80490e621cb4397873302de3a4475287e904ca18bc6cd918f1b3e079c34a826f85720af48c4416f800e385c37b84170c863c1c03a804925b602d43d2887d104a017c398872d02de3a84746826f0586470c74e426f818209ba0b7c0071c2e1bdc20b86431e0e01d402492db016a1e9443e87e100be1cbc399826505fa39ec0b786d523120af495582b9069e079c11b416f8dee105c32180070e621cb4397816f0c5e43ec6ce416f80ea012405a87a510fa1ec4412805f02de3c2c9a38f0e9cf7105c398872d0e663ad4916862f197e0ed46cf42fd9c2e1bdc20b86431e0e01d402492db016a1e8c445882d00be1cbc39980c10942127473d82fd057539ee75a88f30c5e4b4270bcf0700be054c03a80491cf6443c95c80b50f4222243c78e1723bf3b3c7488265086a499c7654e1780ea012405a87a311161fac3dd805f000e1cc43968733070e33140be817b0016064414c82bd05820afc70b8049016a1e9443e87e104ca49ba887c4a302a6443c7448ea4a21f3c1c251805f02a60bbc8874f07837e06d476d8e829cf73c1c0a992b900be001c03a8049016a1e8c44587bb0fd6477c748838702fa05ec005819105320af416082bf1c2f385c9098e7aa3bf1e9443e87e10092099405691d3069e18b49558ed8a2e70d749554f07882e017c251932923de3a940df8f0685fb079c8b9405f82a6001c398872f00be0bf476491bf01423a3c5c78ebd23423b0e24f8e7f1d46199c1338afc9cff0c249964b8fa37e3a3c0508ec90e721cc437b872f0e66105c31786431b3632fc57d82611cfe0a4433382931d7e2e3c3d582e29cff3a8c1848e7e85fb45a402fc153000e01d40248eb7037e477c76482fd016a1e8c3d2888b10fa1eec3f5882d0f62017c75e91a11d8648e498b8ea29d87))) (q (ReplayFast.packedGroup 6 0x9bc88a8e570896028405880a5015e0024024844d01561df474391d284df48f4004872d0e66472c004872d0e6645942dc419f895e23d2050c009033e46fc050419f80120f248d385bc8143067c398872f0e6602840c7802308f2030417840a1833e05e43978731222a002400380490dee393472b8e5104ca0bb413780ab0142190c24c862f25c622f4919419f80121cb4399917f0012067c1e4918b0b7a0d8494d43c9819e0024003926c833f00243968733033e0ba41e4844f23160d82227c009000e3934176926c889b1ccc8b38008833f48f40cf42f18e66467c004419f82f200241d580071ca2396c726819f092a471a0cfc265000e396c03c800900921cb439980b524661e942dc8e4f10fa0c443f09215079105e68d38009800e002491e8e5280b33b6c76b400980b2001c398872d0e5e067c88a800900aa48e4227844d02f206e400684a70bae17b48c585f31c9105e63978731222a001c399817905e2395a0bcc72f0e621ccc0bc82f1000e0124398872d1ca238bc8ea8e61019e126405a87a510fa209424e91a907aa106c281850b0bb639720bcc0070092462c72891d51cc2033c24c80b50f421e94444887d0f1e209424e91a900460f541ef8e55005e4cba004c72f0e62067c88a8059000e01243968009014a02c400684a70bb646a42f6850307aa0f7c8c58e551ca2395c726802f04ca05e403040098e5e1cc40cf9115000e1ccc3528059033e1cbc398873300120bc60c7802326610026749826f0896001c0248e611ca239343be8499019e09949068e87001208e2137c72f0e624454003804909524cac8d4802307be1e1c72a8e511cae3934727802f019e0994030878f11121f7417891d2833f1a6c36c80590d3616d496d923d000e39842dc8e511cb6395c7268079092a067c0e1800d22c638ba0cfc265019e001c0cf80490e5e1ccc05a87a10f4a222443e878f0fc21ddc71783570fea08dc34981e704dd1dde13280cf01d6015c00380490eee4b1402e8e4b005200bc0f8802707ba39523bbc0570092050c09c834f248a08da2dac69b0b6a1b6691c923d0b71145e28b8e468d4f3afc75186671d9116d602c869b25b648f420b8785000e1cc43968e611cb639342da862f00f2001c7288265019e01241a887f48d4b464c72b469b8946016439887332326001c72d80071d12393c332819e8bdb001c398872d0df2070c0dc800d1c62176c2eb85ef0a5116f606680cf23fa49ea2dac1b9001a43ac724444fa5724b947514059800e067c398872f0e66054c2278e530fd2063c01180590cce4cc47694059889e016417f8ea4889f054c2279239060248f42de444f889e001c398872f0e6617b42da911508f2395c011818e8b6b17b40a992db089e48f4003819f00921cb439787331cae39847268e5b0b72015c03c8495250e16d417f82b7240a3b7c7258e110186003472e81e904c2031c195874b231e1a4c59445ed82a6113c00380490e621cb439785ed0bb6140c34d844b08ea11e423d802307aa0f7c3c38e551cc21df4017849908462084444881d07ea001c33f819e8d37113c398872d0bda176c28185d7082e054c96d86f90d36462c873469b882e1e1400380491cc2393472d85b90c5e0f6c94384231c9620a40f48261109e1f9411c45ed82a61bdc20b864325b6113c00380490e621cb4397800d0bda112c23c802307aa1e1c7308e5d0efa12643a5841d125a209443e87a5016a031c3d58e108bdb054c227923d0dee105c32180070e5a39847268e5d0b7203943a5862f05fe24ac06145b9800e4bfa227c007033e03042dc9239089e17b4776444f818202fc0a992390b7a462c3988733031e008422786f7082e18ea2dec007033e398435392588b73001c25080c1033e1cc439787330b723bb42de818f00420aec2f6ccb90cce1a9c24f8ee88b7b127c72b45b981821a9c003800d02a64b6c39887332326123c0608007033e1cbc3998e611c9a396c92c8079250e16d415d8e4b1c22079c0638e848a2f199c71b445f9d6a18bc746445d8e960d5c64d444f86be096a17ec2f91d190bc63168e5e82f3106c0b0d1ad0f1d054e25182f080b3001c398872f0e66394c7529201031d00360e181c71c8a462c72e40078e621cbc003800d018a033c02c815324f61eac9388161015646fc0508b8f1d1e3b0c75e41618622128c5c54153a34e016600680cf019a001c02c815302c23b1c7538ec482c3054c00380590e621bdc397817900aa0c0435381610fd23854769849f1dfe199c76c863b0c52366a0b0c007001a05e418086a702a60314398872f0e660e1c6608ef70942058477792b282c3001c0068059018a05e439987311dee127c25080cd0de21bdc39a8e791e16058455a827d0c423c3c31d8725197a32fc3238cc282c3127c250800d000e1cc4399805b136a058425b8cb682f3054c003800d018e016406287310dee1cb439786d91c3e1fa474887ab1da6199c6d2891b02de127c06192a115fa0ca46d0869723e905be74887e90e621bdc39786431d9e18bc6cd4153800e00340678059019a1cc439681531d8e3adc7648ea31d8a48e43a58e8f02de482c6cf416f801a033c0a980591d4648e43bb4153800e00340638059019a1bdc7198e9b02921b6402a923906023ac43538e15093e3c0c759863b0c524b4202fc7310dee1cb420b862f0c86) (q (ReplayFast.packedGroup 6 0x1c8c1c387370bf631ac0cf86a6829348e40a484a1070e1bdc3978733089a18ec211826b1d91117e0f7822a814748e4051445781d6115a22ec0a1016a117402f444d8e621cb4226445d861e128c06f816380aa030a05ac0b502c6028222bc5290ba9113e217852882c70c0402a816e816b028491c91d500aa001c398872f0df23a0c22b8dfb1da63a947348ed705020374249857302a61fa498286671232113c7678d5f105e20b443e888b104a1e8c05a80c91c3e4c1c01b807102c63b5429185051975115e22b83cd1ce1115e050923902a6115695b857308aa3bbc1e68e7888ab0f3473242fda3560a82050c0a100124992050c7310e5a028476982fd21d63b5c1ae85731d22001c6fd86f10e621cd42238ed50e4e3b6438f8c8106aa0db471d815f13c50bf60508009241d0bc618586d28533001c6fa90ef1dde381a0cfc66704d505e699b8ebe814300249a6800902f20f2c398872d21d602820bcc3cb00124bd20bac7a7016902860508ec482931ce439b82e30366028c1c3814902ea15cc1e78e7482eb1cc43998b51079e0b0470941498e621ccc7338e1d1d8a064c2b98a4480bf001c02f8df881474b64751405f879e37c202cc66710090036026929880131cbc399800905fe0aec00e80af00121ccc39782ff05760074003800d1bda037406181531cc2393472986f70e5a190c72b862f00b20d8c717835719361d2c2508e5c80b3003402f8e52801b1ccc004872f05fe0aec00e80af00120a440518149250e3a040188e91009a054c93487e91da601d496d87330e5e0bfc15d81e71d9e0f6c317800d1c7603a40de80110ef2222c3d18823016a47c40648058801b001c6fd80090e661cbc17f82bb003a05bc00640a38e66002439782ff0576007405180af81ca127c06140a38e66002439782ff057600740b7805f06c6054c37b86430e5a02bc74c8e411dfa028c22e8ef8815f054c02f8363015e0a6495540af8dee190c39880af1d423a5474e8e9f0ae618a463d40af8df214b439880af18f631bc77993211de902be39785731e163bcc057405f8e66002439782ff0576007402f816f81ca01f625080c280bf054c39980090e5e0bfc15d800d0dee190c00387310e5a37cc7078dfd21de3534703400d8042007437c835d027205040b1852280131bdc39787330012003497f81bf037a3a0c7698e911d4a1fa471d91630cce190c767816f0c5e05d466b400d80fa394c0e1800d00be38ba03ec1bf037a3a0c71d805fa2c6067a004c00923aa017c1b1815325fe05e417e807d1da63a443f48e3b0cce0d54178444f800e10f46fd42f181d207b402684170e621cb43978c7d261612ac2ed8503025e1ecc43587e3047e18ac76c407d86c60024398872d0e5e1ccc1c3807d1d32390477e804d03da03a41ab8c55189e1d2c34c8ef9047e12ac2ed87e50a06213c3da812e80fb0d8c0048417070e0bc406e807d06a2113a14cc57326220d5c74e407d870e1cc4396872f0e6623846248c4f08aa15cc28b866708ae03a47508f0b1e1207b42ed850304f204bc3d987b110d621f43bf87ef0f7a004414c8177005201f415e8191012e38b217ec17902a6017c1b186f70e5e190c17e8ed31d223b3c3f48e3b0c5e199c90f42fd82a61bdc321817925fe017c1b18733070e0bf474c8e411dfa028c1ab8c4c85fb05e40a992ff00be0d8c17e43c9876628ea17ec38705fa1bdc32183c9089f0d4c71a43c98e5e1ccc1ab8e3d1c8e145c43642fd8dee190c3978733189e31343338ea10f523bd2178c0070e5e1ccc6f98deb1dc2383a0bcc15300be0d8c0038df51d4a3ab47468e3706ae10f475a86f70e5e3aa4321845f015f198464a4087895a030a02fc05f02a64bfc1e48087087a05e2043c17901ba1cc439686f905e2021c05790eb0a450bc637b864302f2037402987390e6e1cc4396872f0e660bf47698e911d9e1fa43e7862f0cce15cc66b8ed7018605c42eb8a5f00720bc40d942fd8dee190c398872d070e0bf474c8ee91dfa3894317874b0f063be4226c4c90bad0bf61c386f70c861cc4396872f0e660bf42eb844d0cce335c77991c4889b1bdc32187310e5e1ccc7508ef51e1e18b465f8cd708a612f465542fd870e1cb4397873305fa199c670874b11f10bf637b86431dea3c2c2b982fc8847199c66c8cdc8793017c0a984a1093e0f247698ef91dfa0e1c3a58e2487930f2476b8f0b070e199c47c43c98dee190c2b98f0305fa05bc33387e885fb1cc439983871dde3b9c65f4179800e1cc437b872f0e6637cc6fd8e011c1e0e1c3338cc121de458c321886d1bf902be0af80ab8a9e0792043c15f00a6021a02fc7310e5a017c8758e4f1d5a02ac752405f9d5a02bc75a84951d1a01340038df501ba393c029800923aa1cc437b872d1cca05e402f80b50192386401b80c3087a18f477992d11d62175c178c4bd01360c94137c15b00e1017e75a84951d1a0134398872d0f4a21f4412805f22c6176c754850307b6117c211405f9d6a12547468ea51d6215cc02f92d282f33ad437b8cb90942127c22f8eb10c864b42057c0071bea0374029830501863ab47278ea5095e02ae75880a18ae645ca004c00905ea0bcc748400985fa3a92003c72d0e6600248bf80090e621cb4397873304de466400480070e5a1ccc05091cb1c9d02860bc80071ca23934132872f0e62) (ReplayFast.packedGroup 6 0x1d9639687648ec71cb43b1475f8e5a1d7a3aec72d0eb91d8639687608b0f1cc42c346798e5e19e22c4c7310b11162e398858a8b0b1cc42c2413980a604e209fc053027d05060298140827b014c09e413b80a604ea312c7010c49188e38086228a031c0c28046778e5e19da33dc72f0cf519ce3978672869b1c141a6439d8e660e721ccc73307310e5639983948b1b1cc42c64149889605223dcc705220d1ece02a90c48f63001c70347ad800e38123d5c0071c011ea60038dfc8f4f001c6fc47a5800e37d23d1c0071be11e860038dea8f3f001c6f44787800e37b23c2c0071bf51e0e0038e0a8efb06940b286a68ef309dc82a469b86224922211c051091e030c18890570932108a097c5f320a502b609780ad0de2113483d40ad8d3602b47f090410e4b418403a838705f207b439240ad815a0d4a391c60f004d16d63b9874485df125c96b40ad85de1a6c09787230db2050c2da804d0ef23c8c0678265015a4b9c3f2477983da01dc17783870e4b0a843f6887d0e491dde067874b809223143f64727879e3ca2392c7e1015b01341a8828101591c8e09786f182b21b660298a288d4f03540ee469b825e0f2c7f0869b20811a96029815f02711a6e83082f903da09bc029815f220604e40c880e708b9199e24b85168cc300dc06988cd022e187e1d282de8bdf155439145ed80ee0e1c15087f1109e1e7c22e8003010116f614d87f1109e1e7c8e0808088bb01dc0df838708ba05da2dac3cf1ff10c4e03b87d50fa221ac44587ef0f760c4a097c12f0b6a411483d8fe520ce3efc14c844d87a2401214cc1ed00ea0bb4026844d1efe0b0414d87ed10fa1f841aa8298889b07b4176804d06aa098c22680ac8b730af492045b587963f8482090611f7201d40df838701d20be40f682a10fda1fc443e884f0f621f040bc81770286072c0c88fff01b6077228bc43d20d9108e21e904a853b0a747cd835705de108c22ac3cf1fad108e0f68077009a034c13180ad0fc221f43f6829b057a473a14ec1ed00ee0bbc1c382a10fda21f43f0804d05de09ac14cc263015905e60df804d06ae4a0a097c12f08463f92032c0cf00c904be0bc8299208240fc79c8fdd1f6209ac097417d80ee0a8414e81eb057a24bc811412f81d206fc0678049070e01dc17785b502fa05dc0c8812f20a6145c0a28ff901aa115228bc1bf019e01241c3807705de4a0c3d687b3111221ac3c785170fde0c5c14e4517809201dc8f5884f0fe239b415044558286053428b9050825f16bc912812f0b661ed422a83b68b5f16c42d792a5076d16d602480770f7a1efc43e886b0f621fbc941829d028a0af49208ff8853305e413582f9009a0a647918fe11fbe3e6c132807703da070c96180ad1fae11363f0887d0fda490415e829a85330be40268075089a0e1c0f682a10fda21f43f082990159113622690608a2f17bc0ef443380ae10ca226c2f9037e3ed479e8265089911760ff82a08643175c2ec84e30b1507fe0ff87be82f305e4211826b0642115e1e5904088ab213c4084321837e0be414083cb1e7e3ee47bb814b018e0c82226c0cf25910a0613182808847411483d8f451f7e0bb4067826502960e4e0de835506410d4e1e5906085330f2c140c2671e7d09be1e583cd1ffd067e135819f04de162464183b1073a3122137c7430cf20e6437d858d255109ae1a883531f61067e63e8ca10b120ec43a18393189d05e67ee8fe51e463f847cd82f904ca0d5c067814b03860c820a9c5ad16f905268d38058816b00ec88b40a3807209ba050c8890f7101c6011841480b348f402c405f81da009a02cc05924ca0164050923902a64bfa02cc0a12472001c39c86f10e621cd402f80591bf63b4c75280b51d6e01c413f87251d020b7c1a682bf014615cc9288ed681472ccc1bb8b9480e30164050805f016a48e47528ed3000e37ec02a844d06be01c43f48667014501c675b80071bf6036c91c8ea500aa1ce41878253002e07bc0388e8105be49440a182bf04da29d476b40b5800e37ec06d923900aa1ce41408149084609ac172405980be028437887310e5a1cd402c8179033e0a6413f8725269a43ac39c86f1069a0e1c1e58ec50ae602d20cfc179070e016402f80a100aa0a640cf844d807249520cfc35f255649449a687330ae6067c762924f15350a6602c8007079637e20bcc0a1247201641e58ea280b306fc02f80a12472475402a873901c2054c982817905320a040a48423057a0b9401b925500e2050c1af8e7303ce4a043f6887d0f62113402c8e41255a012c941444d837e391c02592f288470a04070927c853348e400387310e5a383c875829882f3017c07080a1247201540038df5050205e4135c03702ca01c20bcc0a100be001c91c8df502920a0407083010e7205e20cfc353262105e6172833282930a0402a803b18ea49541af40b58e621ccc661837717ad028e3f48eb7000e37ec37b87350e5e10f43738ed90c763b3c36d921a80bf017c05a920e80bf02d40bc80b500be10f405080b50e72017c22e80a30072037c91c87370de21cc439686f90292067c13f8455069a0b7c04d8489088e01bc25e850108ae04720cfc05f0072037c91c80550e721bc439886f70e5a1be491b844307de111c31d861f033e09ac16f809b097a17540ad852884d701540f7822d21e2117a0cfc7350de2))))) (q (q (q (ReplayFast.packedGroup 6 0xbac03280110152032c18c8f671e223e3445e84430fce3e1421e882b1f0e18b41eb841c8633004405480c5010a0bac03283191e520144330856723e60c743f387eb0d421a6c80d4661a03218b421e901286330c64042866103da0bac43848798d463d62438c29b0fda48a411b834f0de223823eec49f086519860628037034a059404c84bd03bd15164398e411c7e3f2c3a2862b10d63f3220cc48b0bf221cc43c4011810a07b417580650cc200447b38f2905820a6c3f69229046e0d3c47988730db23e8a008c1ed009a0bac03b85451e220b042b3829b0c4e1fb48d191e7245208dc1a786f11e3206f4074812922d6140c20c848f1e9e10cc1ea83dd002200cc7a6454585d6014406d816510e20b044788f8d01d622f409d87e30a061f740f285dd0a9e3e2438f854490e307b4175829b0fee1fb49148237069e1bc443848bd81b6014445e48f190e63d7a45ed1f30c5618b47c78f8711130c44043487190e622247e54661810a019401e88f11ce239bc794805101a623cc330923f013606bc0d89019221a21c43a288910cee12fc50146618f8207b417582bd0ace0a6c3fb87ed245208dc45e8661035e0b7a330c2df074a1982479c15b11891986069803d0132198409080ef088e44ca478c0d5034a07740b2815911c321cc78c48cd880a44823fbc2eb0fee0a6a462c8731f4522f6109821720320d94322899090e31b6c438901a91230c443ab83c4911b00fc06a82dd0356025a445c311078d222636d869b1f9922160e0887d892e45aa43dc62d084121e67208e3f0e8921ce1aa855d88b215743e74871896221be18880c28f330204002829a824f03a40da879d0f32479c050812710db05dc426c34f070a0f023fcc0d923c51df60f5802d0b730a6c8ec805c810b02142dc4779806207ac0409277053516e61e88ff8810b16e4042877d064709741a940859ee2032c16082eb0ef23ce4015884d028601743c887970f361fe404286870645213606582c101c600ac0ee8191010221343ce477985820bac06d816503ba07940c88779235a466c14d800f088e17cc21e905120a6412c24b850508351de60658799010200cc05645b98ef216e23bec2751e7116e62dc834f0ef921961f183e10df9218622390508efb0bac920877d04ca0af479c814302b2033c7d881bd23d61f3c8d1910905361e54002805c852f017414b87ce8b731df479c82750efa3ce4067806510c2408c0d2826510ca16e2435c3110eae0f1a433c76721e921963c7919b007e035474c8e9705d6025c04c817d05ba0e141e181e30ed6436a430c0cf05d600b415f81eb05361fb413287930286017242fc76b0b8e1d72393c0d502be44343a281e50ed60f0a22bc5f103c509be3ed87ec815b110c8244065815a115c032826f20f63f848308f7703da1c9c7ff81930192216e16385ec8e4f41ec0f682f5070e0d3c15087ed245208dc12e828106a7036c0b28039236909be137835320cd1c962f981e484df115c1768065015a0d3c0f6826f1eca0b04392829a84df07b4176826f0e4b1fb49148263046d1156914845884df0a8414d838705823dfa032c45704de019483d87251fc111360a287ce80cb019442d4265834a1a9a032c45704de02b41a7844d08aa3d14802826508b246743cb815100c9115622a82650e4d11560f682ed069e11643ef920305420e1c22a45b982864ba2226c34f050207b417683cf88b21f7c90182998b720a6a137c299079e09bc83d43cf8532115c056834f089a3fec1e79066889b113422a8fe4889b098c0f682ed08b21f7c90182a1070e113214cc03708ae02b41a7829920f63f8483082f5070e07b415087ed245208dc12e87bf06b50a6614c885b8796419a42cc2ed01522146221843d20d641cc427d06d07ae18b411e829da412107214cc457006e02b41a782990f7e057c01b80d303da0bb412e84590fbe480c14d82bd2432026a14cc457053a3efc14c8fe4909b1e4c030445788ae4112032c04900c916be0e385ae8bdb0bd42f64849809a463a3fac04d0fe9210608490f088bb0bd422e483d80ee4a0213cc2f904f1013e027922e906f1ccc88d482d81c2078a057c057015d20960398efa8acf0bcc908445b8dfe159a030c04900c10176024805c80c70124031417780ea05da11bc04d046d02160398084853f01dc14f429b80ee0a6a20fc04f083d1076027841c810301cc040407980f2116a20dc04f08351086027842082f701d40bd423b809a08ea11fc04d047d08e60268238847b013411e4129809604a2095c04b025504b6025812c824f012c093408380e6020a150c077054117be37f85ee8147014c0514821910a217a40ec88510791f1644687c48fb721f43ed481b91124bb23bac8890ee9206640d8818901b206c40648039036200a3e6c81b0f99204e42d88589023216c424480f90b620da3e5c85b0f95201643888668fe321c4430478191221e023f5c81310dd1fa640988648fcb204c42847e190d621323eec86b10811f5643587d48fb3222c3ec46ef90f61bba3e8c8790ddd1e0643986ee80231e04008477f8efe00423bac7750021116602684588f9f03a402591b28f83034c01b91b48f7f014492a47bd8e5a455a3ddc6ff223d1cae37f872a8c431c04310425380aa094a33ac72f0ce9096e02a825a84af015412b425580aa095212cc05504b1) (q (ReplayFast.packedGroup 6 0x3cfc140815102ae052c7ff90851f72099437880eb1eee0d3c94a813b018e1164843851b233a070443e9082802341040ef9061208206ac0a1904120c207b403a82f300223ffc0da8155028e42147dc80eb252a04ec843851b2112420c31680d1892e2122008c0db00220344820441f8fd61f9a008c051002102160078fe100ea418482082f3009a01940428f3f050221cc7dc8053083e3ffc0da80cd0f2e3ddc015805d0f1e206c18e80b90e4d1e5e06681b500a601d4179804d25d21e3c40d80d90e4d050607581408e4f1c9c4159082883f41844398fb900a6107c06280c71eee20ac841884f211618bc0d28796909f014c34d479785e6159c8f982bd233a025c3cb802900c520ae179843521124204470802f23e60a54031441f90e6107c7dc47f58f1e46dc177cab508b10216007904103be003c042904120c201940d582ee8e4f123c24c891685df41047f08fff036a01d41774321869e1162177c2f303da422421e90830c5a47cc42487df0932125c901908b210e0a84188875b070a0f12042c00f208202140efc269211102160079061208202140d5c0a901a3110c84082f3087a422448c9082810b003c83090411fc221cc7dc815f00ca021405881c1210e4224068834f08b21f9c41580eb0276140c290887b21050346844815f01b60144820813f0a32148454d88e1210a1ca4320871f1401021606d805100ea0bcc02686f1069e11648ce916b0023123c0618311087a422c24c9082801f0194042804d05da00447ef807504c6003c0a180d11e7a033c0a8815702963fec8378fb504ca03ac7b9813b252a00ac28d907120da070417740d18286098c7ef807505da06ac7fd80d1036a05540a3906f1f6a03ac09d8139252a146c1a7907120da125c57e87f48357098c0ef80cb03563dca0efc2631fbe0bb40ef80b1037a3ed455a8850847b110c21e884f20d5077e0a1826305da08f47da8ab520e6145c06d8fdf00ea3ab431687f5091e199c24c907120ea17cc3ad81df064243aa11ec14f1111003e008800f07a23fea007c0850022098c032800f0196033c7b98f3d035706ac42c400f80ca021400882631fbe0bb43938f3d07263ed452f8f73047a02c40e0907102b2003a20dc4af1179003e1318f3d005601743c791b7235a0bb41c98fb5156a08dc00780eb0276140c290841b20d908f61318f3d05da0e4c7da815904792c96041868f010108f602682ed00ea098c79e802b00ba1e3c40d91b707263ed455a823d164a2cce075813a964b123c0298b2520e2126c83a831126952c96290906d15fb18b48394ab5869e1bc252fc011010a3f7c3938a5e864316541904a5f94be3cf254dc311220129d6301867894bf0bb413183931f6a05641324a45a4121082444c44720dd1c9e0b28011010a111c21e906f20da41cc38f862d0e52281450086090c7d1a9e83980510c5618b483a888920d9115621e849920d906ae7558ead069e0d547da815f0d4e06ac0d68726802302140f682ed08aa0b0414d87ed24520044131845907a20d3c1aa8fd70de23e6a22ac3d1010a00441318f6503da0bb47eb924104ca0af40ac829b1f361fb41aa8454947742d424d90b0917b1d6c45e4a2986aa1f3a3bcc2c50ef126d619f8388810b3f74042903e8eff44243bf492f81b206c42458098925b07cc11547d38bbe141c0ea87d3025124ae3168566922f030c188908a91c318ac316908b1112420a45ec3110da1221607e8209004d21360aa88e080230f44008477791f20a6a2dec34f078116e633c86030c2208ba008c08504c600420b9c2bd0135004604281ed05d6004406781730b723d9c160802b05361fb43c9877500b916e607185b8863b07b418e45b982e60044067808503da0bac2de814302b223c4160802b0b7116f606781ed009a0bac03b85bd0eee055c0a58f891ebe1bc4075834f02764a5422c851b1f1646744428f868eef07b42de80cf11e2107e20f86f08b7b033c1758077058200ac2de41738022033c04282eb0eee05cc3bac077028601340ab814b202a3e8c075813902764a541a7851b202e116480981c1233a21f20b9c7770022033c04281ed05d601940b980b925d21e3c18ed1b723360c6611b884d054105ce4398fa301d60c647fa803f019e22f418e82bd012e06bc0d88105083e0c647fa803f10e63e8c18e82bd0136014c73780cf000e07b402682eb00ee0504244900f0e8a00bc02e878f0f2646dc8cd823705420e1448b9207038205cc80b87750a420f5c8094917891e030c188836506de19dc1e18767187922f609c841f869e107c22c41ff82ee07fc15047778022021406a8777028646f2438c1f3045d1dde06781ed05d6490415e874b0535107e8ce879725d10c760f682eb0eee0a6a18cc0cf05d60afc3be4011810a07b41758065002221c418e83191ecd0c760f682eb063a0c64788431d82860bac2218447087a0c741608f8d1f0a3e247c388bd07ae053c31687e71ebe20ac075841f02750c66160831890e300440428871122e3ca248cc3d70c5a0a748f9491782860bac80c8443088e10f4807901520260f5c0a7862d1f4647cc07587e7027620ac20fc503083d23e622a87ec91eb0f0c479c3c106221d72470d0b30c5a42aa438c01102860992330c3110186123c257916b03823d5218ec1ed05d60c6614d87ed24520db411b4011810a) (ReplayFast.packedGroup 6 0x5ee1a9825d00c709ac22c400980020bcc0f68077009a003c0048063006609e47a28f29070e003418982a11e3207543f7920300a617748c6928d02f6123c2b885a91eaa442c0618f4f060a12647ac4279800209e40ad80eb053d0bde8ce91c922d50b1e85082f323e618b421e9098853f0d7409c42998dc60ce213cc279035b06b47df427985e607b4097c387001a0a843f69229025e080e1e68fa280c7002400080631e8a3c440068f19016705648de40638012000417981ed00c63dfc1c3845d001a0a840738f5f0fda1a940519229069e02ca031c1a500c506b6439817d84d24282059c25d08b100260008009016605f40cfcf45079a3ca20bec2f303da05f47bf838705421fb48f3922902f23d7c097c12f014505f6028803303220bcc0f68077009a48fc0bbc2bd0b79059e0f682f305361fb4914812f84ba049e1a88458816700240c8800105e607b403b804d00c63d141c381bf05421fb490191e7251a05e42478f190143014c061406380020bcc0f6800f00c63dfc1c382a10fda479c0bc91031ebd018e17981ed24c648fc15e829b0fda479c9149103002205e41358fab04be1162008ca291f7d00260c88001001e0c1400480111e8a3c441c39263005e3ccc16d8325073219dc12f8aba802300cc18282f303da01dc02680111efe3e3c1c382a124064a3424c843d1f0d00460198305032201dc931923f00220af416d8327064a10f414d83990cee110c9018625251a018c1c390a309324262031ccdd1576331c66781d10ca64062019c1bf036a4012017c19123090026007830505e607b403b804d03c617cc0048f451eb23d541c381bf09360bf2004c00f060a078c2fc85f30ec600241798077009a440c1ad80111efe3e3c7c58f5f070e09ac0cf849b0b5e09e2008c037097a0262000c00f207e00040088f711fba3ce401780c7005600cc3c8879b058e0202019c0c700564af2017c0c7005606440c98ff901c2078c0ee816702b241447d881bd01d24af43c791cd0252141c09740298be6078a008c0011e72003c008825d00520c0c1389275204500a610181a500023ce4008800f24c609c48114011801e035c0008f391fba40fc0088ff9019a00cc00190450606018c014802d005e408c82482d923c5018e06681b5009201d402e878f0f26473405080631f6203a4436844c80c7014c061848f240e0bdc4279056801703ac448811f000b16743a2400380161e3c02e8003000a1172005c38705ea02848cd80b300160a82019c0cd01ae06449319023007a07ac01680970132017415e82db0f1e1df48cd82f505ee0a7c8229057070a3a6474b889109161d12008c00f01ae000479c8e99207e3f7474b8011208a0c0c09390230066029c01681eb00c61e3c8cd8298824f0c0c06b9263111a0b640d683390e8a1da40934033834a00ca008c1a5002102ce1c381bf02ed00ce0ee802d03d6059c0ac90511f6203a40de805d052e1e3c1a791cd23360f1c1e08129070a141c150905305ee1d6c82b40119e72498c811802d01ae0bd41c3817d0fda1e4c0314001a07e3f7400780dd000209740598f7106463fe40da819301920f3482283030022408c05a815b02d23ec482880e90fa6414c01982f720ae1d6c199830305ae049e88683c48067032406e81b503260f3482283030022408c05a815b1f6203a40b49051024e097494f80810f3200cc3f6904923ce10e40948509209502ce000800f016606ac0089022816702cc101cff9079a4112059c00f0002097401b8fdd207e1efc0089023111a06ac822835b073249d41c3826b060a19dc627401184e64152000cfdd207e00447fc80011ee2003c05980c903260f3482281b500a2056c0b48fb120a203a43e980db20a502ce7fc8f7101923f740c980b5204607ac01882c520aa02043ce87db00ca080a000c00f1fba40fc0088ff9079a411418181b501ba014474c8e97006e00040d5902303d602cc05380db20a6056c0b4892f1f624144074850702521ebc901829b057a48fc19c81af0e4f1b943a240db860605ba059c1ab204606d406e80510166036c17b905702b605a47d8905101d21f4c41541ab860606aa06dc0b30606037402881eb02b63ec48e480da81670c0c0da80dd00a201d40c8923f24c60af4811815b02d207ac7d890510e4e02cc17b90570f2e20ae54d90528f2f03a40da85070bbe04a43d787b724061f9414f81710b6d1c9e02585bd8536480c8e4928c800300dc81f83cd208a0c0c06e80b52046415400080a70886412401a861904de108e15e809b097e0ce2137c1eb053609bc1014001a07e0f34822800105ee415c06e830300a24922140c34d0241000606e8037016a408c81f83cd208a108c0f587c120aa0c0c0da8075000248fc04d8191035e036c7d880eb02760d3408e82658a92136c89940db836a01d402580e902ea07fc88483850b7a1f3a000c1eb057a0cb414d87ed24061f6c9468001115622a410186450cf218244534011801e036c00841df8d5a030a06dc30302ca036a0d5c28324e9036e02880dd010b030c25b81e4802340fc7ee800f208a00447b88085204602b61418352810b0e1c17a81eb00620b1415087ed0fb6080c82a80658c3202b2008c165207e3f748228387001e49040d282db22060e641ad826b1339003e032800f20823f84830804d05e601d404281430022))) (q (ReplayFast.packedGroup 6 0x3f7c03a8ead1d56013406b803d24c6025c04c9027057a0b6c0f4802d258a1e3c3c88793239a1f6451482011f6a0d1488980a11ff6123c0da920705f641d41cd800a810700240018fdf0002003c83382f904ce0e4c7da80831ee600ac02e87910f362c940c98ffb015b0d74378408385f2099c1a88087204e0b649208082810f07a49628295046d00260018001001e002401983031e7a03740288fdf010e3dcc05683330162049c17280b506a6028c0b48ffb08ba3ed483780e90fa6036c83841d594523ed2093c73f07520e9450883772276287a058c19306a63fea056c30301ba0a0c813907303d200c40568fb502b603ac09c834f0d4e08ec3ef87e70f361fa40588081057a0ce436a86590cba186438f906b088a41ba058c1910326440c7fd40ad8506409c0f4907306aa28a43da919d047618b428b40879fbe3cf40d5902703d20c0c06e80870142123c0ad80eb027604e4281842b069e1a9c8368a450475021e79e90730356409c0f4830301ba01447da835514521ed48ce823704760bec3169075010e41b2004c00300020024019c26920e500260019067001e3cf47ef8001001200cc81380ad010500ce1a881bf05f203740288075009a07a417b82368013000c8338001001e0d447ef830520ea0024813803301070f347fd403380760a0c3df835b0cee2aaa004c1bf05f201d402681e9046e467422a916a8007000400780090006099c17980330f1e07b48cd82a1070a46dc22c834f06060f02019c26725d1000e0048003000200cc7f282671eca00ac02e878f236e049a019cfe506263f9417981ed04ce0d441e7400d8ed6171c3b04003801e0394004800104ce0024000800f0006020c0df8033001a3dfc01587f500b900360df803305e600349204083801e0004004800305e607b403b804d01621d2c15083871efe00ac02e878f0f221e548db881b0f361f5422c91f3091e0d3c37890050326020c0ea847b0bba134437183188163003c0008009000e0bcc0588ed1001a00f404b81b1035e4ba43c791b723e6080c18cd0a30c564282101c305067206ee370874481630bcc0f683870e960a82001c2f303da06ec7df838700060a840c887ed0f264b1402e8fab005602c20ddc2f3072502c69318f5e801b0af416c877d205d0026000800f00120034791820301ba014418182f303da0c7405881bb06660cec15e86d505361fb43f992290fd611641a783c70e8e1a8c06186b71fe106ee18c8f9b063a02c406e830305e607b41418fef09323f5c0dd8fed06ae11648f9834f0c560f1c3ad8ff089333f6c88181910ef206947b2441f8d821d7218cc20301ba0bcc0f6831d016207147f6831906af0c0c3ef87e724061fac150829b070a0af41e283390e8e1d6c36a86a31fe10c7606e855c86330d5422c400d81ca00340bb800d063a3ca40da83191e32014c24d431d801a05dc0068f57001a0c740e08f5505e60c0c18c8f1903da014c03b804d06ae1b5419c82bd0536159c8d1862b0cc23d621abc2f30be6078c22687470eb63d64315869f083e47ca18ec303001a0c6478c805309310c66439817784d23d5a006c30305e60d5c18c800d063a1de42d78177036a0c8a0bbc25d05e601440f68077009a05dc19945af8b5e1e5c7fa45af8506028a18ec30305e607b40c88193007203ac051815b04ba0a0c08b8ff5068a00c4162831d0fae0802006c319060616bc3cc825d05e607b40068a288f3309a47e545ed8c0644821dbc8731f550c8e134901886330c0c17983b702be440c0f28191089a1de419180b500a20c0c061848f0b920c640e09036876f0bcc1db877903fe02b47d543b783220eda1abc3570bda1a741ab85ed1ece1e5e0da855c8d4b1aac33b45ed80a20c0c17981ed00ee0134061848f0d4a09742f681b522d6468c94f829a8d4b01442ae81b50382036c80b469d84d23e322f6c1ab04be3fd22dec25f1f5516be22e855d80a2126e18184998186123c18c445d836a06f47d1435780a20c0c1ab815f220602d40f291bb1eda113412f80c3091e172418c81c11f1511361e283a322190c6617981ed00ee0134903916b2452468c18c4357876e06440ff81a51ebd07fe18182f303da06f407481ff070a0f041a7855d06ae1f3a1dbc16503b90d5e12e800d8f5e0ccc90182bd0535002600780e50002003c0048fe51e460034189c3cd1fad0036179800d032206947b283130ef23e6c7ed815f0169003617981ed035a3d941898f9b02be02d47ed82c500190c4e17981ed06ae0d4c12e828308b23f6c3ef82c524060a6a101c2691fdd06b617981ed24c648fc7ed82bd001b097c14d835111f1002600081ed001e00241898399001a216c7a2400d85e61de4006902f0506028c0d6400d85e61de4006820302b602d41e68ff487330bcc0f6819103263ca48028039070e0a843f691e70fb605e47d180eb02b6028c05a811704ba3fd41a28031058a0802189c2f303da01dc02682fd06263d141c381bf0bda003415082bd1e321fb43f792030de248a4951928d069e08fc1db84590d3a09747ac830506650c4e1798779062640bc141803b0f7e06b2189c2f303da0e1c22e82a101ce1fb4914817b0d4a0d3c191845885fb0bcc0f6819104f23d141c382a10fda479c0bc8f1902b2077213cc27906a6097443991031f7d09e617981ed070e0a843f692292206) (q (ReplayFast.packedGroup 6 0x13400180ab000102b6308872281570bcc13381510ee9029e31986fc80c701340008143001e038403181e50bee055c7f54063801e0384026800305e607b40008143014e0c0c0ee81e5089a17dc2f985f90296018c378834f0eba1b8c19c833b057a09743bb40a7801e0004001804d01c2050c0f285f70062055c84f406382ae3f22027c6130df900c61338030809b000c17981ed009a01dc0008143001e00240318f231e5206d4072800b02aa051c1818f531e3203ac94a813902763d541a7851b1e9e125c946916b2406467414d8459009e0af412e8f590dc60cda031c0030002003c03180a59fae111c0aa8fea80c7050c06e8039236a0974223806300c902167b38ff52032404c162892a80c70c0c0a180dd0072111c21e91b504ba014417981ed00ee036c04281b502aa051c0318fc8810b406480990170c5a0704068408381320a0489986fb03f6432a032c031213e0554802406385e6013403b80eb014204e4247834f245500c617981d4801300040a1800f01c200243d58dff03ba07940d385f08013000c0008143001e014405a835304ba00240d280650062018c0b38fdb058a3d92032c0e102860c0c042400b85e60df4005406386a60974179808280630bcc7bf902f214200c4162826f0ace1864316909508724262004c0e103b9000e00080031e7200240a88ff8805f0fa41f386fc801300040a180031e72055c828814b1f62003c075813b01c202aa001c001005e0024053800f0002050c05a90231d323a5c1a9800304ba3dc482a8031058a0194137400980020024017cff902aa2182008c3a70699002600780010286037401c91b504ba02d481181eb1d323a5c0018f7100620b140ee819101021e743ed83750401000e06e8039016a05f40d2802e8003003c00180c500123aac75680011e7a03340638ffb00223dca000c00900060314000800f00c63fec0648f73006e00cc0529027050602d493182d90356028c08285b920ce0d6c1358aaa814b03247b9817d1d56031401b8ead125e1d1437280a9014e0f348338303067601bc83981fd0066110c8358625047a18644fa83550cee213c7da40638012000c05480a70002003c0198165016a110c21e902720d641b483981e90c5a0f5c14e8238805f0264140859d03c217e43a2400980060314007802f000e033406380091cb23f5c7b28011a482069416d84568013000c01780c7019a02a405280a7018a000400780091ece00447bf830304ce23c407586f102b204ec1a781dd03ca140c22c844d0bba17cc3f187471f161f842dd401183da0e1c15087ed23ce48a40bc8f5f0de20d3c13384588013000c01780cd018a0004007803d04ce00241818011118a028442780af2036018c8094011807a49040d280b303c60b6c20c80988013000c01780cd000207b4053801100124012008c1ed24820af414d87ed23ce48a422c834f0de209ac008402f80060314000800f005e3c8c02880ad1fca0c0c0978f6501923f5c0b28084825f02b47f283031cb2396c06281ab006e3f6c0be825f125e1d143728339057a3fbc2b386270c563fc4251817a815b02b47b280c91fae05941a980b51fb60b140b340ad862606940d6402f80060004007802f02e604bc0bb8173025e031478880c91e520c0c0f688731e321bc40ac834f03ba116422692290e8e02b2097c12f04ba0d4c0b4412f860607b405380c5033e04bc075815b02720d3c22c87df24060a6c15e8339097202820cfc039018a059405a81dd03ca06440d481a703fe067c075813b0a9e0d3408e844309b614020cfc0a711e20edc7e58031058a09bc22186191f8d05ce0b98177007a0c0c06288731e32028442780af1eb23d3c031c62f0ace0af40314173807a07b405380c502fa06bc0cf80eb0146056c09d828302720d3c22c834d0fbe047490184db0a920a6c8998172835f097c13481ab2071067e0be80c5014e00f418181ed125e21cc7208e3f0e8a1b9419c82bd0536159c3f6854524520c820bec2db035e48fa0bdc7570da105a619180c90d3904be47880c9118902c62b387e70fd61a2435040ad8152029c06287ed10d20a6c15e83390daa1b8c43c4063813612d419c402f80c600bc0008003033e02a405380ad02fa110c850843d212a246484c40ad83da029c062812e80c7003c0008003014e018c0b480ad016105a6053816506a602d412e81691efe40bc8508031058a09bc30c8443212905a61a9825d010707b41c382a10fda48a4177817a80c7069413c8168805f000400180c5001e0bf41cc802f039e3d9a017c00f0002000c053819124c600bc799825f001500be0f680a7018a00bc15e829b0fda48a40c8926300c640bc12f82c680c707b414d87ed24520bf41cc819100c6059c05140638106018a0b4c0b102d2002a0eac1ed001105a612e926302d2097c7994169806e1efa041c1ed0162020c0f69263247e0af414d87ed23ce00440bc85bc81073dfc0418f5e816307b47a28f1901070e1c0bc83470541002e0f68f4500130e1c1a888f90541000e000800f0006002404182670162002c7b9802b00ba1e443cd8b24824f1adc3ae400b84ce0c0c7ef80d7001606947fd92e9036a01d4026878f0f2647345148fb50142123c90382fb109e41d2058c2671fbe06440058f730056064c02e8ffb0f1e03840ee91cd02b20752005c2670606) (ReplayFast.packedGroup 6 0x1eaa470c881106613da462c6010c4122f637d852890f71c1443d48ab83a222da454c02b230d229e383874c912311a43394451837a1142447c3ab08ad223626a84f08c5f02fc02b80530bb218bc2eb488980ae014c26d85288f7f015c02980511eb63c742848f50801f003c394462f89c614a22f3c14f1e29003e20c88890f7602fc2aa85d90ac214bc02980510c5e21b400788e91246240c48787bf09aa07242f3462f817e02f402b80550c4e1b44315c62b20ba413c314905e8c5718bc856862b215d18be316862f217d22262b68888801f02fc05e805700aa44ec31f86410eda003a444c86d113e22943dd88af0a5e0ecc8a488639132204c2f045e78bce218c895487d80ae0154358864090f70e9c86f48798b2a1d1243bc05500a60eec1b1487384420d32436c05500a60d82434c6010c7d218e41d885290c30e841cb482f823a045c2cf8500903f207c41741278ed2049a42dc94b06ee24f242cc6bd0c1218ea243c48707be11c2428c3a321bd2136272884987da1bf2179c159027508fe179823e9057164c231803290530df41ba8a96904b200c37e48238a9e15e486a481b870226ba401c4a90cd60fb4239417b8b8e151c26d817a8feb05b41c547f39356191c4d447ef868205c443b47ed8d621d723f5c7090e411fa626d86fc8fbb1f7422447e78ac244ca3f1c7070e411f7e234848c8fb7180489047d78c060a9433a47d58b5615d23e9c3a9012a0b8a3e8c3fb081a009a038c01500e11f3e037828e8f7f04947d381511e3915462a890f48f3b1f4440784f08f3701bc2ab842f08911e66037816a8f2f3e0c16290328f27200c41c478f8f2a00ac02e477d83a240322acc55921e9018624880608ef3171c2fd47778b5615da3bacfe7200e064c7c0474b89c6162a395c02b257a4a1441247238f1613ca353c30703ea0952351c1f90df91a8642a85e2866f0cdc1d480988d3f0394268445181d2114234ec47308f2199e2c983da8cc31c3c3a7465d87b611c232dc2ff059a19660f882b28c33008c28d90cb023109d613a8f4304ce410a13ac27704c609d479d45f9911e21fa2dec427004d15e602985788b73138c11c45af917e15da2bcc0570a5515ae31c825a81034a1404045678612030a228c04b08a1157602380268a8b1dac3ae451b8c161bf219ec39106120f0219ac33d01720cd228bc5170a362a5c3298c308a37195c3288a8e8a2f310454a8655185d133e868874c898b15ac395449b89aa14c4279445789aa115a24cc5ad091f49ac22ec5e308b3204c44c44578a6249ac279913d112911561d99148889b1954390443f8b2e1d12211c5970a0110663b6913a87b7138c2c3412181da061a08dc121002a046a1ebc60311990f3e1d5926a876f1f1442a4399a2420fc427843938a020e3e37d9120870f1374899435786120f1a1a9c4dd0a010d1e37f876d0e890cde06c809a864711a400343218b5a49ac1e685e2863b060c88643198e5e0bf2189c1350a590bf63b8874485f7156c28042f9881e188a17bc13506bd0bbe155839a858f180c33942a187620e3214ec59308d2161214ac59504710a06302912084f304d42ab852684df20cc135c5ad047b21542f0423b826a153429342398306161a11bc409224108163038026840703b40c441ff8b5615e20f4d151108d076e3038605004d075642a85e8839f14f427941af89ba16120d6c7010e8906ae19391e483530e843a241a78d72030a0cfc1db0185065e10d834c82fb1314061417b8a4605e621a850082ef488c3e14173855619d20b4c6030c41059e1558394825f0cfc1c740dd83e20ad2068c1d1032d032626780c2816712a436640b189ae15ea055c0d5018502a600a8226814b164c2c54085814a06f404240a5814a3e640e28fe8814b070c0df81c71f3d00a60718028810b07040df8fc280c30f6c20e816100c1020e071807c80cb18243394063806e026202dc3050dc6013625186cc8067172c2718584806303c40c3400f8c121b3a005c72b03c5002637e81f3004e1814117400789c6163c2df85848007061c0c580f50b0900060078001000640fc0038f3d001205447fd4009800e3cf40a1826702ae052c8378fb501d604ec94a85030a3641c4836849700123dcc01580c700c21e3c8d68afd0841002607091bc800f050c05a902703d2001c7fd8155028e097c8378fb501d64a548389073088a10fc333906b20da00d430c862d07ae107441188290fb2467410283670475001e0a180b5204e07a4019844320d6111c21e906f20e641b40a7871f0c3218b47da865b0de2218c1a791b70475000e0008143001e000c02680c50152002402d80cd018e001c7eb814b00623e8c80280eb0606213c050901b093e04e409d9013069e140c3178a4508b1001e00381430016055c9108f88801749040d2803d05b60b640f082810e0617c2004c0010012002c0528f228017002402680a9018a000c17980010286003c0318f2900160c0c0a381771e3203ac4278139015e3d641a78f4f08b218bc0584063809a031400180010286003c05a8039236a097421e844700ca018c04280c902aa3e22031c001028601340628039088e10f400791b504ba02d4028800302fa036c041806301d604ec291801109b60472031c30300c62134211856680c73e8c0a79014809b00040268063015605447eb40ab80c6)))) (q (q (ReplayFast.packedGroup 6 0x3463e6881903a20e841cd839502da0eac06883d300f60c541714eef9dce3732774c6810cfe343a772c3771bd53b863408a4e9db30d946314ed3842e39fe196828f1c6f018c1734e1f86e62b4a6f6c6010c42448411183df220a11ca6d7c37f150915fe2bf84bf1a07127473f847294971f44890482589d606142c3457f897e0e84525876919ee15fc6f68d03104935c603782889a0719fc70f48259dc237b22bfc7690e661bfc1a3875d0afe209267bc3bb0ec129665f486811859292e52584e31db212fc76a8a591cae3ba252cca4b09c63b6425f8ed51cae3b82525c4bf1496296433f868b19d9296667486811a89292e25f8e3707421ccc77283470b1e292c29791589497296433f8cf70d16292a67bc67f0d1633dc6828eef1a3929666818d711b9e36bc7778a589a073b4c3408d0319ea3444777c1d11ddb16b48a94ee59db212fc7728ee98cfe0ddc773c68b1a353b9676c84bf1dc338e41bb86811a1d3b6625f8ed89dbf0fcc4464edb8e66146a734ce69187d3b667688ed7985a1a2c5f64ded9da237b276ac3e5094a11ca769c67f0d022922768c6810cfe2fa271bc3a10b2a060c2c3910d0dea13ac1f582a7035211cc3b880bb220a023c71b81b29d9f0d946364ecb86e62c32764c36519013b1e54b836b17a13b160c4910c9d870dcc50f40938356024c10782de812706ac013809305c53afe89f849a83531ccc0d44ebd8e5a1bf275bc1d10396279a75ac1d120393ace07f8026940f0e045034eb186ea27e2757c6e90ea1251e0e889469d5b178c891872080bf14041ef805e9ab716b46ad4e3986ee37326f9c59d09ba161c7568df301da38e2756c46308ca13740c181851bb6004c71c4911922216b44994e39a266158c08b4ddb830a0a9c1d08ddb004e02340728e389d57226472c4ea986e62c9a753c37f150d3a961b98b2a9d4700641164ea186de323a74fc16d03653a761ba8a0c9d3719fc6e94e9986de323274bc37514093a5627280269d2704d46504e9186de2f02747c36f17893a3612586409d17075c08e417d896605f2744c49d22420fb423c4e8787761d920e7c8811066073a742c0e303653a0e1c089909d030cb41434e7f87da39f61ef91209c4b07e47124e7b8c961faa73cc6fb0a4539d620287da9ce710143124e71842e1882737c35f1cdb03c40c44e6987662f32733c3f10fb5399637684f29cc3430c89b849a9cbf0dbc5e34e5d8faa135c29e81e89cb7085c31248bf8b561f5445f8e598e1e1a5c3a64e578aaa148a72ac0e50675394e1b98365155934962d585ad1a491f5626b87d49ca343fc37e4e4f804e393627386fc9c9716c46b44e49951a0dfc6134e4789ce04dc2964e4586ca31da721c37306ee2c8a720c37f151d28461bf8a109c7f44d44294e3d8cfe334a66bccd7187905060a0816a9c770d944764e3980860b9a71bc10303c91d8e3b487628cd317fc34c86689c6b07c43114e338fc61c843858c10891f16b429883b103a2123a718c37719a538be40788870fc538b62988e2b83a2075424d4e278246143a712c1f10c4137f633f8dfc990f0d946434e2186ee0d946484e1f86ee0d9464f4e1d86ee379270cc361078d385e9358c0a9c2b104411186229c270ddc6734e1186ee3782707c3771ba1382e1bb8dd49c0f0ddc49b4e0586fe2a52700c377124937fe1bb8dbc9bfb19f46e84dfb86de28aa6fcc1d312790ede0e885e9076e06526fac43b0c8137ce00a81869be303b408f4ded987a37ae1b78bcc9bd32f3c1b78c40938b14dc4e24ddb8546030a6d2c3b524ae36768ee874e9b3726641b789829abf0ddc5324d5186ee35366f086851b99338618586ce99bb14f42988c0e99b30dbc5e94cd786fe2a4a667c53d0a7e2662663ccc7185a19f46174cc78d0a19fc61d48858432221234ec4a90d3933162718278998312842ec4b258e162c92414c38110511f7e2c987de8fd31c0c3f4483d86060b2a3bcc76b0ef10bd617a883c85f7165c17d4cb98b2a32e2656c591195915ae187856a866f036419b45b98b2a16e222dc76f08b51dee39780bd00a6007c39880bf08f201543bd80588aa31dbc2a847ed8ed21fb2497c03d125d32fe336912c997b0c1c86e4cb7996e32f404d423988ea11cc01283eb04720ae265ec017003232ee15a80c108e532e60c18588996f02e405d82b5004a11ca656c183125532ae2b690f4995315242804ca18aae14aa64ac39f072931ee0f7825698eb0e7c1cb4c6b89520c2c33786cc98ab12bc3ad85d6847f07b411f4c4f89c617342914bb18b9a0f6a5cac76b0ec12e3e021811e97170e041bb898496fb2df45c586870d0a342a5c5cb7d1b961a2c68c4b7d8cfa1a0433f8d0c96a32dd43448d50964b14cc26a851095fb1c5438587111bbd2aee300863a956b0dfc5654a5f9a9e0fcc68b405d80560172031c0d300c5291601c80eb02b60462514c1f1045524ae26e85869247183401349198e0e434c3a6469d8cde1a72040c1f5224d0176063808100b9245e0a880cd00b921ce1d28872921f183c233867285fb166c1d482fc8d9707bc12d46c98d920304365490385560b7a480c5350a7214ec6a048ff9206240429b88fe920714f4299890c91f3135c27841d590660752478c4ed0df923a63b487448f5716dc3f287b68f17015c02986fb0a5909863c58720810f098404341498292) (q (ReplayFast.packedGroup 6 0x41c0598e011d670ddc1b283751361321e2cf83a3190d3aae1bb8e8986ca0dcc5574e61a662123272ec183074619a472bc759072d384606085d29c030e8c6ddc3bb1d9532a61dd835e990f3a24643848c91d31c0447440b38b3e02cc26e8cad0306162c25385d91952103c68ec3df08e522fe38087330c0e1bf2059c0b3117e2edc2078d0a976f2edc340868316d92ede5db868f1a392ece26d8ca8944f2ecc34086830cfa2da245fc409117e02cc1bb8dbb1bfe289c6d0ce011b421a0c5c94e018cfa3be2513c1110b56289a6ffcf4f0d0619f45dc4dbb8b3e0e8c39983471a1635fe7848f06944f003c51391209abf16b429b8863114d346612586010c7933f65c8868f19f9298e2b08728944f181c3028eb2917f298c51388be9a17167c24683a3190f06845a8c8370c49298e6858a278166298c1d1859f144e2d425c1c3771df9289e399834706ee289a5b3c4090fb5298e39983a30b3e0d1c1a28e0114c52d4639983a30b3e0d1c6ff4a638b3e0e8c3808733081e123404891210c4a1bec41b817f001102ce0598a23894e175a059c345016519a638088508b6b0e8c38087330b4216d2059c0b300be32b451186690cfa1a045b44a238d0602ca45fc6830cfa2e723f3c36506ea269a059c05f01662e923e6c3bb072d15961dd8394876f15b4394438f8a5e1ca211cc6fb0c7902ce02f8bb3080a017c0598565071e017c11c83b716a21f343f38689144607441b287d516922e0c662811a8fcf298c0e88365193a1f546bf8cc506ea280a3eac5311dd9159602f8d0a871f017c1db91150896342c5a887cd0aca0e3c3448b910b561f543ed88111d562eb21c7cde11b4239846bf838f1cad15965a885650d123d522b2ce5d1b4108e602f8239016702cc2b286891c8515960598e1084730edc2b285951c32022c11c456580be0edc6858b510aca1f366f18689176d15963ed844b0aca1a245c888bf175915963ed83a3089636846eb85ab0faa1c3c40888990ea211541d58ecb19390ede02f8ba51a3215943e684090b221374280852f00be32b42c3816d01660edc6af47cd86ee321a2b2c05f174a102402f8bb31a3213741bb85650fce37922b2cd1909ba1644280805f195a161c1bb8b6702da159434487e7176915962978de114c636ec2a585650f9a35fc501885d0f1316b43c44dbb9bc2298c2b28195039a280a5b3c4dd1b7a1f9c5b38dba9a33017c1bb8d191749321e6de876719ee321a68ccd19081e3b5e1ef84769a333b5c5d944cf8e1e1a5c2d684ce97672ecc5b3c6870d122d9a5d9cd190d1e2eca7a7cde10d122ed2059c7db01653be63448b909daf16741c785011dae1a242b08bb49daf15846f04d0b9b761a245cd40b38ece1d843ae83bd01652e9668586890d0a2e92685cdcb0d1a2eca02fc05f1e9d0f3e86883ce80bf15fc38185911dae1db40d48ef900be340c6854ef99dae3c8c2bf4ed7897e017c77c8d031dad3be602f84bf1a063be27b3c7330fd1356e2d58d5a80bf15fc02f8f658eda4242791c4dd0fcd3b8618086e69d973c8c1ca4df38c1a1bf26f6c5b10b5635b202fc05f1e9d345e1c08992950b0dfc54448259d8a03b48864805a21a44641cb47c981820f1a334c40f1d11024e2d88d6680bf15fc26e85910b0e05b44128cad1d962a14049805f1e123b84513870303521da46f683a10896452c3e487c3100a43443408d231a2e1a64334866105223d92513c6811a0d024e5428ecb0afe13742c88587104a11942318a2711ba024c3418b3c944f15fc26e8591195a161c2318465150a3b2c4128a270742024c6f98ef306e62302513ccad1ece1a0c5134f678b22103c26e84c30a0214bc2c3816d076e3d9a6edc60704161882049c3a11bb6024a542c4bf06ee15fc6568a851d9537b6462820f1bd93b4e303820f0c412a1634086f507420dfc7698a849f070d945a6405f893a11cc012801f0032045c2af805e9c6b38d415a4f7fa24a1f8a7bbc32d05cd3dce26a8d629c6b181c71a4e4386ee2ed266bce4319ad3dc61bb8c2c90a31ccc4284f6d8702266a7b3c683173d3d961d583949ebf1a64387874c9da3092c1ae4ecb9d963b427acc37316013b4625f8ed09d9712fc7654f5786fe2a6270ece1d187d3d565c88e5d17353d4e3468b389ea31bcc31d457f8afe3d3e25f8f4d893a11d27a2c5ad0e993d0e1bb8a40840b1894310841104093cfe33f8b748aff12fc2bf408b8746164c4128463030638642c386fb106e0e5c311830908220ad4045801d0acd3a2e2c186fc85e71ccc1d1818305e5022e0458e8b0365399673283489e7b04d42934f398d062ea2799cf1516721a346164f2986620ca40614f2381020d7278cc1d10396263a78ac67f0d062cd2788c36519193c3e7818d0a9c330e8c18e457f9a0615fc70c8d0a90930fac4244f0b8e860f6a70ccd031c313c26340868316d538662bf8f02997714cc29e8d66996f0dbc59646f58d061a045974239997632dc040823885e7161c37a8744847308e41d181830b7206cc060839705e63862685cd0b0d1a1a2c5b34d0b974a1a3c6854f07976a1a3c68d4f038d0219fc3418b62997700840118cba9dff2ce43478bec9d9f00fc04c4e919d223b3c5ff4e9186ee3a4277ec36519113bee32387ea9df30ddc7774ef5849618fa765c3771dd1392672483771d953bce196821705bd) (ReplayFast.packedGroup 6 0x3f961048219004d2e4600f8fb90cfe1a345c84fe18496182c214863e9c3b0dbc5514a079c8634145a88a070cfe387266cc37719b1281e082867f140d3f761e38311061a1902600c3771801390e0048b511c863e7a7edcc4506ca329a7ebc4e50a353eae7d58fbf86ee30827d5c009020a36ee1c089e69a0b3eac6828fbf00120e8c6dd8fcd86de2d1a7dfcfab1a0a3efa7e5c36f06ee2f227dfc00907461a0c1b78dbb19193ed61bb8bf89f5734140048b511f3f2ea43418dcc9dfb3bf46134cb786ee32da747c3771d1d3e3603784489e7f1da435887ed01b61b9a76cced917e13b267648c1c96970dbc5a54e4396a22ed6346867f17692c1e3238655160d34166828b510d1a19fc7218b389e0f1a3479f4e258a8214cc4ea4d058e0a0024682876910a23c3a682c009161133f60ba87e10b6d332e21786408b5f1c4426c85b10b5e1d42643c36d131d2ede2d2845d88ba1d425a8c00916a23c3a5d2c42f1d192dd61b28c9296bf27ec1ba8c3296a31684004873307460d1c584cba50cfa1a0c33f8ba695ef16ac2d68d6082a716ac0a949d38b5616b44e949a586ea0d941b98950926716540c18295126338942c5491b86ea27da488c375120b0d944d2401f8746007a11ac5ff0e2e1a4c11a863091fb1744215852a91f712c466548eb804a13b2468c02f0865228e29385290956175a43bc56d10cd1e2e05d85d880133e7c004401f83063ed2004c0091146007c3c586690ece2342004c8a3003e002443b836f11d5002600f878b0cd21d9c7df800891470e8c00f878b0cd21d9c00487330b4223a46ff867d0d060e04082897c8f171ccc1d1801f144e23a40d18cfc8deb1394871459f83e21ee215ac37f153907fe10d87b88117139475e401f803e12fc045801f803e1e2a059c10513d5007e00f84bf003e022e334808b0e361dca048c4e5084e0fba00fc08b0e360024059801f1f96241448d8fb91265007e05983a301161c6c004810f1f9633f400e801f02da0ad464a83ab1146024447e890909ae14f40f48d04812316ac7dc883511f6224c229884503fd022e7c683a30b3e022c6118105032e27ac1be8b088117167c7c686f5080a024404588d1801224c47df46f58b3e1bd400489311f951bd65af80b31f1a0e8c513876d0bde24447e58c3f17f6302c67e853102da3c1c135459f9f1a0e8c2cf86f5182604140cb89df06fa2bda37ac59f1f1a1bd420280910116002448e8fbe8deb2d7c2cfcf8d0dea234404884052242181c3028c870b3d23463c586f59f1a1bd42028669012232b4045c3a316a24484312817f0c0a23440458fab11aa003a37acbb70dea35fa423c6811a3d1bd67c680b30dea211c5ba4fcb8746043c0458cfd22423f2c3104f9b894e11d2423c105108e14bc29f91590cfa3e6a7e5c17f25113e6e34089c0908f3e6c0b68777108e44f48a04fc789ca1bf2451c381020a228a7dfc3a319fa05fc087808b224218841ff90e29f7316ac26b853d22a2211c44a8777106a05b41d58c749f6b20dc3dc4c87990e0e8c886817f0f723eae1088fab21c53ec689a85769f5721b401382b5017a0f1c64a4f8d868a3e327d1c5ad1cb13e3600487bb07463e340c18cfc9f3f060c7cdc3a319f93e3e1b28c7e9f1b3e3451383a301223e3c20282812242321c0458395017a0f1a7c7c091080a4484436808a9f1b10640044f8b86ca320a7c4ce75144d2446488800e86af44341ab83969f0f10343114f8583de18fa7aac76d0bdd3d3e2538472801300247a78eec9dff180477f4f4f80120ddc6bf4f098c02188a783c8450eed3bfe217863a99db10bc31f4b7599da1a3c3408b7499db33b43418b5a9ddb1bd477f4e5d89ae15da71ac13506c5341626b90d699fb38d441b862097371c0430086fc96bf33f4340868316bd1dde26b87768f171e2c340868316c11e2e682868f17350ab610e86248117181c3028eec8013022c00482ad0b9a16e2156c405050219a4004808b01220ab489083a30c0e0e5477687590f1510461b7837f150502462d080190122104473048d182fe060c3038605220a23447764009811619a43b984050011395e37885249c6b181c4024d9b9b1e135c6a048bf86e6258a2bfceb31b3500261d18b510166060c874817f0b421c04399857f091a024489086250df61e2c004408b8cd202cc1d188bf0306022c72b88bf01663304045c08b1971389625385d8917f101445f4c879c4a0ad615a8eec917f02cc14088bf0b4200741408c871cc132b625f8772990f0e8c0d08804917f16847308c87012222fc77642ad9c6a02f41568eec990f0e8c37d84ed0c4605fc41b40b3881202ca2cfc8d71dd902ce1d1859f0166321c26e8cad0306173c2c58e5d08e600944024c878e660e8c2cf80b311d2321c5134d0b93320db45e840b38b3e02cc26e8cad030614042c584a70a92176246cc63f0c76092436740b38166167c2b0839291ab235460f85a7182123562d685ab180502ce2cf8bb3016523462eb878a856b02f415a45b58702263a088c111131e14ec60241118a8614dc4c540b3822202cc51344778cae193c61b41118b6a02ce2ea80b30fb6342c89086070c0a11dc07f81110226009c88280bd11aa237c46888db11ae236436985ab0d32114c85b4d0b9a16044c02f4ef989b63af2776c3a3004e05fc4024e018176174a059c0b30f76))) (q (q (ReplayFast.packedGroup 6 0x16442c3805306ee3ebc45b891f020e06747e788ad028b051480e4faf8036004c7d74fbd83c605aa7d9c00f1243248448948b586a2006c00985ad11a622d47d7c191022e014c02890f702d522d62d688b5020e249e1ba88a0924b1f2c8a5492186ee234a48fc35111fe14e408388ac921b224c485c833093523be1d6925e8feb0d043fa48e783060e8c1cb48d782e249fa1b4c36906f6227a463c14b113922be1a8891f0b5a16ac48548a1915e16b445048bb91ca16b447748a580ae014c27185cd0a5914162b1911a86a30d444929123117602f405b805500a20a3414588a50672084c28248a580aa448c45d805105160a3419688c7114a1a3449048a586a2448c45d821b11491e0619f8780914b2494282c37711ad0d46473805500a60d4400785a5124e243402b8faf0a0a3ecc2b691371149239e43688e7001e1694493890d06a2015c02a850b0a0e0494892904c86a3447c1aa8350924f15542bc4351801e169405e805700a644dc452886d0f76239c49383510ada328448683c70a0a0ecc7e0435190da239c3dd80bd00ae014c1a883c71f7944de436836d11cd1c8e3918720a25f1da43af512d81320b9a895c8331119059e1d08166a24f0aac64a51258ada2292891c36b223f21b4473511b88120d4a47fc50311fe241c298892496a31da45a85023812a408a7ffc5951ffd23a639688e892070e8448150b38b1e42ca84cc59521310d4e2c8835282f7165c0bd4619804a1862228c07508a144662f084590ea1445e1968213051d444e1d282130699443e363875ea217154c3bc51079e7e1ef2881d1211bb61f42880c3a50e8943ee1c089aca1e71dac3968744a1e30c6c1e941a78d6e069a877c2130f7143ae26b84f3227e457268dc1d10bc5211e4238de10d0e346a423c67d108d17e62fc87e2a1cf16ac8a450df826e22f286ec13706c1436e0988360a1af09fc1b040d381a6026a200c605080244824f2c9e520fa0f448034e5f9706397a5c8c57f1721434e12383c4a18b16942fd499d87622672861c4d508c537b635486b5057534966f68d251b1d42fe30386209cfb13941f74afd95fa39f2820c2e505ce0c9c15d482990520ddc8204e1f9c3e2fc285bc1ef119142ce2df83da8f4b1e9c3d2879ea15f1aa433a50ad8dd61d42855c36b1699428e39f86e6a12b1cc484a4b3f87660ec459f50a187620e2a0f2c10503c942660c08e88a12b138c37e508b85fe0c1433a508985fe0aca5cbc6030c422e5c53dc04722410cce8ba830306651e968b78a7b05821e9209cc0f1027102a601080a8a10f48f40d9508387be009a840d1a900b141fe1f58470a0f704ec1b046f58e021bf43808e4d0de941d645e810501fa04e2839c135119241c61af906d861a0952835c3110da5419e67383ad194d41861bf838112c93dce1bf836f1561007e00f8f731a6d417e07e90e2a0af02841b0505587664b1a829cc0f209f0dcc5794ea786ee3a9a825c3b1196941261b0904581e61bf2821c37714d5400e33c86af05652e8607e8026972f180c33c928f0c411fe602087f897132e845cb85a71711400618782549ff70c3c12d4a8586ee2a126b1d1cb06b934962d68d6293ab34944ea4f6d8302162a48fc927123e169c48a4f57921214c448a4ea59eae0ddc7524e9d9c9a1f426cecaa30b562a92699ce9d06ee3db254cc3b11b3a0e324f2c3cb079a40024efc3b1071126ee1d689ba93bb0dd454c49d59a4e16c469949d393a6277c2d889d4917f27942d389dc85db0bb41e583d120110bb683f83cd2005021e176808690533fec41488bea08320a41bf894ea07f40fc1b5836d12c540fe4d8837d155d25461c0836f06fe254281ccae306e62ffa79bc3b30762314a13ac27504f609dc1348f3695072694541836d129d40de07786fca05f02ec0f2502783ae030a7abcf571889408e2d0848c9d8f02240d94e8989d6161a73ec7091af938562088e148cd30ea4155831d0c060aac33a8679095219a473e84709c2b3a2476346e198820c7c54b46698c060aac33c8675075202542d086691c2a1f4c23382e5060a1b8410b820f067602dc070802702fe06ca208c3770821406e2748472a0330ddc59850178a76273a5b7cb6f0a6615044b84b6f96de14ec4b7501396f22e1c29a897ea01f04e4294500d8e0e1c2c6c250058c8e194461b457f8e360e042bf4fff8306162a7fdc82913313fe605c83c69d3b3a7462244bb897603227fac377165d3fc61c0896c9f5719fc7724e4386de2d0271dc3771885373e1bb8bfc9acf3f941a6474d9c762372231c7110a1e1d3200ec3a30012060c402912f003a030c23185c119712d461de86b90ebd02ce3468b3c803f135c26c8d30801302cc004801f16a23eac6d94d0593ce14ec6b3401f80122d440598e431b9a3dc4089800916a202cc7218dcd1a0a373c6a2801f1b263ee47b8401f9c8602cc0048b511b9a007c7b84fef8a6e3fba78ac3771865390e72180b300121a0c1c0897706ee041478a4fef8a86275a4fdc38113f53fb665d8f398a6e34a2721c0b316a2002479c4d0b8dfa248e3058922940f1834122863e8167390c1bb80b2907f37cc01340b3940e19fc6118e43070202ca287c83f0a1d281e6858a069ea7041c5fd4a07940e19fc7a94f078702259a759c06f0515342e1bb8e4297233acc6854a078226390c5038b911e0d) (ReplayFast.packedGroup 6 0x479e01e811ea3cb011408f502580aa3cee25c81aa9e630ddc54849398dfe1c1449c4a179af61954576493986c2385244bc6a9112d09ce139902504f63cc2139c27104e63cea2baca17127107a626b81e90ae9285e0e981cb142d24e64ac81d11271478e26c850ca3c3422c35786e6a3bf07448ae51cb8c021ac48e5863aa3bb10d489051d988121892461c6fb1185475626a853309e5474e2cd90f2a3a310245d951cf8e3620a28e6c13b06bd472e21a87daa393092c14651c789b6151c29451698c1245a22c6c4e30b1947163968df2814b008c27481870149470e0138185072d47063018023055605cc53a839b09520614238490385560e8448191bf85ca035c04c51bd874a084c16f51bb8b9a1d726fbc7b90086460a6f7cdef07a237da8d3d1a713f146de1c08377132146ce3798ef5885e3bd28d6c64713fd46ae3808705200a30ac3258c2ea09f0ddc82751a9885614a28d3c6851411468e3428c40a3431a144cb519f81b212248eb519b84b60a128ccc5d1024d272e69d8543139527a629e854113d1465e29e854113d9464e3458c62a31f0c3c146518d8d721b9a8c5c329048e0a328c4c54113ad27c626680a093a70dcc61848bf93a622fc4f851878c1219d28c1c2ab056208aa8c0c6090d7619d28bec70306c241243f4813aa2e70eec768516d824202928b5c2a7073545a635d863aa2cf088446251638b3a103c2804cb988d232e28abc6bb0c7905d602480cf05d605d28a9c4db227f04d4294450f8e22143c3a8481f89aa1c4493585ad0a62143a1fac58f0b360622069c74305c501e61ec8079103e0fd201bc03701a544e684083df00b108ee26d823aa26f165c2a380450a010e261da834107113a2e3998e8b221942be30490ae9d1303b474451258d52019249fc94b06de24fa14fc0df02b6028c075827f053d448e07185faa23f2c6c88f8b15164e191458e4b1ba2462c6c589864b161d2c6e32386511635448e32786550cae371288fd11f1ba219346e3511f8c92194c6ee511b86221b3a888c14702a2055478d50b781d204a282cc6a3056541361c880029f331a8c89441b983723e623c3d16d0f0d347624e8d1ca03b0d041c55013931e262c2d6899a85a3498c16881fa84a707d418382529feb03c409d4ff1807244427decdad1a8614f46e34fb3894a0f94219494383a607444a14faf88d202927c8c58f0b86161a7abc36f06ee2efa75ac13502d52d9618786ca91871ac431d476f8ede2dac4618ff496bb011c117476fa2761dbc5b0876d0f762db48a28b5d16ca298c5ad4b658b5a2da4298823d10662234513868507e217b45b148c391862d045b28b6b0f762db475a876f16c20ecc394856d0aaa14bc4b68b5d03a6126275acb6522762daa670c21b069a30e639f913a96cb390c461cc3916d6106489d8b690e7e0d344618a6f19c219345b248c398722dac89d873f069a10645b488c3032e2d8c3228b651fc2092c7f280eb06c130e675a8f5716ca192c61c4f579d6a3d3c5b1865118732da461c8ff09e9f086c4624eb594de193c32a8b6516c62314670ca6f1d6a2da420c8b6b19c23fc275ac8c30cae194c5b58b63042244ec39a87db173603bc3e844318c1610c431f4ce18c9e33845b24e2f89aa14cc71784f29c0f42dc8394ce1918619545b187db118a0fec07c90e2987310645b588c316e22d8c3238b6504963f840378361051604c47f24b718436376c876862107c601145b7c0f9004d0fb637d85870b160fb47a7492b8eba1734493c4a708e1247e48f89750a7a25ba490cb79173e14fc4bf491f8a8615045b8491596de404a28dc7050a35225e304863c8fe319843f88896921311bc2c248ff8c72112246fc7b3050d2376023908291a744e42bb48c780a60e5c0788026916b1a1c56748af8cfa1a04568489d99320d9461c4877855e0a8c004407d81be014403e47bf860e030a15bc2b7056607e4339474d8cde3382242c0d9093a121404c801908e10dc63018e7086d3180c33a43678d561b9a1aac6ab0ce905162c8892a823b00ac0a2805500a60ddc1b2836111d900ae08e88770055051643688cf023a00ac1b7887711b90476015811d028a21b446741458056047444e83710f76237208ec86d06d204741b387bb115904763dd88ec80c3031c030402b80560154029837706de0d8446740bf8c1205ca015c02b017e244c00d80130ac215b408e40bf86a202fc46e88df0b5a003a05fc0bf06ce02fc0a28351001e21b445d414591ba21b41b388ec817f02fc0a2805500a60a5e1b0874c828b15b401540bf86a222b4450800e805702fc01588df028a003c703414586a2249c05b805300a2247a05fc02b122a237c1a8805500a6014400d80131eae242408e849b106621540b581c90bc60d941b088ba805702fc2ec83510036004c0a2811f023a22bc2d687bf001e23fc0298fcf00aa41640a1805102d6099c1aa819d034a3fcc7c880c700560a5a457c8d300aa014c1b0836511c905160a288af001e24840a288af001e02fc2ec8351016e014c02887bf116a231c456891f820e3ef2463c53902963f3a45ac3770f7e003c1a8805311ba14dc7e788b51162041c46348b586a2064475a414586a202fc2ec84dd0b22161c45a800f1f661efc48f88dd0a6e05144588eb5a1ee3ad20a2c0531f9e041c0ce81451139247e3df800f09ba)) (q (ReplayFast.packedGroup 6 0x175472b8e270a5e14dc8ac8c3c9c4f12ac93f85030baa395c7138bcd06de0db461e899519571db46554e27a4fe308c2558c3f0a06175472b920f0ea2225440e8899102639ec8a392291a3628d493b927f0956140c2ea8c3f1cae483c3a88899102639ec5ee9147112a2074449880702da0e2c3768e26a4ef49fc2ea8595126148a62698e279c4e0d7a73dd27f1846346c51a859511b639ec49980090746060c0e484e909d648a488682a7004d483e61f83ab079a0ec47348bdd1cf6215c44184190103236c61e8cd707023b444ca8c351df630b41568131030a02041ad4e7ba4fe178c6114e57987e49fc6118c3b251a39ec61e8cd724f60dbc5f68bcd1cae21fc868926b1f460eac93b4e7b987e39ec2b6856125122fea73dd28d24fe308c9078e7b17f54a3693f8c230a5e14c49078bfa9cf7178448588549caf39ec3908e5718694a2693f8c23132a074c3ea520f86a6102466344aba51a2654605920f251230f46f5928d132a302c9079289187a4a4c297927f184614f45fd88db22a612ac17b88c9061a457a949d28d132a302c94992911cd14a4e93f8c23223230fa948c3ab05ed4a369078381083230f2944c76d0ab1483e6059289185a451461e8c3b187e49fc61188db251a30d49078697123214f42a18bfb132a102407d810b03b64482946c42f0c0221a431d830f25054a2e12781faa5131a1461d528787f2140259ccc3b0d121a1c6638b3925022fb2942c59921e539be3e683bb1cdd4a0e25786cea503085c739527fa4fe12f45f64e578ca239d4616455f8abe395a93fc4c924f71a1c61d486f801a21bc42f4e578476136c72b8422a4f30e0461e52779da230d221fc703087d3f6e92c87b3072937a66f4836506ee328a66cccd91bba1a646f04cd98d2a1a5c6ec48a999b23f6a349cddf1bce1a4c6f2407380e6012406388a8a4eb0d6436c467b82122dba318c5ff0d3218c219ec0c30b9e1b0419e873d0eb90cf62c4858500061bec7438765067a19ea938c6bb00c949be17382e107424c9a936c4c90add49a64979100a2db11a48b684eb0232011401e87dea4cf19e4339830b0da149962ce8500815302a45c74e579cae17ea807c52901d6403a11ac64d0469498e19f8348a4b70e8c0c18804a41b0d7c1b0830d24194966186825aa4ab137c27090e309f6482a929c171203949461b98a7ea49f1734926c4e30539491e1a6810908bd491638885ad223112662988498a47b418c37d8fae9dbf14c476f523998162f74133c3b124d5097e133825ea46f093c1b05235865a1b9a919c5fd0e2a1bba918c4dd08d245b201fc60320c6482c3ef803f05a60b0a2e4c5c90d8a1d722dec5270a4604dc2de4835906a45864498807108a4582917c01700420462916c10f01fa248a479c8f30ec148ae18683c0a45300f40d952278df61882912c621223d3a560778e94a0d70bc48358394907f146c41f5221884e136c381840b08721e0c07d88c92286009a90fc1210e9548760ed82210c45486e01e8098a3e713ac27490e2a2071c1484086fc9f4f092c4644f358aae113a77ec6ab225d397e72f8efc994f3cdc65344878d1e1a2c5c642738cf20b94254848684d334946e1426784d209ca12fc27304ce097c79a4f8d804a0acc15c830b121d3e1e23486a48a1b18a42864f7b804200541154f7783b6188a7bac2ab07420b921fac3f521e53dbe2ab8f8c887f1dc421f4f2d842a3dda078c0f106bd389639787449b531da4194918c855b440c6ed81db0fa20ab205fc6a9017d077e35781de9b1b437c0ed4d8b8c023e1a6c2c34d06be087c09b80269a6310bc4344d278f7245d24f4d175014124064808d310a82150c69349cb93d2272a164c2c91ef63dbc15f8f749a6324046b689010a7e34c267fccff0d1636526aec5a71b09276e6ae85ad1b15271e6c68af71b5127164e289ef13a214c44ed49c5938a38944e349c58a7a271278ecf1d1f4e052c7964f1d82a2051c78e40c9a3e60322907cc350c9630ea888c055241d055e8888156a433136c8b152178e62164c880c7052201485632a8ae8a4270aac33c506388d219e2815c73d20530b0c24646cb842e23122f3c5e707661b2a164c2c920c60b1481542c985920b048144299860a0a62908c6c90da212a433c520f83de1572906d14304a9482e3018622a41319bc99352078c6e1bf2902c0f106b202021cec6350df90206430808107391e56884879525d1209e413812c8843142c21046398c7212b42194ef7a28a2a8220ec0e11ded058613d841d02c24ba22aec8650ab9480628c8ff4a3fb1d1c2dd4d1d890634728f7d1ef018547e619880df051d47de1a691f5808604628dec38113e5419e615837513e53cee79d837507022fc25b6c68d16d9382e7058c3296db1a2c5b64cdb8d1a1a2c4b64cb38a82150c69c4c9b865a46f23ccc5570f312ace57283b1156531361d88cb296b3336c1d68c9a969f324c1d68cd4967f0ecc1d88c4a93770ecc1d88c4c8a2b145437e499d967e2d3c1d68b588d9726ec2f342598d9609622f3c99d1365055e0ab8f2b02963e920abc1570bcd40960ab8f2692433cdc83346cb8d960a3a48fc91f12413cee4e18377130d24e68128f3b1271297e52f8dc692730cb449c51f38b92049a8f8c7af24060bd28f7c4a1024d3cee0298f3aa3db0ddc54751eb808e1052395c0c70e55) (ReplayFast.packedGroup 6 0x493c53443238ea630b41918c8f194a19fc9278c9c985b138c69088ef8b9a46ec7188e0e864720ac19188ef0b9a46ec534c7611c1e313c18886330d9923be74d8de28647138c92783231f5e37045348ce5188605b40e888ef02ee06523a9c4e30ea6169461647538ea6224c4038c971c2e11a466383651c73323c33f8c9c9c2f31841b28bee992f138c2c5816d192e2f7c1b28c50992f302c70b475388aa31846478c510cfe0ec464e87510ea611a4387869100ca325a60ccc1913ee19fc5014c198d0a19f44fa49c1937e1a144e04a559eae3b624f5c36118320d7a1ccc39914aa072c4f54d1d89c642541af860106c230661e28247241913de3a18c1923a213da292c9ed03a2252227bc73f0bde3064343868108f613dc71c852f07520e941d080811a3a14bc2718c4117fa14f461290b30b7e00c429285ec9c7313dc60c868708f60ddc71c884706e23aa271cc52f1a3b38e42e587430b9a16fc31781ab0e7e1b9c26681df07520e8468e812107d934763a183a90742448468e921e9c73138c1d483a10e860f6c01890fd0a4a4482718c8030b09389e1b98abe8f27110421a88bc89ef13dc1bb8e2689ef3064343868108f61cfc76984f7042e0dc43128de1081a0cb419b926f0dcd13de1d086811832389c7188b2315c62afc0b485ed067e07f41f884f70f260d22718c3731c4f306434083a50e82020430190949c2f495c5e74e0f89c63af2611c381132d306661183a51b52155c60c4deb9c1e30ba6d4c73f0bdd246e48d8c2e987f30fc547837512b530fe1be837313212d3e28c803107b52cfe59f8b4e98471cfc1d2868b0d0e308c61acc2f06ee0dd46e8855913ed308e61a85cb074a16fc2e6862f03561a2c3408f55187a1cfc61186e6987b38e40404c3b82ee302a492cc0b124a202a61ac4e30e860ea41d08c2d87b600c42934c23899a077a60cc68b17f746dc5fd4c0b8762497a5fdc9f906ea30c25f6ce3117b52f360c3858a96730ed48a44afd9a4a36aa34dc0fb0216009a2afc5970abd18c6071869a892f1c3c3184421892e10820bac7111e89029623280a480ef01dc0ba487d90fa1ef21acc35924550a6607282988f4b46bc3d24a9382b63fc251ac60922ad27c62a691528e9b12a43a647bf80aa1efa46dc71b11b517263b585c8835f16440d7499589b644da4a3c739210d21f643e8f3e91d31c1437e48db8e0e2bf242bc951207d0bce2ca82f2845308a411681f101a51fd606a91d68c9b3a3c76445e38086453a2dcc301059512ae0de90b6879f0c2c33780dc8017002c0a0439983a6251a11dcadf0caa3512040cb39187602041cc91990476193461e88db220e30d43278a931b52457a1ccc64d187a0e642d28e5719ae42f44ca808104762ce461d864d187a236c8838c350c8e30b407d82ac87332ce461d80810ed2236c4f8875c8103193461e927f184630fc25580810b5a16ac3fa8c0a8103193461e823b0e3e30fc1cc927f1846020460585e30c9a30f4383885321a20dbc3a88bcd07024a22040cc3f073249fc61185e301020f3c42940818a06193461e8c3f0e0e08ec1cc927f1846178c42b885319ae0dbc441881d21a22f3491c8f451da2020461a8c190c52478a11dc64d187a49fc611823b181614dc4748c3f0b5a16e2474cb3918761da43268c3d0476302c385927f184614dc1cc8ead0b4a1d843268c3d1bd60e6493f8c230c9a30f411d8c0b0a6e1c2c75685a5167230ec46d83bf024e23a211dc64d187a28d459c8c3b047630fc8cc88db06de2f341df88e991d2030a51ac23b187e2ce461d88db225e27c626681a691d32ce42668c3a847749fc611864d187a1d1c11d84ab0b7216ac3facc1906de2f34271838104f2265211dc64d187a12ac93f8c230a7a150c5fd8995047637aa2dcc64d187a0e6493f8c230fc6221c40985e287332ce461d8399185a1a2c25f8bec873349fc61181d1146a074c4ca8f530732302c59c8c3b24fe308c0e88a350c9a30f42778e570b5a169c61f8c190b2a23a41d48e2687332ce461d85b924f249ec61a9229110e204c93f8c2303a626540e88a35020e2fec70b8833073245542ab91990ed21d7429386b913e116e693c927b186a48a443f90d124fe308c0e9899503a228d40838bfb1c2e20cc403864d187a30fc255855707323cf45e68e6921ce30642ca85b90fea161a1ccc4d30df60e6293dd27f1846074c4ca81d1146a041c5fd8e17106649e459c8c3b0c9a30f446d91070fb612ac1f8842f0aae13c426985229c2f49e493f8c2303a6265459c8c3b0c9a30f446d888111260dbc9148bcd186a441c61f8cd7079a3e9c70b5279a4fe308c0e88a3503a626543268c3d0a7a3d4a914d2290c9a30f493f8c2303a228d40e9899511b6193c54980f7055948a659c8c3b0c9a30f446d87e30fd630fc8838c349673193436a8b3919ad42f693c864da2761d9c61f876d18760e3c9148b39186a1b2454986970c9a42f42b6927aa5134a444ca527b86fa26525eec4591a351fd63fa8bdca45348a461d52778b4a3ab22e7c5cf024d48a666386871cea2fb272bcbfb181649fc611853d1cae178c907c8551cf720cc8ea4e578e36335c59c927f18460f346058bfb11b6395c06080bb08ae47bc61f4e5791b61c6c1c08cd706de26545e6806f2316457a713c4bf1dd912ae2d28c3f0e0e49fc61184ab0a06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x302a0bdc52f0e7e136c4ca811701d6149c2d2817b07920ddc1ba8a090d0e469c90c89c287930ec41e4899907b324f403b898c879314bc47782f5839618bc174c3b102e245743e190d1244616fa0bdc17b1a650b76152867685b7008c00c811e85af32bc3458cd0838f000429783a9074a0e843a087390e7e43d40e081c705ae004c00d811e85af000429783a1074a1cfc87a81c1059f1d0c0f5423f9d6a00e408f41eb85ee232418683c50ef2217a0e3c13509b626540bd888901f61fa449189ea83832e2c2f7415f8d7e0192063c1db0446189205eced3149502160b884d711a6407203bc171106901d602a80bd078a38d2039c5b905c1016e7a18a2a80972ef41bb8c52809313dc1e440018742001c1d489b903160e943a1873f000201242a990f500b600a402588f5001a3f9c4548f3707620ecc1bb8bbc80b7154c8858fd9234a0f347f3404b826a00a42bc852b05ee127c41e404980020e8400383a91372062c2a981430bba140c7f18049069e04d47ce83cb07a23f9c7ec80291fe614ac0e288c900ea04b41868feb0f6e0f1424987e523f901264dc855300020e8400383a903163f8c39f83cb07a23f9c7ec802911e900064dc85530286001c1d483a50e861cfc02591230bf615e4000805b001a012409a815f21ea021403b908d20fa42147a081c7090a47a470a864d11523de4174825d00e5021639f89b90aa6012c02490f5026a000400383a500ee0b7484640778e7e26e42a9804b009243d409a8823074a2d3a024c05b000226e439f85530e86012c89181430bba001c28182bd0a5601d403b82cf05b60b5c0e082e9010a10f402440858902427a024c16d010a16cc2b981eb047e12ac7e78f611e36031c024423f8f5e1edc90187e505ea114485241c18aa614ac24f85790185016e00089b90e7e154c3a1804b0af2448c0a185dd000e140c1d0849511ea14ac87e849f00ea159c33c8077234a0c0c42f805b0dc6436472a4077a11a42142af8fba800326e439f85530e86012c2bc85fb224605b40a185dd000e140c1d083d9092a14ac03b849f00ea42c47e48567038212ac83787b50f6e46743f288f5069e16dc1e2830d062241440008a3b216a08fc34c85ba8b6f127c4374495826a213c42f83c280ef15e40a185030a56127c2b385b3092a3f3c0e0849308a21f8403b81651e35125628181430af214ac24f85670b6606f425587b722121f94228849500ee10f47ad4495892a18c485d45b3a0ee3edc2afc1c10abd15ce81d8fad0abf15cc24987ab0955120683790351f9207ac8f884aa87b326e439f85530e86012c2fd81430bba001c28183cb214a07041ec8fc10a5612ac03a87b7213e1f94228c573092616da1ecc1350de10b762b9864c85ab081c10a802680e716cc0394075897a17d2024c0750ae6124c67e845100923c6a025c55f1372154c2e385f30902012c16a82dd07a23de216ec3a1234a0f347c042d59372154c2af85f307520e942e284bd00c5012e03a8143000e140c1d483a51ed2121416a82dd233e40547fe8ff7202207ac01a83d90b8a479c54980e71f4a012c3bf84aa8b8b05ac09991e6890317cc2e285c70b4a157c4dc85530e7e43d4240816b00a2037c0618b7507420f0c1d28a431c292dd68c8835e89030e9439f90f500f6001c1d48743026a04cc748864d03d247942258481091a2952521c32513c9157e4dc855307520e943a087390e7e136c2af842301f6467c5218053026a21948a6869b0bc61a8c170816f169f0c9470a4a438aa6108c39f855f0be6110c0b549b987520e942a789b9084610d44ca811701d6471a4dcc3a9074a046a211c4db084523be87a885a8ef318c43bc475383924312317c3811839077689181dd0bf517be5f083751371172e1d885bfa15a4282290c3ad203913de1d883ad1485001e39f85ef000d0f6e3428bee800f14841d083a9000e18cc27b83a50e821ce41ed8f3b026a34721edc8ef0ea614841ed85cb0b7e0e841d480070c66138c3a1873f169e155c317852903561b9c26681df1daa487a5a7c52109ee0e9479d48ef8a42001c27b83a5026a3cea3a9c52109ee0e945ba45218e7e1d041d083a50752001c31983db097e313c3a184e30e7230d43a58faf090623bc31282230ea6014c5a78521192d313e73a8c4f11dd32961bb8e40993b3aa46204c35806227aa477c8ef198e30d433f8d50992f363484a485b90b6325c1c08a38992f0dd442d49d393a62c52627c6092129312e61e8685187d30f661e896106ea2a5261ec37306fa265a616c3771b5d1d4e5cd89ea87b71d4c3a1800707520e841ed803106bd2f7661081d114652dd65ba868517de0ddc68f4b759a1e29a61bb8be891df1a1433e8c3c8ea7001c1d483a10e860f6c01891950c67138c3a187410e7e17348dd8bb10ec2383c1df8585095200c4401866b0a5a18cc25f86cc86472f7422a4007874a0c8c003855517210c8e2ab8006807f101401f40078e7e0e9427b8007064643d49408e14800f1d4c1d4874307421cfc3a083a509ee12fc003482b86ca0dbc5f047538e7e0e9427b8323a1ea2952003c3230d0a19f43a9800718ba0d945f44007800e11a47888cc6800f138c2c2858b000e16940b6882b179228fc6258925190920ae22a8893100e495c1b28bda8ea71d4c27188ef1a211d4e3a98b7518651d4e41585cd2376) (q (ReplayFast.packedGroup 6 0x1ce439f80351992363c0b88375170627bc08f8d411b3601cc404880b227a1f2c40884f5033202c41f8847f00f6112c2468d0680e705c492f8c0b07560f346e1876122ba16947d887c2806b004c0038da9039600d47ac80071b52004c01a80731b2e0dc49408da30d023402039c013000e36a401a868b1a0212fc3428da6806b00d40b880731b52004c1d283a1018a32c4345868117da0dc466f40c59b52004c1d084bf2502338c3428cd280e700d40b881cb002636a41d08e26806b072c06281d100260ea40038da9074a0e8439f81950f8e1f0c3ff913d226a488c1b2818b07560dd40398f591cba1ddc2d280350ec2384a01ad263006a04ba039c73f07420e941d480070026072c6d481d1018a06543e1913524460d940c583ab00e6329c06a877705ee283206accc3124a36aa039c73f07420e941d480070026072c6d481d1018a06543e387c3226a488c3ff836503160eac277875f0ec216942578e5d123a330c4f18c8124c604bc71a81fd0522091c07380c301aa01ca0c5c4ef24be070447b8cc318a639743bb85a519ce0bdc3ae863101cd03160e88013000e36a40e583a507420d0c1c58d37196a05c41ba8e91018a497c40587cb23bd04b638785ab0ea103161d083a9000e004c6d489d1031604d41a78cb5120e0974281873f07560f2c1d7904b1c6a3564123875f0ec212bc06180c5065601a47e98f971e4203540968f6322121e3a1c5c0131b52072c3a1838b23a209941b283d9a32632421c5c7390e821d0c1d283a9023e2ecc2058117206e04dc3c943439b520e943a18739068620a408f8e148687004c6d483a520710bae196821702d20d0c373429b839a0a6a0e5cda903950a6e29f90ea8397000400383a50752004c1d08a39184e2f840e881cb00260e9400083a91472309c0e882eb0535072e3e281ca85d70e9400085a50e7e004c0038c1d184e16ac622875d05d61aac0408681097e2fc21a1c3a9042e396c769845085d70e9400085a50e7e004c0038c1d184e16ac622876107560ea451c81d105d620541e98c410dc21a1433e8c3106e20202175c3a507422f841d48a3902e2201c422838b071a1bb4148857b0896199404086a514ea468c618429b90aa179213cc809101644f43e58811228206542ef8e5c80f31a146f4403589ae397405884f50b52199423e861b006a01e211fd08b1ca9004e1bb8012825725043458944823f1524444857281cf155c09a8eb5047e01bc01084e71e6a41ca009c3810abe000400383a507521c6c28183a10e860af400981e1130a2e444c6898f02e207448a587c70f861f2c89e91352446205c1ec898901ce01145d940e7869e045c07380eb01da0d7c7ca83ab02560f4c1c5838d0f5e0bac3768343240615ec332829a802700041d283a904f2004c00d805100a643dc0b5854d023d09e62af8001000e0e941d087430e7209e45ec8bd706de07445de857317aa14f42bc42798abe000400383a50e361d0c1b78279178e2f140e8915d0f8e44f41ec8e9104ca47445df868b17910f6629e914084f30dfc2ab855f0002001c1d283a90e361d0c39c85730b7e0f643e2883322ba2fd4545849300de13cc75a84d3005209e21ecc3a507521ce43a087430ae604d42ab88150b6e0f642dc91e506be008472690df075641cc30e843907a60c5414745b9800e0e9472d8a870b762a2a2dbc7390e821d0c1d283a90ae6000400385b90b8a16ec5fc85b70d1612fc5f145c5910204d45458493182a3bec86c8c168b7f155c0e481d11d6a01bc72445bb89ae157c0b88001074a0ea43a1915d0f8e1f0c89e9135228213d405885770a7a11f422585a517ce123413c84e723cd16e62b9813523ca1e4c72645b797f216ce3428bfc8ae72ecc1fc87e90d3607dc464455f80020e941d4871b0e8628c4458855f0a8614f449e8a2d17660dbc02d871f244227c22afc3a5075228441d483a51bf60e941d4871b10b6157c00383a9074a28bc0008a310e8615cc516857983aa45022b9c9f1086a2eca2afc3a50752000451881c903a624f4255c1350f31127e72e8e3f1a3512561d8807684031f641004493982614f45fa4485804e18443f444818b4a09e21ecc7410e723b4c3ed86011d390bd6202920a80eb16ac03b404b895211c2000c04b05ea1cfc3a183a1000214bc03a83d90aa2001c1d483a509020d946228c1d147205c492b880b101a1f2c44d81cb0ea61152240c36f009511468cf926e85eb012c1d08551074a20aa025c3a500ea0e841d4800700021544025873f07b222a41d884510b4a12041bb8a41190205c417a8c0a89032f14515807717a1114639f87430a5e17ec0e483b108a22f145158bd102e2457438387c321a244d4911874f07160a8434886630dda0a4493f857b089619da228c64d00b605c461d915c87b3171c47943c99096204440688990b7d0bd6405880d1022226c7578576859f0eb40424075899201d20f5c42f13e1031e063912082f719f43408bee80eb0e840bd80010a5e07ac2e38075059d07ae1d0817b000214bc3a1857903d5072e60e915d1471071e33e808082f7000429783a9074a1d0c39f855102f607742e38d3282f7071c1d283a9000e00042a8817b0a5e1d0c39f81cb0b4a07720e5c3b10792072c1ec854105ea28b20e5cc1d147226640e582e887930ddc1ba89d11296278c0b884d711a6) (ReplayFast.packedGroup 6 0x3c0ed4885801e393a437c00f16e121b60078b6e834f003c0d342ad801e0ab242dc00f204d21060079082907b003c82f46f5801e1bd20bec00f02f920e600788fa906b003c7f24205801e08123e8c00f0fa120ae007924a8c33003c30c42cb801e0b2a2b3c00f0acd209e007883c8357003c0d540ab801e02aa0cfc00f033d020e00780829047003c4424819801e2a6a0b7c00f02dd205e0078840902b003c87140c3801e030a405c00f21a9009e00780269013003c86547ff801e433a25dc00f16a212ea3f2c60f01151f863e68ff506bd1f661dd82f68f8b135429991508b13170c7c8901b0b110cf600784691f0e0adc15284c706790ade35584691f0e0adc1848efc8f871c141d38e248007000c2c447b78b4e127a3dac44b22491ebe15d932706121d7a3d5c09505c91e661d2834c8d4b1cfc1a6441f849628d21bdc3090e5a0adc20f8f9883831a941bd835481b7003c355876903821d7406d8efc8f2b003c3af80db0eb91b8601088ea883f41fc370841e8723003c7d7829d08d20e4433b84c71535106e20d83911f5d106e23490630cee182420d4793853a32e437d859308d2418c82685888f1f003c2f78909004d1dfe05686fc8ef70ddc04040ad801e02b23bcc00f0b8606fc2a2459781f213d22a2c5c30a890a56087829489eb003c6b343f58b261d121e9c00f04123f9430785f486f7183c49343518d761d7218dc5371d590a560078e19052a0a9c2f7431587fa499214bc00f021e2e82070c0e105fe0cea0eac24f0c79047658a837b151d02de822813a80af3c7c0a88fa880ab052c0a38f2e80a7165c879402b843605a200dc3a9012a0b9a007c02b001e0dbc1bb886d119e006c08288b2803721b4007836f00560ddc467810d11c6006c29785690aae0d4471588e480a30754279401b801e0dbc436802b06ee233c0c8837f117202dc029805102d6078c382805500a20a2c1a5877a801f003c02a8053052e003c015805700a6047400d8913194213d43bc411d801e1e3a00dc00f023a24d4015801b0a5e158c2b4890706a213543bf805500a20c5418d82850426232a00dc00f023a24d4015805500a601440b5810d0392241c26a801b07ea43c41e988cb062a084c142411d801e1e4c08e89128f27003c02a8053052e00ac3bc805700a6328427ac10500510476281811d001e13d43c7c8c106d621b447644f580aa014488b84f505151dfe007802b0036041427988ab107220641e9411d8992047227ac8cb04361a34494402b801e21b401543f580ae014440a883309ea0fc4224401b8e0a015402983ab06b623b41d983ad126e23dc1cf8c75020a05b410188b7114a244c00d83511d7e452a00dc01b07e91dee3bd85f08ef3014c028855702d51dbe3b89100805700ac1b78381113d00ae476836d1159003e43687bb08b645141a8800f117600ac1b688a08057451401580b700a215b4082800a8057116c8a2802a8ea717bc158910c8df31a9c1ae43938812158487a873d07251bc630381ef0c411bb6011801b110a0d321e5cd2506ee0f2a285d26105bd0f2e46a83cb182510862f69182838b0714285882708411b862c084a720fd1a4e2fa82028cc71a14331466582e216ba331c68b1a3d18c6251911a8ba70dbc536431f8a5222f437c85be862f0c5c18f8bb88b7f3f1c727450992022712283c5090a16141c84d4509a13a1424852427f84fe0dbc1b58af284ff2a841bf8c76845b16fc0ad827f03de174c11685bf00d601441879248845b10f401d827f0b7e014411645d3a0e231ea2ddc5bb0ba518be28d867a8beb1cc42fa45fb8ed6443a2fac6fd0bdf13ac2f745f39d2a3cd22f7c4e9004d177e2ef8c9106fe2a9a2efc36f0bb70dac58a45c599460eb467145bf807609fc91d451b87d6146a2ddc5db0ed61d7a2dcc5330a7a2ba2116c1ef157618ec116860b0cf516de65185a986d62c9a2bccb27063629fa2b9c0ef01f22e6c116455f82b62cca27bc3a1072909c6138891689df03bc5c7449382be499a0e1c4fb21fd06fe3b58b950c6217ea0b9d213095205ca0dec377184506e65048375188106de8668dbf1b0614c46aa414d8c220aa433a4129829a1e5409441b5836a06f40db81c31fa906d60dc81b5037e3e820dcc1b91f2911fe3d9867488fb32f4118835c88a314cc80b440b8e7e1b9c072927c8093012427b8a46879730a42d88c048127024c6da43af8c1e184434d40058e0600121c5c38b143e191c50d438b8c921954530436797521a145dc42f988da0be21a1c35707850be62c785c10b110bae5528aaf0a7a2a7a0e5ccd90d2507063b48366818f031c76987d083330664687868f17510666346868b16d506565da8f9e83171a34345876e823f1cfc91a40358752047c52784bf0752299c1d48035074a0ea451c811f149e4a04761411f8752047c1d483a514721a2c52e8ec3025f1cfc175411f8d0e299a06ac5c31729031615481fa80e7458c37d82f8806b1a1452e40078ac60e1a000cda90752004c000803514ce1a143438a5d149e01cc202800680e736a40008013075200d4533868514ba03140e54035875236a40098001039600d452e8073018b085c76140739b52004c1d48001006a297425f8a4f0d0205a453240359b520ea400980010d1612fc52740078d0a19f452e920b14c900060008013000e36a40e583a10e86))) (q (ReplayFast.packedGroup 6 0x22540f488a71612112c3488b4f8c1e19ca58dc077126a1c6c88f806f06ee37ac8d58109222624dc2fa8ba70d0624f46e5493580ee24d45154a938202009a49ac07700a2292c49a49858e36261488f407780ee1c6c88f864b130928be1c0894480ef01dc51780508ef3163c3bc4a658a7614cc4e440778cae014403b8aeb1496245e1c089d68473092c86d8705021220fa03bc6570656299450d82390cae2c5c03b8adb0e36244e1bb810d0a2d143e12883c480ef195c57c85b112261c6c29983770a2e143c1d585af00ee1a2448b816d156e0bbc53c450f95f216c426c835f024639b42878c7507622ada11cc0510cae1c6c2c78a9315b60ddc28b823915370944405423989aa14cc3988657162e0d7486d83610756048c28785a504721ee4508868914f108e601883c50b0e0c4411c4a938e6215a438184dd06a637cc545c3f90d3529960288a4b148e46da288c41702461442523c24b13c6291c1ae4a4b9fc2092c03790db23920a2c16a8a3b09960ce2523d1a5078a47241888a43887a3a3251dc30306b906fe3b581be86570cac51d8a2b020a127a51dc64b237a192c0828908865728ec19589349477195c1958a1b13d71c6c08289ea945f17ec405432b827646dc125806f2392040c07b88b106ba18fc31e8311015d014619580511b62195c582864b1b5a04ec7df49e98776239a195c32b13d201440828a2b870227da376c383162504ee08283a70dda0d34125882306c210c409d49e9893e0cae028832b13d228aa516c833047928ae32b810514370e044ad4a118e0a087c1068a1a93d301441958105074e192c1a688231fc246f2318c24b1dea2e94304863106b91c763818731008621c2195c71b065627aa1e5c06f234a4722195c3cb0c96014448491b7049601bc8e4871d083e1b141ae83bf01860cac584471da36e01bc8e4824b13d23c547d391a506b6048c08383770762301c40f8bf88a2716b486143cb8e3627ac32580510e361c7c38e8909236e092c7688fe122e601bc464836107560ee43b98f1523920a2c091813105aa0ce400480bb0c12176431f863d05e6105c34883cb0e9e225440e8513023b0ddc6034051823a01446d88657160a192c6d689e31f7d0146028893500a204741bb8c2f22261ee45d3821904122c243478d0d073e1c1452d8733070207444fb810d01f219ec6a380ad07ee119c2df902b1ae60fd43ea8e6f1ba523761dd88dd1cdd014608e86570c96014450c8a5713c60ddc519405180a2047236bc8b10be9014636b8b1b00a2284250dc5ef107d01463dc80430e0a1c7c32b8733070207444ad810d01f22b6c41f84d300a1284638d89eb86ee145a36bc6d72226278c325894093c71ee410c839f0e0a1ccc125836101d613d44588929805e18fa36bc64b0d121b5c484824b1da23f841b083bb236e3c540378fa70262357c14582d516fd248e09b883481431b14125806d06ba0d841df80a0823b04744948917023a248c4f146c5885a1b1474649e3823a278a4f4c37717b5278e1bb8cc6931b3f84125835d06c2469414380eb106924a608e8929126b0dfc589492986ee30bc491d1131611127e1bb8c2e823b1c7c397871b124624d432b89291636244c55b8609131a2c5c4ca8aeb085e18fc128811d0e0a42543f48af915b605c42d5849e823b10bc08e895b03d63a4c04180e6931b2c6c38d916908520ddc1c0851712b624744924929924624d44c6864b0e5e24a48db8705237a18241258ef51373412483d4929925218244dc89d1826a465417b492980de1cbc4e88705021224a449b85bf13712746325871d0e3e242477a837717ba2f6c6198c07138b0ec42d6845c9373192c6e48d6f132b1b5c6af498d8c96107c4c2c3771856444c4a0c689174524d6491871f06ee0e041bf8c2f13ee2c4c037893702121c1452d8cd10e5e24d449ec0f9015924de1218209051524d637e88090b7e17d46a38d731b2a1ede0b887b692531c14397860904963f8482488350515248e6d889230cae192c5828dad0496182431e86bd0d7e249e1b089e906b9249651a8cbd2301248e6d886570c962c1420f8dac923b0e9440bc8170699245e32b867d1621244e52d8657143124261bb8c2a920f03b408c490188de484a2a3c18307460d5a1dac3b521ce16ac0b891608847151c21148fb88de19ca47bc0950b4206ca47ac77310f521662cc9100894b1af435f80c280cb1af442c84a500c923be736836291db33dc1dd90f51952480463a48eb89f243d20e0c7690d56070477e48d58fda23543de47ef8b4e13643f7437b840620da0e0c37b0381239615580d091c7136c45641bf837e1d7246ec3d31d95235670883c08f5702e40f145d18ba2030a2fdc3bf0bf51d4e1d487aa81af0b7c17280d70675003e0078752863f003c18f4693801e1a4a2fac00f0be917be00785ee837f003c0df45bf801e16fa317c00f0c5d17ce00785f2875f003c1d74485801e12122f1c00f0bc50b5600782d48d37003c34d40c7801e031a05ec00f0179234e00792548cf7003c33d48cf801e3ca2465c00f244123060078f769177003c8f948b9801e487245bc00f1b0922ce0078e949163003c49148ad801e342a455c00f245916f600785bc907f003c41f40c9801e03220efc00f03bd229600791e88abb003c2ae48a1801e237244fc00f23dd222600791c283b7) (q (ReplayFast.packedGroup 6 0x18c45494b839706242432791ec9707191c32a8f3095270bb409d8a470e0e003425f83ab0e3e2a4c51d911916de04d48ca42ed82760bb45b8cabd15ff191c32a838112b92af61c08abc85db003489782ed05ee041409d810715fd2dbe5928a3b0b5a129a592cb070b5a290a57fca470e36392454285ad0e3e3a9c90785e085db04ec006912f148e133425f84b903c62bfc2ec8b2503562a4c1764b25801a44bc09d84b915fe176452384cd03c612fc592818b05db28ec25385ad05d92c9600684b91cc60d7258fc025003208aa57fc00d15fe284258dd21b05cd2bfe09a8b7495a31c6c0e8838a959b1a0466b4a938c8e19543458acc948f291c5494a3b94762c1255ec95b0c9e27ca253caeb0c9e35ba049c0931b1105160a284a714552a4e58b864f1b91292e684864f1595291e3238655163d290e38d8647142d28ee3278dac945713742c889eb979a03b42c54949816e48da38ec7030e62137437e413b801a102c006813b0e3a291c31e87ed8c1a182c40f414982921e9238ec00d02761c742058a1104a21f1c31e46b38e0610b640486fc88171ad4508413b801a102c28e87ed027625242168631877e2842216c42d0d6627aa216ca2b085a290c3184a2b899217624a4c7bd06ba094451589490d66290a09dc00d148e04ea4f5c6b51293202c2ec413b801a18c43f6840b0a3a132426689490f7a04ea3f6c40b13d600343f684b9099a292c51d89850a1d292e1ae8a4784a22842521c24f0c76182c33d4a3b86c2436c427863d021222c2515c24f085219ea50ec67f19ad286e895889293d727ac128800d142312e428b4495885213b4903413b801a102c28e84950e363924753813b1d4927ae24a800d09921fb438d8ea5092a0034205851d0e363924753813b82762a12461c8c3131a19544f1cf391a71263656b853715b1229e4ea88a6918732ec299853d24291476217813503d23a4c79a84e30a3a230c92149498bb20efc061440b801a12e4205493593c622c2205c00d099a102c85787bf112d102e00684cd08160944061440b88160034266863d0d6a415a205c71d001a133425f89350e3625242b784950c1a182c4c689130c6e18d44f588b113c6102c14b91f693d7005403891b50891278e1d2821f007a41024c6c985192a1efc49b49858772030a4a4c00d0972252421786410d6a145a4a4c2510a2d186600c8618926f0d8c7fa8c74926b1324006491396660d8240fc1151525207626f869a8f8f1834305869a8a3b1bec28e863a8e3b12548e746c78e7a1b9a362c6fb0a3e18fa24ac00d05961252318c6b3085a190228bc4cd0185125624a8377001a092c44b8381148e020433f8990892b3f841bb800d0496225c86d806f23920a2c19688351e650f2e26e871c85971ef41df84cd05950bce8d283c523921ad452142cb8d8a030a006c71b001a145a028c54900de27c408380fb02163ad42158427004e1eac165824305190036028800d092a07a432a865105e60f2a24ac00d0caa194417983cb00a210c621781350aae3cd474988bd09c618ec62a82f685e7014400684950aae0bcc12584310c620d8449180a0892b3bd437b86fb049610bc5d291b3126a437c36286c7115a030c033844901ca125228bd11f001a1944323851680a3003432386510f8e207400680510ca2195434584bd15a120761c0881d06ee0034328899722261a344be418d81da063240eca4b00a30034323865100a21f1e38d911f0a2f0ddc802911300ef1a345d74051801a1954328807707960034328807706ee308c88989e300a2263203bc077001a1954328871b103a2c2c578851712262b8228bc00d0caa19440e885170faa2ca228bc71b06ee145c26a85370322003432a86510e5a207c128824f0f8e0eec63a87b9192a0d7c73681851bee284406e47c78e360ddc28b8705001a19543288abd126e247400c860b22a217d43e391df15fd24de4928b08903f28d433f8b20903b092c7f0806f21b60a2c41a82d5001a19441bb84178d1a2cea03bc00d0caa194403b8a1d001a195432889eb07970e044b0413b86ba0d841d58123103d01de03b800d027619441c08948827704ec00682f38ca206f2050c24b01420a2a03bcfe104960034328806f21b60a2c41a807706ee28da03bc24b21b63f84037828b106a0034328810700ee373c125806f239228ec86d8fe105160b5419c80bb0e8e176438d87730e0e041c0db83cb00120d84768860905e6048c1d5863f0c7a105c348874f11262254419881d22822c946b043cb8e8e01bc125828b21b63f8441a83cb06b6048c1bb8c2517be30341d8881e80ef0034328824b21b63f84037828b05aa20d471d8051883e2c22006c71b00a201dc49b800d223e28ac376c80b048e2322242c72f090907662a7806f03b23ad2006c93700ee01442a781e9001a27dc49a86ec926f192c4c2805100ee07a432b854f001a24da0dfc5c7037d0036217854f001a171c73c93330a5524de50d8935885e092c7f08ef5174a281c30490df1cf2009c9418067060a112424ac047051107a609a8f35085e1bec54d863e80ef01dc515871b126a447c03b80510ad201bc0f4872d06ee37ac8d5849510ca0caa24ac06f126e19ea195c02f089107a6195807714b624d438d911f00de35cc6e98b1b1b2a16c424a8cd106ee30bc08690ef126e351c3e2867b0a66) (ReplayFast.packedGroup 6 0xcb40978217233e0b9a56cc00d01520ab456c821b0f722b760758a5695b32b4425f8ad8909f213c8514ad98e363cec1bb868f1e0d2b5e31290d70fb92b4651d80a8959b00340548601049647744344abd8d4e400433a451381da20da054c513001a2af411280a904222a4c0758978957b00340548625081a18844f9897895732ae4112821103aa44841fd886c9573188408481d495271f44532c1db2241292e0bf80c6945b16b4516888c94870ddc77645138e36144c41449fb826e4832493c25520023b82289c00d0a26239620489fa8a2702a428988e5124e292c29b8a64924f14f42998d690c9e2ba2472c0a911ca00323d4c60704aa0d7228ec5572351144e0068513018e04c425f80a911ca0034769851d0f520d6c1d5871b1d4a290c75347a984aa40043eb4513801a02a447287a9081a07543108227251e1bc449383690d22144c7534a659a76193c56c4a4b9a56193c56b45138a26048c1ad83ab0e363a94521ce4908ae2a12519cbe50d1e2cc2289c71b1d4a39242898a84924f12fc28e47a9801a12fc2f6851d8e3614365668c2c83ab25e409881da81531c6c00687010c021f6c20688c503aa08442fa83fb102a02a40e284b916ce14342b785090c021c0428e450d885e143455d8e4718aa44e20ead1cf015300343ed83fb118a02a407c88148153003430080a901ee02f400687db081a12e430088c5044e4a3c37881d5215e1ad4004892681531c7c05441c5887208b443440a9801a1c0430080a9017a0714462813106c208b428ec7ad206d02a60068b67015223120e2c00d0a3a050c3ed840d0c02189c380834f088a10dc434824f0fa217d409885d5038a40da3d0c681010107163d087a9038a1ec24fac04313e928be76782e293f7100489086070d3527d631286210826076a4f9c0eb03b5272640a86050de9081631283ff040926de09b897986c20d7c378906c922f16b468d48e5a0e61bc4464485d898e12d406147c58176078a286c6010e021432362c0fb004d14365cd8e4d22220c4e362836085db44c481b407f94ca46246944051928a26fc03f8976801b0034264805080eb08b42244051801a014403a82ed06ee04ac189808122260e2e25f8f0e862712fc3408f0322262fa209dd1311c9901d6028813b001a0ddc32382ed00ea444c095868d0cfe2eb2095c6311df901d634584bf17d501464bc80511b7625e40288075021a3efa04ec56315160d4a028c97900a227ec4bc805100ea043478a405180ea25e4028838b013a01444bc83131fde00341c089d7128a16b468d885d097e04aa189c075013a3d9c02887330e0625e4176854906ee3a0c88987b9073e08641048101004e1574056842706a620dc736831e825726fc09586810d1e27d44728976813b014403a83130e1225e404e89170a1a0e2c517450d8a6e16b40e8845d07021f1204ec05100ea25e404e838b822646da04ec07500a225e417681e10e3e28bc0e883771d06444c2a48265070226dc4bb89bf076201fc8038f6922ea0272028c075020e0bb41c5807500a204344bc800d0a1a14dc08e450d821a04742d68377146612fc68d8be910ba1a3c3408a4b16690e2e03a81070e3e0e2c03a83130e1225e428685ad06ee04345ee8bdb07621172286c377021a301a1c5c07500a20bb203ac97900ea0bb41c5800c80eb25e454989fb152625e44e48979062601d47f68a930a1a245a3e2c3b1136d143626a85ad0e121f1424d8895106205d441d850c871728ec6dd4075952601d44bc82ed06ee0e2c8db87330e0a1ee488982190412208c004860f0b7d27261c089c887170e040068991073e47dc09b8b75142101d64bc82ed001a01d4659838b11d3279c29e89c880eb25e4176800d00ea0e2c6dd4075862625e44f989fb0e120bb41bb807507022644889801112ee043c10488230d0622cc4fa872f0c1e23a203ac38106ee26dc4c889450762074403a845d13c216945218a5786be434c1b04a43826e00c478591f693e70bb4006838b80de462c1c54313862625e409d8abd23790c4e4bc813b13e633343998dc90e0e36b438d82ed1a863ef41bb8c2b0f7208641048fb91b2217bc8de81050626295c5218d6e86271c14082867b05ee295c01783ab03a22edc18949f392f204ec1c089f315722af60868908957325e409d8dc91b5a0e044f983b10e0e1c6c6a18fbd06ee30ac0828a5703a201d422e84991b2216946628d6e956f0ddc68b49799526191c176813b06ee345c88983810d1a25e2549c00d14760bb2525c8e50101291e1bb8c08947701bc253d18b14210e2e1e282f685db0034264813b05da2af409d8aff05db0e2c17683bb02762e0c1ae86a719290e2e1bf813b071628ec523813b05da2e0c3dc810d020a381c56d8a19094e290e0e887d4871704ec5238b070c8e04ec32a82ed17061ee408681051c0e2b7456887d514850bb600684c902762dc409d838b148e2a4c1bf82ed001a1aac588813b156e1a045254ab7897e0032549c2ed001a04ec1c58a470d56191c32a867f16310e2e1bf813b07160bb43488ab7161e0ec4330889910260ec409d8a3b0e3e2e0c0828a191a3601d42d28b6f198a2be21c5c70705da1a4409d86470caa2ae41d8874f1132204c323813b0caa0ec4583871b0e3e2e0c082838b1a3601d42d28b25198a2bea176c00d099204ec5b8800d05da)))) (q (q (ReplayFast.packedGroup 6 0x30de555868314d930d6083857e985710bc2a484db201d30a61b789b29047208c0084c23820a305a3cec3f30f39305e0068950981719041248a1096930dbc5a3cc0b168e19fc5a44c0b8d061a34646499d967e1a344ce40dd878e0e7c3dc80dd07292b060068b3f1816195456083ad1561302e0068c0b20a9304e1a68f7b23e9302e32a8b3e976f00341b78bb695832b0432a8cd498133e143ff4bf9808608ba5f7c56306a52fae1bb8b2c976f2ac432a8c928e1b1c2c3868c72972b0dbc5544a2f945e0b7a5c5c12f065a085c46f8ef290370dbc40d48e38e06238a55cc54d09b60c5434d44779b32169c6bb41d5801a15fa0bdc7050e661ee4104821901f222c42df40f3916218f2054c411001b003405480f303aa2cdc204872d08ee43b40bd820b043a2fac30086b288ef02a40ea8b3708ee2ae2360c1ef04a9075607988e5001905ee07991d9001903ce054800d01e605ec301841f025605a42f68e711bb6086c5f5821d0c061c0439681d50bea008c098835f195244a41b48a750d822e520eac7010ab905ee05480f302f6003410d81d5222618c67398a2682f718c40bd8b8b17d52eb626681a6974b02ec19c4ba19c6e0a223d4c12f1de5032627080c88c6302a45d080f321b6091c00687a9043a082c31882171072289a5d0c00d055a03ca598c305051918c654981310c620d7a3d4c00d1ce602a407981d50f2b0ddc5d646b787fe44820eac7950d6e13848fc80c282f705ec05480f3001a092c300872d0e0241247f089f482f702a405080f38f5211dc054817b001a03cc0ea8ab987020dfc5db41d584221cb43808ba50c3a1574822897881e711dc3d4800d01521cb4380871b244e1bf430380f320da2e82079c00d0f5211dc05487010e5a1c6c07992270dfa181c3b5875f20022e82079c17b157202a4396800d0e0211dc0ea860302d217b437e822104220fec202855d11762af40798b3106c624dc8948bd986d229d4457c6c108e10756006870101521cb40bd871b157211dc45781d50dfa08941088a9301e625e20eac2250c0a18740ea856f24761f725c1c6a7170524de1dd839f0aca1a9c49b48af801a11dc3d48e73115d11de0bd80a90e5a00345cd847724e205a42f680650a3622ec5cac40508e111de0bd800d22ce1ea423b8a26964b40dc08c44779cea00320bdc7a908ee00345ca80a90f522c945ec8377010239d40bd4bd98c024484769872d0e0249c481b88a0972b1ea423b8b25172a089c0f7800d01521ea451a8f88972b1ea423b8b25001a011c3ed4b258f522c9423bc37708ed1ea6054800d172a1ea431887010e5a187437e91cb12f203cc888835c8f5302a400684e1239618c43d491208f2b1da43ca86e6972b02a4270800d2396188431887a8957300345ca8ab916e20ddc5ec821b04ba2f960408bdb8cfa43225eccb95001a2ae45b88e7317b60ddc5ca800d15722dc47398bad82f602025cac0a92332138428b4ab986ee02a4396800d15722e2c23b8b95136f26dc4e44b6f975a2dba5cac00d172a10345ec813717c7076c3104bd9957225e4006447788ee2f625c5c0a9166f13845084ab981521cb400687010e3618042178e4d10d2093c3e88f090dea08b45c5844893fb272c3258bd6915f2304327864b115e2c82460cbe31bae1a0468a44e1877e1ae4897438388120e0a256c8090a010e0e17d862509be13844fa4281881201bc2b1828081530e042568ab90152192c00684ad070605a410d86031ce20ddc3448b368153003425685ed070605a410d86031ce202a41bb8b3b080a1e863478bee895b12b43d0864b118219f44fe48c1801a0e0c4378377038e1e86054838306ee1e84501899722262f923d0c8c1015200341c18377081a10143d0821b17d9230600683831cb623041bb808101521a0c59d48c18436042407c88c097db188407c81da957300341c186030bda1cbc380824b10d20f748248ab8895b0e0c054800d0496346443484ad22363b441c14beb86ee308c3258d16975b19f43448bac97cf280c5f2c68312f92f8e33e86871a252f6e8898a268f431e845f74bd7a32e34fc2a189ce96e31c0439781690bda2c3c6ed855c95b3180477a4ab9918a27d66ed821d004d0e0e55c80a913ea0e0c05489f517ae2ae64fa8ad9157200324ffc211175d27d6054800d15b223141128211152639d48b38a270e0218044fa43838cae193c1c189fe95b302a456c8b7115b202a41bb8bd99522192c54a4bd787022eda5eac6f70df61c045decb3324192ede4ae864b12c10a0614087dc975f03e45494ba5844a07525d1c22303ab07548904ba1a44a181c1b080eb0fa218925cac62500192e2e2ab88289707095418082de96e3195c3278377186d2dbe6eb8683175d263605c80c109a116e62dc898c9663436c40a4b25918a0032209c60108261aca56cc00d01521804380912123ba103455d88690946093c12886cf152627d63979036815313240544885802a27d2054c00d01520ab444280ff15b1221600680a9110a2c1e72d832d042e2b5e221828e910b003405482ad01d62212568c3b914212b360ef8674910b221400680a9055a008c38d8acd15a215bc56b8443094d221656c800d01520ab401180151bb622145834b0f8e021cbc3018e4c910b1c0439980090c062212583c2ad15ff04dc8ed4ad98152003456c8afb9cb6) (q (ReplayFast.packedGroup 6 0x61e4398dfe81ab1cc42ca81ac8007163c06a85c30a8a000c25484730b12008c0c340d5877603520bec5fb02f9147652d81711b290e6e09a88c90736090c3df88b30a3907561b78b8b03aa2d1c633837f16de2aaa5a3c36f168e0dbc5c58c6706fe444c55541d586de2e2c0ea8c5f18ce0dfc4378aaa98bf2e2c1b78c5e98e307540828c6797163b9262fcc8d0d16317a632c30f0ebd30de1bf8aa4971707545c58c3710e60dbc1bf868310de29b261bc36f168e2e2c38d867f2226177a5c5c36f0e3630dc341867d1bd22e2c5f54c378cfe3f2a61ac58f21e5308e29e85e8982f13540e74b8b9c2a1dc63658b8a89771dc42e384bb11e52fde3b4876097e718042fa411f823e2fcc29b8bf6980b0e845a4c2a710492d06341868112d92c867cd80588edf1cc42c7876e8c2f2c443428b2083ab07544a8457f8c021fa2053c0a70a59103e207835281c308441a6401b803603843a941d586de43ec1b781d50afe2d045b78b4903ab15fc43981d50afe0b2c30b42ed85da04625e5c72d0ed244025a1c68916852d06341868116812dbe10d8e7296370c0412d4a319e3228c2476c4011da6207a1fac76711d90f8639883f483870f840e14271805a09c2392c0e30e49251e39b89468d6f181435b427384e619d245bc3a5116d20fe382883e94a745bc7cc489d9796227241ec83d00210916122828a8c5338e43428628928b3adc4a281d314a528c66fc8a309633195c1a64a0787ee3dba165d113059507560ea86850cfa3a62460c75300360c9415d4145945611cc09081448d9f2194216c04508290bce396842c85973d3c5a4824b16120b2c08490db11821ac407942cb84960d741b0925d05961b3c17942fb880e0bea49ac68d123d10b6458842c91bf182c04548c184960d741b088c10f7246940ad82849183042412590db06ba22c492e8705106a2304017839f11692306104824b06ba497486d8109020a1c1411c883511621a4c1f38805116b459432147ff8e62138c45646cf8f722ccc32bc24b06c21c1409b8fd71069195627a864b873e0f12230c46111b1101e1fc881e85ff137c40f41a7848a0a1c14581fb05fe01b419c4117848a069a009c013080e192c32b811706de101c00686510c5319f464645f39fde34122e4c69502e9045e33e85c91cea231408b8217144d17264608b6f25022c622cbc5c90b11150626f8814880f004c006836f1c72004c006871b080e37a2285c86d004213d2203c00d0026101c43790c088a30fdc411440b91621c72203c013001a206a19bd1ad13ed0b861cf8596843b08946c541d586de38e20d3c2a703f505e610e8d8a82d71144697854113b104ce09988df18cd04ce29e853718c9047e29e85331809045e33e88b4815310bc7b78a0707ee101c01381330be5018684d8f47215240c47c0909f005a18a4030409981d605aa031c4a30d9d004e00980990226003461b80630132195425f81d4813302a4009800d186a12fc61b832d00c6004c381800d15f6026408f8215040e05e439c8743022d05e661b8063065a12fc04c84cd097228bc0d382f0823f24d414387b3061e0b8412d8017066d026661b84bf00c62bec266832d00261c0c00686e70d8e428c39a89350132085408bc2ed022d018e0098063023e043460b411f8152018e25f8062822f202411d811680c730dc3ff8063074a2c6a031c013001a30d43ff8c37099a004c03182151d9e081c40481790816047a11dc563250e1a6a0bcc4cd065a08ec51786c724c219046fa817880c70cb42858287023e09149378063051d1ffe61b84b9099a1ffc61b83a1099a0cb45178ac1854628424ddc64713750a268a091d51ac9004e1448013184630dc5608289176f0cb41098c9b174349841434ac18512004c5608c22972b356c0494877992a21dc0614b1b865a084c1738c9b04fe498421e864126521b7c9344ac1986e43bc144c0a9186e004c1d4800d05120cb43658217126b0a1c3d982de91bf14cc63848c3887a08b432047ff865a030c35a82490546302c1438429073605fc16a408f8752023c7964013899a004a32ac8731729185e1968c9b0426237a009c4b90025075619683a50caa326a009cc3700262bec0098617097e0752285c50b050d19563d982131741075661b832d03aa0e941098b1a851300341444617802601bc61b800d222e0a267d58fca84ff142c144423b865a0b9c17182071bd9026600b82072259004e61b801310e602a2009c01310fa2e52009cc17001a30dc00987ff0821004e2648013186e02a411d81ab02120e9425f809905c60a8c061423b976e08ec006871b0bbe19541b78aa484772b04461800d0e36177c13f926b1126185c33f8833111a08ea009cc370026069e3b481ab034d004e60b80a9186e004c3ffc0f9018d004e61b800d002602a45ca842f0ffe3cd40618fdd02661ad431d86410c1a094c27b89348fff1ffc5acc20d069926ee4dd8b5898f70cc4036825984b20a32639c2111525069e0d386e693c732ec4f1470d8e121c325cac00d1729221611b80ff910a03fc0ed49db93b616ac72549cb9396191c47447f3801a0dbc1c087f2972b1c6c5ca4bcb86de0ddc5e54b958bbe003432386551729313e1088837030a2a4a61bc4bf186e0e2c1b7800d14860e04437899f0d1e25a261bc00d06de0dfc61b48e9996623a261dc4430f49) (ReplayFast.packedGroup 6 0x183c3978477199a11bc2d187271c4a0a3436f8cbd0ce91e8e33c8b8b0ce51e7e0ea81948cbb043402444e7979a207a19bcca712fa1a144bb4049a22601242648336876b1a240b54337869a086c024818b897a11da024c049069a08640c58337076a241c1cb84190436084c8a283ab194e0c8e1918980876b0d3410d821303160ed420c8b08876b0d3402483370316086c10984190f46329c8b683b4866f0cdc1a6821304360e2c2734337869a086402489c1066e062c1a680490832086c10983c3228a04fc0f0899d0a4a14ae2ea8ce48a4b45b423b433783160d3410c80492276106439a833709cf084c10d8b08866f1c143048b24864725bc4ba845712e1062e0c58049069a08644e0418b869a086c024821303c20f0c27385250bce33642c4818b0b4a0c8c141844713ca142421e852a864701241a6821304360cdc1e184e70a4a179c66c818b0b4a08643c381e10cba04841918509099a025c49f43238242084c191418b926a062a32ec049069a084c10d85250f0e179c27383370a5e15bc090818b0b4a0c8e555865c8317062c4d88a0d12960c8c4f7418b8fe6062a32ec785051a096465e80c1061e12fc363865d0ced1e161948a108a4b139c1a6821307860cdc10d804903c2054429282830db232e43c289e5139612fc0cc4785878607840a884470a4b1b640a544e7866e0d3410984e70f0e42bc65e865b11860a32273c34d0786078402485250b12139c0ab850905062792292c0490ade111c1a68049043208240f0879e866f0d3410c804913820cda28ac8e90d0a2f5a19bc34d0436247c66c83370a2a1e1219bc525066e28043228a08866f194419b478580920d34109891f0f0e18241e185e70f0a08643828b24923f0d3410983c3043601240f0894505061454223858902a232e44f2891f13fa25aa511c36d194514561a682830786078402485150b12139c28489e48a2b0d34116821300921c142b785151a0925161e1834d043607840248b3f14461b6402a894502952cfe2c4815694470d3410c820903c201242b7879f87861c142c4814b19421e7a1b3c96b06cd26ee34386851a1d0bee21782990c75062e2fc8c2882a30e044904049869a082410c8049024b202417d4049869a08240248101024a207c1fc8353031104961a680490412084c10c8151101204920a8c34d042634240248209043205441328c2b04260f0c8ac821b053e062c66d8cd88317078466a818a928b2cfc4dd892083170f0c4ce8cb882a31c1440f8809062a0fe45b48edd02921122024c4471a1212fc02484fd09fe0d3410c82091012207c36c87330ac2152468481e10436084c3828edd02921c9c1468fdb0fda09241f780dd08de288c0a888bf00a2062c4a1d02107a2424a028c1e1128a01447b5415183c23c741c082688093111c024413d827e0f0c0f085d51a1607543c3892104d20542024c549027e13f41a681010ac2342425f81e10432084c3828edd00921c9c1468cbd027a389436f8b46827b0f0c0f081d50f0e24840a54125820204f41e181e1103e0fe41a985010baa1cf487a8d0b03aa1e1c4908269024a4024852853912853426684834d0432086c1098209103e2024686c31508ed342e382881f0e5e183c37e4d0989fa15843b9834d04261c147128d0583aa37fa67ec1d113dd33ce8f08a1099cf44cc23b41258baa35b413481251f8527de18083389383241c1ab47a393821a1c34589f68f3f0754490478783aa25fc3418a0480930f0c3c287870f461e7c0c9804899cb32e404981519f86051c804414b829605440a38f1682973e840a58f26927f1dd449f4cd993f20dbc4d44cd58fe60662666d0030ce52f36011859108de2f32664c5e7198506260c48356998b0e041b68a408a4b0f0c0f085e72016149434289449987175445f90a499770ce48cd4cb99f8a051c8054cb388de28aa042c0851a9132be344868512ee2d4c5b98b8d17320a6c5104a5b94b6329a2d8c97d144a2d5c5bb8b9d05362e4a049c0930b6132a61598c08974f119c33c4b698a920fe42138448926324c42c34b638852219403a863e918701b425288c293b7351c8a08d9488ef11dc34486870d0a2d8a23bc477174e1a3c68644778d161a345b440938126276c3228d5b08ed276e4ed8d9f0b4e35f2049cca90c8a024a654c9db1b712bf62d88f1d13b2282c4e7845713d925ce5338d551b4e338c504829b1b7d25ae344868d1ba105262148fb307d2052437e42699a4a09a457e85a71b0d25a65dc86831bc124ee29d854319e50ed64b4893b12d625d44b983b51301329e344868d13ed296e344868d14b636c46688d4705363652291c011041a0a5a0a4c14900b106b63828b250b1206b2200c52d02ba148a094c401102903a6074812899431cbc30485be8a2b1cbc30485150c7d2c4e33f867d1625325e3008bd49927407c0a38fd0991b16742464c6788ce142a62fca29168d3026908867497170c2c1594b47815a19d2501c0451649015e02181f30dfa178c302822a80ab015402b497b94061a244bd4af782ba0d82555c023003204624e3c805008a241a31bc7050be9170e37d8c088b63170c2d8412593de049464445fb85262de2042ca5d19a632440428d968b6335ac6e085b1138d170e57b8d5d138d163e07184d08b130d3402190f889cf10bc294834d09ce47d20d6c63706c1))) (q (q (ReplayFast.packedGroup 6 0x3e40d286110136499c1f384f2819b48bc3f9409f81c601241a580af073e0e941d3874317660454086850106a6078409f86fb09be20240c680cd247e01b4256813d050e18e41208c8d013d03361e181b50baa09740ab809b0bce084c45f843320123f0c7f48f49019a141c07440e380920d2c057839f074a0e9c39c870501c6069c2b7806f01f204240d280250c22026c37e926721fe11a425441a5815a06920d3c557245e109209ec4ad0cea32f414340e38e721c1408a810109f21dfa057c04921da0e94584804906960e941d3839f0e861ce43828609034e04f417d80af00de01b40f084ad00ce16fc28480e2895b422c19c40af851e112484580ae85f70454256413d80920e941a58609034e0e7c39c8705027a0bec033806f0b7e15ba17dc6090e0a0a3c17d90890ade19e407c810908ff2124013413d80920e941a58609034e0e9c1cf856318560454404881f196604f20d2cca92116069423f828489e719d465e80bb81760a121f3c66b034a09063a69211048207ea1f1cc9106da27e218cc3b30762311a149ccd305262ea2182c6850d1a2892109c3c3199102ee84580ba828f0f0c0f0813f22da401c7e08147198502ee07283388137030405d8c09067207d41424049860a12fc182834d0426026c10d80490b361c1418c8f0e871700bc88288d0864717bc2c3414f9926053c0aa8fa8860b0124008821b2226062c04d41b3860a3fec14341a587ce0c1465d830f0509038e1e189e481bb0db464f409b81361ee402488232226002430780dd01c619cc10c80fd168e11ac266856710ed068e0c1859509d211bc2c540e38136012441191130012037448783e30f71037606e84190092026c07183e71116128c43b40e381ba451434880490136208c88980090c1e041436c87b90432086c10481130e661c1435e913b08521ca439e863710ca1bf4424863f0a5e134c1168477091a13040d288770756175457e80e30d122e2478e832281c7175457e80e309e620c4868874f0e221c4c5a140e393aa3c744e7868912dd037604d80492226002406e86b50d5e31ec0ef40dd8092026c382877311161ccc1cb81a30e89026e024882301c6012406e809b176e03740d9804901c6026c1c541b387f643b204dc4cd0032008c012890f0c1e19cc5a3846f2226026c84486c70365037607180dd121e0124012862d0d6e2c222fdcd530bf632d2316c21311810796305863a81bb079467080dd16f912a624e869f131a096223ac73110f1079602480dd18e2211a06ec0e30c1e037433941b3831e07940d9445181be1342212c4470fe50f764dd86631ba10376235860f01b9038e1e1804901c6054402c842510460f74254862d08a1109602488230092038c0a8802507d215ac2128641083200949938c9b08e9190666682131d011096071842508a310a4364442581c60fa41f2c429084905461f2882281c70f0c024815101c60164228862d8dbe21ea228c04902a2038c22886c91046128c30588d888a31144254d02303ff208c0c4c60f1f1a2e9a071c15101c6106402481511046119c63880252412038c64d8b6f176a1972071c0491046119c23280e30d9105460c4841902a201240088209043203f40ff9113095218fc3649267018232a2254ccbd061e19e403141ff916207fa1f3c0b901761b420ffc0ad0d910626024810522260124089815103fe0f9c0338189069a082410d84150c6a11d20c4c3e7009206240ff815102260d34104822d0952142483a8e7d104512a6876811310460f0c254863518e2248484d9097214e411c3168a5e8c6b183c66644a98c1618fa1f3c04903120f0c0a8805902261c14224804505320a3c10d8865082907fe0c481ff0886027a1f1c21b08ed0c16182833883ff05441f38299131a07fc031828f0cb218d433c409f8946027a0c4c0491046444c0a88049022615bc2728189088a0fbc307847483130124089856f09ca05440c484a9004a19041f18ccd08e919061f7860f09720a648c786d2895306240a88049224a11d66388d7e8313054402481890d92183c089856f1cfa11141f3c3e7061e2cc21f3c6d1174a09620c4cf4f08ed054602488230952200c06ec70501b905060a885e681bb006401288490bea1cbc23a409f89a201b4224404982821ccc382804905c200bc04f84bd07ce027c0a0804905c243bc32080230312164c27485850bb20304257890f01b925ae6df8689173d24d6390888110660a246ab868916f5190604f81410092281c17043e7813e050402482e1004611940c441ff8c82052614c828c813f01240a090ef0212027c170870500de07fc21383e7029107fe0ff804900de0504170802521de1ccc38289351fb60a34424832901ba25163718b4e926b05040ff90ef0d6a302a243d14123aa121c678486d90da1a2c3468b5a8d6b1aa435a80dc923f11bc1f741ff828207fc877847691c323843904141a2260502212c3e5084a499a474d1bf05bd230e68786871ba121b65b9868f19d1050643684c9028121b60cb804910da1e8c584486d809221bc23b465d83aa3e7a230c06f0f9e27dc14541418092002c32e40e38c164454230400b80de15b48a2814101c6002a3f9c28f16360a2a32ec34d04361e7c32e80490f470d3410c820918ce1e8c307886c8cbb0d3410d8f0f069a1974024806f0432086c104870510da) (ReplayFast.packedGroup 6 0x1cbc05d839f0f72082410c807504820b8203ac3bb0f9a0d741af80ed2222231c017807481771c140d2800f0176084c19c872f0316082410c85bf15fe02b20c5c21300220ed40c5809e876b0044109852486731c6c1da89148427084c1a587a308ed084e0d281090176003c07c8213015a10946548243067208044f14425848e422c6b8433980de132c19c828487cf17d41218d6303f502ee397870501760f9c21287e510461c6c0d2800f04120864219852f0e0a16fc41a86fb026e149c2e3809e884b1c6c00780bb084910ce29787790a12173427185bc87cf02ec007852f034a1c6c1a680110e7e1d0c1f38433013e07762e381dc88671c6c212c07f0d1a24521f3c52f0ef218cc28440bb834a02ec1f340758a5e01d21f3c1090e0a03e419888c904860b0a198c72f015a0b0c37086fc86530d84182ca4505090b0e39780ad004e212433986790d860aca05dc1090e0a02ec07c83d2817701bc084870501f202b42fa8243017509c605687e882f71ce40bd8026848b043408081150e5a044c382817b103e090c132907a82f70ff442482c31919003e007810d02f506d637e917d04862022007c00f020a05ea007c00f02f70e0419b4077873e39bc3e6818523ed003e0d2800d0e0a042403b8733073e1ee4170820901f2052c0da8edb04963b44165817b116200bc349800f0756190c3489171126a1c2c80686851aed06d60d2810900ee03e40a587b904120b841cf81b5019a0906307847718ce080e48781f98946499a0dac1a5021201dc07c814b0f7208241cf85ef161211dc0568c67053a22440d3c4af24cd052e3dc839f0e0a237203bc1a500ee052c125835d059645d430484a50c79052e03b81a5001a080c46d8721110220cc1204077834a01dc1258a35059501de0d28109001a069c0a5847703f216640da888100ed06d623b8833108a06d413886891a8e365428e824484e32dcc5c68a2111f205c41f880b1089640a20dac84510661a1434681b516ee2e4c122c0b111f2112c1f89028837f154c0df414b834a00340a580778fd601dc4a08dc480ef1a1403b414b910220cc0a589db0d122dcc8a08b8c8297221c40980e5029617a20d3c1a5001a2c240d38241101e221c3f587210e162e043448d788483090412286891a8e47546b9424596e647545bf42418d0a1a345bb91d51709084e39781090e0a2324121893d0b7d080e17b90d3119106d618286850d1a05c45c941a782121c1431987e50a1506960d381b50349080634280e50d1a14f45bb41f983f21a143468b56827b148409e90c683f32d4c3448cd083cf36c43448b988383206c0dac685034d06ce3b486ab03821d720d3cfcd0d123a820d2c68d16950556307872d0d7600bc31d41538e5a060c00786fc82970c140e880e4828f1e4c3ac83e082830db44bf413d852205b491e41179dd23b9a074cd110d1e2eaa071c82503f2033610188048137121c4364097815a1c72033cb9502a61a2c5b040618c1a045a024c3c7072900b667e894a801700b4037800b04362314033400b809200b41d383a500161e7c04d80490e7e00b403780cd00c20cc425c8096819b01241d383a5013600b4037800b0f3e0e941cf813d0412091204bc32910561b8c452867680cf376c3f940618dce463c12c402d80920e9c033834b01d2038c033844300920e7c1d383a501d2019c61c8403013613240a081e107f213fc022834b23f2025c1e1834504ba0a2c3f9828f0f6607dc0f3802d097210d4371867508e61e1c0668060805b3d2c805903320d209c4016879704021e42066c1552049019e04d84c900920e9c0a3922f0696026c31280e9073e0e943f98067148a241c066814b0f3d03363f980cd0297111c8ac40cda47e07841e18141029614242b780cc82971cfc223843d117a33ca0a3c0490696026c31283a5028e3d943cf41478092026c0a387852145051e3578a10827f0a645a340e980921cfc89d80e901360e941d3839f245e3d3c3cf813d8d5242bc84490a281d3012439f839f074a026c0748b6722761e7a074c6090d5242bc65e863c813701241a5809a81cb1a343428b9c815f0f7c24184148137026c02483a508c203943e7409b813601241d380af01d20d2c071d22f08861fca057c0490136038c221834b015d038e024873f227601241d28d0500920e7c1d3813d01d200ac0a0809b07860d2c0228aab245e10548b680e3027e051c2848cc2828f026c09e8049069603a41d3922f027e0e7c0158aab008a10548b6811901de03ac451413f888a1fca071c049074e03a41cf802b1556026c022841522da0464075834b074a04f40a081e10786052c03684450872038c45e852a827b012409e81d5074a37fa09ec049013603a409e802b0c120e7c1d387390e0a0114555922f0b7e10542b78509028d04f61d2839f12420754015899c81d3026c02483a50806102423b409b813630e402440e3827a48bc0d9409b80920e94876818b013502be14582491015026e02490ed074a026c584409f94b632bc2d8409b809243b41cf83c3074a0e9c071809f133a02bc04d923f00ce01bc48381e10a12033649f8775198902be02483a7013e038c04d8a45015e10f445e40af80920e9c04d809f00de48bc036839f074a02bc1a581b30279026e02480af0696026c00b87f28137027c024834b015e0e941d3839f019a)) (q (ReplayFast.packedGroup 6 0xaac41243cf992a0ed61518838875b37f46a643058aba11220a0c1490d120502165c849091904ee09d84bf00a104ee889813a855f02140cbc685032d02166cb8d75010a169c6d942458d0a0f8a0dac0bb0c45065e6ee8d8319c635546e88ca3032e1354122419794ce338c2e28ca324a6369a042c3050109054623f902a8277003c1b38b6f00a1032e424841908b600243079267094619ca028c051074e003c8898197012711dc20c819880eb0e9c38291d280a31c140da8733073e1ee488982090436086402885ef076a002c04985bf019620dc309802f00ea06d439980930e0a1ee4104821b019604ec2ae80510b222eca065c1b5076a002c3dc82190e0a082439980930b7e0144889821b073e032c1e9827d030a443465f86710e961b1c23b4093836a1ee410d91131e1e0ed40da87b90432082402885ef0e0a024c16583d3030a44ec39e8930812706d43dc821b2226003c22d819880a301448a281b5012601443dc820922260e7c06682190e0a1ccc2df860f103e2094157880b0b461d145088772812706d43dc8209043201444599113073e0334412821b0e0a1f9475e881f197e217c2d181a308ed014616583b7076a06d41cf87b90596082410c9113019a0eb4005845b0baa106476e821b0b120b040f0835f045a09f41d58afd02a2024c78e868500a10ed63dd82ca875b1ccc382810110121dfa165c00f036a444c16587b885f7002c89d8729076e1cfc2b083ac85db291414542cb84360662160c00b02d60d841a58588836b1c140da82c119c20b2c89d83b70e6a1cfc176801523ed0b2e53182c185f606d6165800b036a0b0489d87290e7e15b41d6c58914ad06d6165800b0e0a04040868115015a1cbc0da433987823bf2194cd751a92126c6d9430599a60eb46484293852637320a2c145109228aa165c7bb05950bee88982fa8597003c16591131afd0bee0078d7e85971eec160c00f222600ac0cc429f968e22bc33c40e381c63be491780cc850716540c1910d07da0a9c2fa42458682203491942418bfa13543ce41df84b64964632414182822d320d1c7691c4905265118a08827f0acc8948cbf018216ec3b240e98cea19dc307847080db1a3c3448d1e801f444c0074045804e22cc0758526806f240c01e8f74801f003c5b7800f21da003c437800f043600dc022806d00221ee40748add023103a6204800e80db00dc007821b01d201fc09f806d113e289a09fc28f0f0a289a074c02b001d02ee43288f0806f003c01581d4801f003c01b82cb10fa002c04dc24b112d01d64838557227d01a62c9806788ca17bc6608584806f003c25f80368073497402c40379e1e090401c8219041202ec007872f00ea03a4065803702262024033839f087e04040ef88250412207c3078705080e01a414684470a021b1c1e7843d07dd01a6141809b09fa112414c806881371cbc39340699f6619ca033c075006e044c01c82090176086440480e9019601a4007800d0136132414684e7080e111c28086c70d22019c2f9868d0d1624ec4b6409b806e00e410c865b020204fa01bc075017600e407480cb006e236c034800f001a1c6c0a484c90ade1424390908f110220cc12281a3013509160f081ed87a2407a0a4c209029210b403888a112890526141926d08921f747d983e9053219ca065c21904121cbc38285bf06c2183c4914037801e00e41048219048a03a40348075001a1c6c0f682090cbe1b5412e84c9029249b42848037019644a414f835a83db0a0c936844903da1f720efc59104261e3c35685d882a3250c02a88be829313242b787dd089218d40a88aaa80d3043401c8219001e03e4074814905c20b0435681df119e01a414642c1815a2d1c33982af08d6145a0a4c0e9029201d408280e901f200e410c8209001e2d1c32c912906b629148c540e980ea03a400742718bde247a0f6cfb30c69032e82d8f9320f2423c06581ed05821fda0a4c06f029109160388415114218d2120c4bf001d00e63978039048204540808270848301d405d800f01d205ae008816a81d3091c5084039848201d41a687430f72003c01c8115020202b4074872f22f903a61218cbd101233344208b470a02111c17d406781d224645ca868d00cd03a65b680e88073090403a87b90176091400a80390516091c1e291cc848b01d40088241023203ac3dc80bb14ad090600784bf01761ee43828075021203e41208245004a090c30890e5060a19ca122c7b900ea0044084810d01f2091217dc299051d091612282fb168d0c1614c828685f70a643e74245997a44a4844830506b5090605683e6842702b447d80268177003c0958075801e075406d800a801f01d405d821904122024007852f1a1a207a05dc1a504261ee4120824301760a1a120c00f0a5e01d41a68743080e0bea109c075034a091423b418b82020454382802710ca0bea03ac1a50e0a01d4125836105960d7439786090dfa41240c589b91fae147c32186bb0d7e19520c5c2cb0e5e092c38286092092041420f816b1fc220d20b5c35d0f72469419440bba34a0d7203fc3bf16a901d6584800f0a5e0694382872f01760e7c3dc8209043201d40c5816b00fe16fc45980ad026e437c293842b0bd6175a0b5c18b001e02ec3dc8219034605ac28a41a38346208a0b5c907216601fe03f868502d5062e38281a5001e) (ReplayFast.packedGroup 6 0x2c745798ae302a209045694133807e08640cb8053067a091438283a5186a000c1b78133053e0554157870d089a1a2c4408e7b18b10abe3458c56853f04cc6428aa7147e322c634864f0fd6221c40981d11845091611081688433086401f8873048a32443428ca2848b000c2ed86850b510866001803f10e609120cbc053007e065c10c8873053e0aba0bec17d18ed0a7e01f821910e6000c122c5df04371a148604219832e014c01f8bcb03ff12fc2d141e784420bd20cbc1e70382014c00184c9032e061a0f3c1c10e0a00fc1d2928509920dbc0f3868b0d0a31820f3cc8f0d0e31720e0c873007d062609d8aaf03122c02029c03f00a613745e681a5874a0d340ccc20d103d014e029810d000640fa0c4cb1d15e6287c2fe87ee829305245864187962a0dac6484053807e061c38283a500a6000c1b78c3706fe1c345518a1315422aa40e885370b4e191c7564187807e21cc0a0c0030bbd04ee09d8c770e2a326209dc7170e3235ea01fc003028200fc09d818703120adc10d4189800600fc0a0813b0332061e0ea82b706fe177c0b5c36f02ab1a2c54e413b807e0d9c0d2803f828200fc07884bf03fd00fe001815502d600fc0f3813a82d7000c028815583aa00fc0aa40e383aa038a0a0c1410e0a12fc0d981fe828308640a080f902d606240ea81868313062440a82f482d701440e0814101f20424382833103a905060a08003038248bc555816b00162f6415980c10d8611c416341c18006043412281c1207d0916204810d000617b400542398472150c29b895684732ba429d8958843704ec7cf836b0d1a2d3210cc1a506cd082655f836b18a500ae514802a84071edc64041ff83aa35fa0f3c96906d61a245a6417d8a6232220b5c3d703a9055686086890d0e390a0a9c3f10bd902de34480b6814f029c59341518b722c34579853115c503c63b486ab0c060da48f080f082930dac644413b83aa2c8c3418a7e81e3196485f82b281cb14c467d40dd96022c3457985a701b9038e1b58c9e81bb2c045718a1f155e0b3c55f40b7a15629fa053c68914fd02867bd8c5e80db112424e845080c337643248b2280a301b45b58687177100ae056829e801f000c005c1d5207d0026001903f12a2000e0288003073e0024125836101d63f8427a400980161eec38280510016003c00488df00c2208c01540618e0a0144001800b001e002446f839f0b9a01848868bb10b1a1a74333873d12550186005800f0012138c2e68051027245ea015c00b001e00248898003073e1c1402888df001e1ccc0718609206e13d200ec85f0b8e029a007c05100060e7c38290ef05c2041408480250c16055431b80cc801301440058003073e1c1400788ab021e00ac47381830b2a054c2fa83bd04120184004801d0b2d00ae38280030e660144005800f11561bf407e811309da444c050800300560022050c0510e0a0552015c70500060e7c8e9400fa226028405b922f00060e7c007821b043203744838804801f003c05080b7245e00ac0ca80dd801e014400580a10c121aec44881988057000c1cf80510056271c78440b780a20454080840a81430144001839f0e661c140508aab245e43fc37e860922260332050c70500a2000c1cf800b022a0404179802509e9000e0288003014244ec39a873f0ece2c6400540a1816e000c028824b06ba0d8492e81370cae032c050816a8197045447140b78196002a001c051000644ec39487670016092c1b080eb02ba41ea001c0510006002c125835d078a0c44489810921b603ca001c0cb016e041400180dd00a2092c86d81090e0a039410486d681cb014412582ed06c10376398805109ba08e205bc0cb00a2092c1b08f4f001e444c00187310e0a054405b40cba226014406580dd0f7a48ac1e083031085037600780dc8197014443e800f0281000e02880cb0006002c125835d0212436c1e288b1062218f2001c0cb00a21cb4001824b21b603940ff823881cb043406540038006014446a80cb001e03941d286cb02120f741d68c6724e10396007800300a2235406ecdff124a0142065c0510196039400540cb801e0144382872d01ba003c001805111aa0524065800f0006014446a81490056091206ed11304963d3c0f340cb8cfa032a001c0510e0a0374125835d24ba04ec10180f1020a042486d800302d608242f788ac800715140be86bb0005080e06e80510e0a092c1ae925d027603c486d8109115a07fe7f084ec83cf26e40a8c609032904ee08680f181ba0144072c24b1225037606e805100161cb43b58859001e13247a7836681bb0144264800f01ba1b2c1ee40dd80a2002c00789251afd032e06e8a0480a304ec394813b0aaa0142033c0e503cd014609d870503fe1ccc88983e301e20144065882280a304ec0ff83e301e21ee410c820922260e7c399805107d20544066859300ce0f9a0a8c13b03fe0f8c07884190f7208641cf805102a20b84633860f040505460a8813b07c607fc07880510582091c41c415182a20f8a078c3f5020a03c20ffc13b19c2014417d9113083207fc58441518276444c028870502020454086907b048644ec394873509fe05421f3c13b19c21c1410482190bde013a17dc13b07ce0bea1f4c45b02750f9e3dd813a87c704ec3dd800a82971b7c48740f1873e0d3410c911307761f34078814a87a7))))) (q (q (q (ReplayFast.packedGroup 6 0x21f412a409780121cb438280970c3203ac127881e812f1c14396800900e60454270800301d60954012914309f2025a075c009020241ea039c0090e5a1c1403980eb027e0d2c0218b250b121824300835f077e066641c8b7c827f03ac03980090e5a000c382813f02f60944104926103320e941014199827e1c14396807301d608240cc8b0884132aac304916d1ca104fe3cc817b01d632f409f41998c020656501862282f7244c00441478c06280c90540eb801201cc917800301d641b40a2cb3306bd03ae00180090e5a1c140a280ef01d648320a2d07b001101ce382872d028a18640398199028d0516004872d00061c140bd8145177905ee004872d00061c1427c8bbc828f1e64039c7050e5a00240398619028e1bec4a4881e828f01cc08a81010e0a0732039c07302f6339c0a2c11509be025e27d803080e705ec080872d0e0a01cc04b8619102a0404396817b00e6025c5cd84fb1e1101ce8b1854100e5025e08a81010e5a1c140a380970289051e080872d0e0a051c37e84df102a1c1439681470dfa070c3114147828e00220bdc11502021c1427c817b238a0bca0bdc00909f2065423b872d022a07040808705069a41ec8a1817a8383000c382892c832b0024382872d09f21bf40a3c00317a904fe8c08a2682731f7400fc03b003d045e37d80030e0a41c44dc40cd80e202ea05ace01113d02163e080848117000c58f822b23d600ec3ee4085816a0b8a03ec0030e0a0e74800403794f21a1453e40318fba007e001923a801f0d442c09270801732f43968a5320b21bf435183630d8604fc33880310ebe1cf42c54009801200dc00f839f0e5a1c14066800b09c61734007910d030a01f4200802f102d01f638281390f7214b401785e2801f033401b801f0e5a000c382825305560a9c151800f021219ec0ea88b3011600bc30284010f720b3403e82750109003e00f80cd0556003a066c037003e0e7c39680030e0a045c88680cd09c6061402b87b8822f00dc00f872d073e000c38287b9008607c44598a290dfa015c301851281c308e44b18af30a722c3201bc01f073e1c140708037069a239c0c18595221a447402185f50bde0c8c7ff87590ce22144141925a806f065401b801f079e0ef441c4037803e00dc0708bad028d00de0e0803703aa045a101c61f05ca023419d41cd8e5a22b20cac03703aa07040ca41978006304a0a3c769073e1cb4382874514220ef463a857d0ec500de0e080e1003e0e7c382819705560bbc1ca8185028e00dc10f81cc832f03840e08003032e3dec02181cd803e0e7c0018705230602b47458678838307040cb8221044a007c070839f189d07060cb80e10e0a1cb445d86030df9068e6878d9708a63732070c00b0006007c1cf834d01c207040ea81a28383083400f810f0e5a1c14177817f004e02b4424921281c30384001801f073e002c1a6872d0e0a3dec58f811321fe178a0d1c105207d0386005810f01fa03845494189800637da005c01f073e209400583b5019b033400f839f104a068c2cf81888347000c6fb801e819b007c0058873073e20943dc81f107ae03320c4c39f0199002e0058189021a068c5e581b38992168a0d1c00b0312007c1cf8825055607545a4810901f2009c0d18117822e230a0d1c3fb11710626005801f031204340d985a303461ee20d9c4c90311068e1cf870503460dea0c4c00b003e062402841978f72007a0c4c39f104a042407c81d50562000c3dc84210fa228a2005c01f00060e7c41281890556002a0c4c01f00061ee41cf882503e2010c3968705145203343018b2511a61bf20c3c33504ea029a027c1f3009d05561d38705041a087c2ca815508e903861d380e082ab1e3c3aa821280c301846e6413b86fe05aa00fc01f0013041400440b79dd23bba00fc01f016e1da409d85cd11e504ee05b84bf016e007c25d813b03aa05542d18bcb1afd055608680b70ed2007c0aa91bb0d7217341e0876082ab000c005813b816e12fc38281b306723bf41d2813b1795038e8b4801312e6038c0aa8653143e2b8c58689630a7e2c344b18b01039a43aa0aaca5d1b66365c6a4829b13f1052650c868b142902de00181490b6e052405b887302aa0eb20bec36b1931055605b81550292000c0f38685030d05560a481551375052600190c106fe05220aac873016d052600180b710e60dbc3428aa6816f000c0a485b70292000c05b4149800643041bf80030d12174a01fc4db0e0a180c75e401f803e00fc1d282190f7a2f2c1e0813b81720c9c1848a2f09160b8a099c13b1645038e55f8ce30ca6334a06ec40706a5021658a867f1645014e588868b159d007e0998053007e075410c8769003e02146368c7718a63224520817d01ba485c10140dd83aa21cc1ec4085807e014c09982190ed2007c06e81d50292485c07181c10cfe02120a4c1d5000621cc0aa8e3d19bd03760ea80031646037490b813b8d022b4a00fc1d50276000c3b7801f0292038c439867f030d05260ea8b23163a2abc55f8a1f160217fc1a081710dde20342904133807e065c5e58591074a1cb421f8769000a04cc02988ed000605240c48ee901c5062655f81891629065e0298133007e23b41d6413383aa014e01f83a500061c140298197186a086419e8245026608241ec815582760d040aa85de81cb0394683415586d6) (q (ReplayFast.packedGroup 6 0x43c08980fd0026007403a872d0e0a1b3c00f815500261cb40018b1f0382138c018401f802600ac106800b021e044c07e801d00ea02b400f402b8016004c00e810f01fa000c58f802a8063004c00581050ade04e200fc0130016041439687050b7e15bc0668031003e0caa00ec705021e088410880fd0585004e008800b80121cb4001801d00160e7c1dd87cd0f7239bc2b2835d030a07bc084800f0d4d002e005887d003a0024009800b233223242708163098e000c004801d0016004c46490731c0e009448e86a703ee0d5485f8f0e8027002c43e8009001613843b4801d0e5a000c3828013074a2f2c08680f902120d3411086c1041a0d841c5815d02b613240199217012d00ce00e810d03fd004e004800b0026173c270804f00120074382800b002601dc39685cf11a20d840ad803280ef002400e800b0026173c0ae836109c2013e26681628027004c005872d00061c1403b8f7b163e013c04f84ed03e612fc045409f821a0072027c01d0016004c03b809f0012000c2708b1f1ef61da43968705016a1d74355804f0ac613b204fc0c9001101de004800b09c20074396870501c60d840ae815b099202d409388d10067112400487050e5a002c00e84e10026043443288390859004e004800b0026007400184e10d82089486d8c728027002c004801d09c2000c009800901f20434084870500ee03c423e81db03f617d2009d0bf04a9002e0048013003a002c09a82f71e6a10bc37d8e930eb618ea005c013003a1cb40058033013e083410f80f9001d027e08a801301d6027a08ac00b013e0024009824f00661c141128bf2813f004c51a8b090026002c019872d11762e6a03ec3170af100ce004801d001600cc009807d04a220e400e8013001600cc396820d0c5e49c41108b7c812f1b3c224407d81f2087c106872d0e0a22c4494867a80cf2c4c30b4033803a002c009872d00061c14033810d01f20424019845e80cf00243828013003a436c033800b0e5a025c019c60100664482033c009003a002c0098a3521b604a4584400b8026002400e872d021203e4033800b049e003e2f7883e8017002400e834d074a1cfc07c81090e5a1c141ae800b116220fc0fd85ee801708c4007800a80cf1c1400e80130212043407c834d074a23141988b08806f48fc9208eb48027000c004801d0026043470388c90d4e04d48398025123a07dc912834d0e861bc40df807d006e0cd45ba88fd02c601ac75a924105920d9c03382010a7a2dca01bc335207a423c83c826d057e00da03ec0130aae0072009c009003a1cb40018705002601f48bb81ef045a1b041af80c102621574468815d089101f60098009003a038c04f80a500fa20e204fc34d074a027c23b40e3869a1cfc086872d00061c1407183590ebe4004370914281c7000c382835f241a1b84836409f8026002400e872d00061c1404f917704221b04112835f200203040988765102a076c2dd84e90df9027e00e808782122fb203ec24d0cf5004e004801d0e5a000c38290db06c204240ae815b0026447c03e8087041a0e2c182408780120d840ac815b02ba0424086872d00060cd458f81c104ea43fc3bc815101bd01f6001911f00120d840ad815d021a0d741df8143069e0d3412f83a5066a202c0a8903d211e416c7ae80cf010d004e004801d06c205640ad815d0212043486d80030e0a21cc19a807d0ef2027c108827502a20b0c0c3801301bf07b4847409f803a042400490db17c501f6004801d06c2056c0ae8109021a436c396870500fa0844019838b089101f6004801d0212043486d80778e5a1c140ed81b480e7076c2fa40338c3a02ea00ec009000601cc00e839f07761f342b280330f7a2fdc35385cd11dd00ce00e8009073e1f34039872d01da00cc065807680670e7c2b287cd0776000c38286a706c639b484a85cd1d0e33dc185866d18d61cf401986cc807f194c4b1401d807e21f403e8705001201cc01f824f022a04fc10f8ca1045a0e9404f872d0006037c5928119035a162437d8e47003a17340f080e300aa306206fc24f01bd04fe3cc811580e600fc03e809f01d732f48c08b08813f1cb438286010afe2c9450182250c4501f604f83a5001201f42c4836080fb01cc01f807d013e083406fc70511be207a04fc073007e027c06f8097007d037e0398d31007d01f63cc803f00e601f404fc6b1199501f601f807d012f28d4584407d80e600fc396857f0c021c140ca403f80e600243968003007e01f404b81ef22ee40043af873f013e065c55588b6813f272409b835e812f01f401f8003245e41b480086a50ebd01f601f872d00e61fa40fb84db00fa000c836875f0e7a15240c5404d87022d044af403f80122cdc03980090e5a1c1401f83a5009a010c106822106ba0d841df81370b121fa40568613005e219426d85490b7a112406f85d0809b1e6401fc07300121cb40018705007e0d2c1b081370b12136c02b403f807e2c24318803f801201cc01f8633069900fe039804d0e0a1f9401f80eb013e025c1a640eb82020454242404d80e60024026834b06c215242c4404d869a01cc00480eb0e7e0d741b083bf0a3201343ae40eb80060024039803f0a92153c04f8633182500fe039872d0e0a00fc0a340978e861cfc0ee4073801201cc1dd839f0fc101ce004807309c2000c04b922f02f6) (ReplayFast.packedGroup 6 0xc044f2409f8b4a027c15fc2b513a90aee345822a827304e415bc7070e160dfc57a4139822e1c8433f888110fe221c41990d110260a2415a88a70d22243c09c8d2c856b45048ea837f15cd0a26144837f15c9014e1bf8052848b22cc18f85bd24ea2c820e7c001069a083410f88b3085e00348fb8aab0b12391c45b844f0b4a0eac122407980f21c6c0e742b380ce0de466342b1822e1c6c00681cf950a3924753870b09aa073c39042af916a0d7214fc71b05371a2c0c5428586ee38ca0cac3a10556065476241d78b3a07741fe846705a612320cec19d03ae155c09a8b750736030c47e83c506bd06f634281bc85070ddc6128c0d182e2ff2139c8330ffa3992129c00301ce01bc1298e35104e0a12126c11f0d0a0ddc612824d146d094e00190db171d047e1bb811e8477000c0b940c588062fbc062421b901208ea062c59d080601bc2b18501039a03ec37d881d05aa090c062828505a23982088c377022105ce1bb817284130a943e941a7834e19ca0b5c00911e901e62dc8379023d016e0128ea2803f05ac00f865100b6000c25f90c080b7007c328816b0e3612fc6f4401f8e36007c02d800900f212fc0b5405b8e363dcc00188a8803f0dbc00f81d50c2a016c0c4800312a20824086871b04a60dfc6ce90550bf106261cf81888413016c00184c90435016e1b7816b003e1c6c1048e5f00b63a3c2d58f7f0a6e0994101426d9d5a0f342fc405b8e36082472f805b1d21082638d8685099237a20d7c1710eed007e00f81af0006086a0d7c209003f05ac0ea801f035e104411c9216835f0dbc38d816b0006130c72f805b1d2207542618747035d016e38d853d0fc6221c409805b049b07442f4401f86de0934001868d003d094e1bf82ea849b0dbc3468bea848b14bc2fc4241870e156c0d7423988d21b7c16e885c82bf11a40af883884330f8437988910d5e21720ffc685082d0656234921302ce1bec0ca41af88d2099466081ae83d70dbc15a4189831220920a0c12703d605040ff8003156907fe09381eb028229a20fcce2f15b5050611c82410282003410c81eb024e07fc1bb8c0703f229646198c2117ba1c2c35587690a6e49dc3ae41ff8e0e0ddc6038c2117ba07fa120c12706ee13240fc4141824e07ac38d81411f9501d61c080748433086411cc003024e0dfc1a683a5005508660f5812706ee08e410c868f166908661bb812703d60dfc10c8a8e84731a1c617423184862322050c0a124e505460a8882883d707ac0b5868b000608ac086871b00120034118837f15aa2b0c7178ac4846307ac0b5868b000608ac3dc871b00122742115c38106fe254a0f5c68b0e363cec616812703d61f3c19683770d1a2cba0f5c37703f105460f581508433000473f41b5836a108a100c6090df905ae1bf820102d5082638d807884070ddc1b78bc284031c6c001868b14a907fe2d6831a83f7092c75941f982e607e20b1c68d02c507e6617868717d107ce001907283db000c70341dd8c1e2e9a0e6c4df062906fe2178494836b232c4f841b1838221c20cbc65f17b506561c8841b0f25062e6168e1e830f27a4499417b8d0a0b5a0b9c68b07b5058e3458b2e82b3484c0b9847082ab2bbc7178ade82a31c0c26d8135241901de4df8a49009e33d2015c077005503561d480d4827f0ddc2da41278c4a049c026813f02d21e54026871b10520cb456b413f827e42fc07b87d0816b02d45c1414786ee035a050c03d0141031612180c4827f01340b48795009a05a4093871b15f6143209ccd3d122e2942094c70b0e12291a093c169009a290a08bc37f0b71045637d86f7241903c626d854d026a228a075d26123f60d72071c4a305e1035e06b87a11675035e3438689165d034e1d082ab04e5033648180411ee90326538868f158502ee23481f9112102d6353824d01ad0286474921b01720aea04fc5931d110136439804c812f093c6b1928a809b0dfc043804c81171c6c004800315ca14cc57a404d8c4a05a420280030099022638d80090006418203bc68b0d1a29ba027c5390f1100ae53c868f1595007e1bf8a6c803b1cbc3bf401381fa1c1410682970aba146c811400b97ce19f44bd40098016007400480130e0a237c2914013801200ac00e800b020a004c106801f0ade22ac027829680eb0dfc4ad405781123a12027c7050e5a2d8a00fc11300150026005801f01fa0024005801d0e0a043c3ff400980160024082801f01fa0074001804f0026043c018404f8e5a2e6c274883c803f0024382801d003e237c00588ab052e093c676401f8e5a00240058113005604142b7801d00061c1407e810f1156073405d86e109da00bc009822b20f608b447f8aba803b002400583a7000600741dd86f90ac90076009800b0e5a1c1400e80fd003e083414b855d00672124811401f8012007c009800b021e000c22f835d077e20e400e403188be41ea00ec01d002600240058105000600cc3b484e10d8203f483d9199006208345e587af036206ac0694033803a007c5be4031803e0074787402b80ea002a00fc0130012002c08280fd0422088439680030e0a272402b8b33022d0076004800b020a0e9c0018705003a159449b82b10fca0a5a00ec0090016004c00e83a70e5a000c38280fd021e007c2d08e250056083404a85230aba0b2a015c45f01421d5c1ae401f8016))) (q (ReplayFast.packedGroup 6 0x45e0018045022e1a2c25f8f3a82333a5c0404117808a000c00286850371040e4bf83751679011602284c5000a03ce26484bd0cc5011651d80448187286c0ba408d800208e410c4045876e03cc04680c3046212ac03587c504a61074081823100d6000c16d855709561f3c014c21500520112081c003046201ac30a8bf90105030e04681170206000c34280050c2a31046df8d551bba360c0db85fd09aa1c5405a81191bce0eb430d80c319c60cfc3c087fb069104662d684570c360f3413986a0816b001405a4103876e040a08bc3b70d0a03cc0468003000a18546208dbf1aaa040c6ee8117026a08c40358a6706ce0eb4041804309de0d7c6f883ab1f5e0bbc6d38ce302e209e492f41178bfa00146aa8dbf188218540db8d8309aa1c5444688310f02338c1b383ad0186059c4478de68207001430a807906cd03ce00283b70cc503ae6138cdd17fd02d630a8366813f164404f408d816a01bc075808d142103ae08380b5018a00142b187290cc5037e35188e881870eec0b3407f80fe20e205ac0c30ac601bc2018265039a02d43ee40c3800a185404940b581f6042c037824b23920a6407940ad988a309c607826717c1027e26e893080a7311460785af183900ae80985e1131d00160158053000600141c0837f0d1a2532015c02b000a1c6c30a80530117002417b88c9061a192c044c003248d0216118806b826a155c07b8103004e22cc213852880d3099426d8107021a1c0c00681b502820f2c02180f10e5a06c2015c05300560014034806b0d0a1a34001837f098629f2035c06b020a1c6c0048003000a003408b8721110e204c346837f150229cc53b8917141d01a60868053805612fc002837703fd00ae0028053000618541bf802a80a700141bb8162800b014c25e800480a701a400284bd00a501ae38d800900060ada029c053001a01ac1d2834d041a05cc48e80f9000a010c00187050ad202140aa861516f90216458842916c6052431f405380d603e41d2834d008602b4397891d000a1c142b48b63099201ac07c83a5069a010c056871b001224741f280050ad20834001800d010a2284224805302ca08fc06f4085896e499a029c00d00d60e941a6820d02e6014c04580f9008602b40018abd0e36002448e83e5000a15a40828615089209c40ad818906b60eac342868b19fe05ec67c86651499014e002806b074a0d341068043024900160358053074a0d34106871b0012000c382800d013e001405a85a1097e1dcc0b581a90f0603ac0424005813e01ac02980890006003405a80050186073c16040c383c21c6c284856f0cfe0e6480f400583c21c6c00483a5001a19fc1cc8e77195a001204fc06b074a0d34106871b0e5e027c14b80b510f6052c0b5409f80a601ac1d2834d041a010c0018705016a030c08c80ef02520b0404f41298e5e0802061c20d03ae207a05ac05300d301ac00182ba80a701ac1d2834d00d20434082820d0e360024001800d123a05cc0298139242e1b943b9405380d60e941a68069059a03e4021871b00121c14029872f01862d1c05a81bb0ee5003e398800e80d301ac0868105074a0d3410680430e360024001800d123a05cc0948069027105ce07c80430e0a07b446488b3115a05261168782825304a4029c06b0006185433f8052825301ac1d2891d0e36002407c810d020a0d34106804300061c1400686150e5e02b47e3811701861cf43b9826111b62af43908881106604a40c485d5022e0a2415a82bf212641742fc8263156504a62f7878f08de084c3c5881902ce27aa061c06b01f20e941a68043015a2474382872f1f8e0434082871b0012000c0069101016a0f8409c40b580d6000c08680f9074a0d3402180ad123a1c143978fc7022e1c6c0048105041a003430a85a3001e236c390888710261a2c1bf814915922b5448b8ac48147090c8ff406b80d6028c25f871b0d163cea051c1bd00d701ac05181e9014610c403540a3814612f405a40a381460034542870b0e36392429b872110fe20ec03580b50562158c89987c709a6207412783610a2218fa05ac29f014701ac03cc24b21b63f8416a81fa80d701ac2648078811b091c192828c80f301ac25e817280d701e414f84bf00d601e47038001016a232203cc06b00f20234047819d095502360358079047604d45ba84b110b612aa03cc07900d60a7c132800101ce381c3d587c5105a02ac17340838962039c129841d0f9d01e603580a300f2003423d813502860af42ab806f09622dd47ae872b1f2602340614079814601ac03c852f0962039c12987ab05b6090c20e87cf042a020a051c06b00f204d40a08207042a155c0738b7505b6020e041804480f309940a08207042a27c421386c480d701ac14184bf053d01ae141800d00d6041c03c406b801a04a4141871b1c922a1429b8721110e204c159824d05060a7c2b18403039a1a6c1d787dd055201ac051867916ea2292141ca3b0586047c094800d0e421a1414142c3820e01bc25380c502e50986397851b2249055638d80090ede04340aa88db04c219fc15a82c282ab022c33f837f02a90b0e1bf8ade81170dfc04542b38c2a0aca160c3a5069a08345558589116e09568bb836081bb152406e84db069a010c87485bc813f1c6c284800d01121f8c44088330ade47dc2c481e1013e17e41d5835b04aa) (q (ReplayFast.packedGroup 6 0xd341068061011615bc2848009043e00b407e8116805b07842c4814f005a407a045c1130165018602980bf00ca00240228005014a0234030810d0196192450b8db70296353a030c05300ca0024022800501c2018408980ca80c303845798b0d011a185404f808b01a219fc03040a580a602fc1d2834d041a01940048045000a03c4082891d021a02940ac816d8cfe06720acc60f02d90296065867f0d1606743078abd02b202946918cfb19de052c68341598baa09a40d28a4f1a4634046778d0702b232c20d2c1dd0cb641741319092833b37946a98d81029636f2078c0f1017d06561be89c281c3192407040b5816a29fa0a8c7b9069a0d741b08d270666213a05fc06500a6002430a80bf032a054417b88c903da02241cf850e832b019402980bf00121ee44e8815180ca014c05f8005021a00243468b9f17762e1c0a58b7881d719fc07540e186fa2802065cb0d16562b8c0a58af2817f01940228005017e1a3453f40bf8d1a02d61be897e811715d45868b2b033a038457989c5157d00fe0298065008a001430a803f01161a14593837d1411022e09a808b074a24741a684e51e6a07b202ac101019500fe029870500ca011430a8055223e00fc0828113002203f44558031122615bc2848043041a009c11680be807f01940298009000a065402980b5074a0d34106804500ca185402a911f001200140f08913045a02cc2b7858902a2055c01f40b3869a244c11680090e0a1fb438e881f0baa09a43d8861880ab014c0328009008a001430a8055020a044c00880fd0ade142402181a5041a02cc08bc00f022d069603e8335211d01560328053001200140ca81af00a602d4032800512260e941a6822d043e1c143c18619034a2c9402a867f0c1228120d7c053016a0194004800501e20656086868502a105b648083d282a3379c6df8d550296360a078c045036e014a075ca0506fa2c8a05ac065016902fe3d68b628167044c0b9405380ca011402981bd09860a6a056c68f0315027e50f864914c1023659586491bbd014e0de8b3700ca02340598045037a06ec002809f015a014c50e82f7119202fc15582ef20e645dc0c180f080a72874177816702da060c1d58052815b06ec4e8800500ca02340228ea5013e39240dd80ad1132204c0838c0f0b5a03ac2f0409f808a01947528005011a06f405981bb1472027c0a88a1d05ee232405f819482a339246078a1d01a30aac0b380d10756226c935409f808a019450e800500ca0114724808d1d4a027c5f08a39016606f40a88bff02b2073460e4159876216ac0d7817107910546397800500ca0114724808d1d4a054404fcbe1076228e40e88c0f015a12644498bff108a19fc34588d701022fc49188c1c811b06f459b808d008a019450e408d811a01940228ea5016606f40dd8005013e02fc15582ef02ce05b40c183ab1eb216bc82788c920e645dc078c0250c221d4c0ac409f8376274402280651d4a39240de8005209e1c441b98abf039e0cfc1d88893100e497c4ef816d052242bc58e85fd10ea135426c8ae3013e2c02046c04500ca06f40598e49011a2874002804500ca3b0c75281bb017e059c07888c9032b41cc8bb80170042065448140f182ce0eac155904f24d6034444d408d808a019450e8005008a01947618ea5016639240de80f10d16062c0eb904f011a0dcc55f8b0103a216ac17441d786e62afc57183b108ad03c60228065037606f40598ea51c921a2c0c581d7011a03c20ebc005008a0194761904f06e62afc0e78893108a235c9188b00839b023414d40b380ca00140e680b2839f099c55f41cd808a0194002868d24a106f600280652346019402280050d0a3aa20ddc065008a20a2032c45b00c906e64a6837514d505ce0b981b7874a2d640a2418f831e0dcc0db418f83722a1a033c06702ba1ca20a5c457079a1f52033c25506bd01961db81bb02960e945318045069a08348a2814500261064032861506fa3062032c419008a06ec0a583a5069a08345318615228a0514009806680af44ec39a91450f76106437f81bc802744ec39e873508320e941a6820d043e1bfc30480650dfa2c9481b85f50a46004c1f584d12426063c02b41bd9156148c4dc842904a2018c0f24055869a07842c48361045a01520ddc0450c2a106462541b986ea25520dbc37d131106d61be8992835306a454441b186fa262a0d4c37512ad0676387871115d9066e0cd837306fa266a0cdc9dd12c906264ae83751521052e1db814a82f723242ac873f011105de394913b0e7e022457b414b808a18545318419029644ec8a2873f0062304a0b9c03102a905ae83d9177239900c6008810f01fa00c20a5c045029505961be837312cd058e0b1837d06e6263a0b1c95906ea2a320aad22f028b0514836891282971854625414982e2307203dc14924c607f417382df00f60a440cd8177136905263fd880124461f2c4da819b052201ec17141178baa09a485c4045822e10640a48003008a18541ba8cc6808b045c20c8149008a185460c4149822e1eec08b9145022e116c0a581170832011400187290a5e058c342814902aa0dd40e98c0d09320eac1d881ff02ce2f7a0b1c685141627b44ec890b04d505561ba8c248297045c20c804500061ca42b0814b06ea16ca0a5c685139d05261ba8c4282730464092c6811e75) (ReplayFast.packedGroup 6 0x44ec394819b0e6a14bc209818f228a10dc0228abb0d22030a032c02902c630f4414802d0e0201948a28393008a063c3dd84d50a62066c2d6869708c6030c09183f1022a4482028c7010df61bdc302805080d73b4c013822304090186013813120e2436a028c9fb004d010609b907121b900fe303820f0c4500b60148005194a00b201cc5371efd00b60168029000a274a016c029000a0edc61f4029801600e4196802d0052023c01f82171ce2396c0ed828f088a10e486f403f805200e420c802d000a02145fd4029801600e457d800b00720cb420c802d000a2fec118855709561f3c03082db005100e6005803900a2010201cc03f00f200b40ec802d008200fc2a8806b1e762dc401c4079805a00fc3768041007e0e0c08d406b80164a04020c02d007e154400286ed17f500fe005803f00a200fc0028041013e127a020c02d008208c401f800d0e36002c0028ab900f212ac4848fbf01260724384853d0e463ab42698480808300fc00291b6807f00b401f8041228a2dc4423404180164a0401fc02d000a010401f8bfb046212ac03587c50b1d01864f884270d3501060168005007e2fec118806b000a00fc6d9802d17f608c455c8c31026a002c0008a5d03a2039c3d587c50106094c13e835f075602ac17180410fb201ec6694041878a0aac1d6403fa28a00b601684c90082002c01f8051842e014201fc041001a00b420c800500c200fc0468a6900fe001401684191c160104340812b1ee101fe38580ca808300b4264807f005a002c73886071cb60cb4097821705ce0104302802702d20a1c3d49261240a0d7c20c83bb25022bec8ec80f7024a067203fc02d0832023405b8005005a106403f812b1c15023625f802c80ff00b420c8005001636cc6ba8bfb00fe023404d826a80ff0cb43e782150146001420c8db31aea16b425f8107013a086c6878a5d099a365c3a181d10d0228bc1748dcd0556334a028ce73024d00b6005807f042e00b4028407f800a00b46f5802d00fe00141ee809f8d0e29a2049cfb51a9102364f185311a9100b61db802c80ff12f40168093020e00141db800b00f2023404f807f1c15027e00280610e2a00fc6f58fa311262254441809b001a047c390409b90660ca2049c00b005a01e41db8005018a0184046803f0e2a024c006811f1f6a1354391409394ba38b46a4408d9212371a030c11d1ae900fe7df8db2805b002c016845b007e085c028d28106e2049c423403f805a116c0028bfa805b002c0168217007e01440938371027101460059281005900fe005802d1cb61104394402d800a2fec89d8767000a1c6c01f806100a2246c5af85ad248a00b41d58ed120cd014629785390e5227e2005c00b099201440a384bd001501a622d882880cb06241b981b480a30144264800a80731a0408c400b801600e4032809f00d200e4032809f0d120292032c039001601940288069897e02b201cc0690072024c51d813e807300e459b80698126035c0498005093e1a248ad403981260034005806901c2376c01c8ad916e20ab4266813706be0d841d580dd046634cc55b877b092e1a643f8403980d20384049800d0016034401c8c111a6614dc03780bf050a462c600888109aa20cc27883f10bda20e47764039812601a407080d1055a00e4006809b023e0a1443f888721a2204c1908a3307ae023204dc38111b60a0411b8111202603fc5188eac8073008c38084b91cea026c125860108e600e482440e1812601a406bc0d104ba035c2028e730bda065c3bd40d186ee024a034c093000a46dc068823100d201ac5fc8083028103460028f150e0e00341bb8c07019714dc2d6826c8127002c00280931b66032c5cf80e10bda10143478d068197024c005896a8127024c028800b01962dc46ed84cd01a20376255806b03c5034606881028197024c005800518623ac403784ab046201ac5fc87c50f9e1074145409380a22cdc028800b0126032c05f80dd01c312fc6bf40dd8bda0fc420280dd01c21a3c69140e18bda0fc420280dd0d1e33bc67d80e5145903765dd8b8716f214c451640cb8206032c2f680d18d060462065c4050d1e3cea049c051097e024a059cb3d0d123102028c00b1bfe02cc00585ed080a014205fc563050247643c681790c02082c35940b380160d9a052c3771c09027e1bf9042811b1dec3419018811731547234065a4a22cf2029c6031121002e1db800a805b178422c8e588017002c20c805280171064016917904ba0ab40328a27001639cc1ba8be480cb1bfc3019036805b001420c802c80c3301c1ba89d680a730f43448165037101160d48373036100fe610837513cd00b619b8375166a1a24617401d992e188a002c065000a03cc032805300121c1405f83a5069a087c106802d1166007448e82f7119207b476d917e803b014c01680bf074a0d3410f8705041a00746508065008a0014075401d80a602fc1d2834d041a087c01688b300ca1c140228005007e0b0407e801d01d500fe02980bf074a0d34106802d00ca002406e402d80a602fc01f806500120014030802d123a0434130816c805b018402980bf074a0d34106821f00ca00243828045000a244c116808b0ade142406587ad005a09ec13b8f4105b23c4c046829711562d8a046c1e10b12241c79581571e4a064c4a5402d80ca001402980bf074a)))) (q (q (ReplayFast.packedGroup 6 0x6e3808095003600cc4a390e080671cd400d83a911ee03b43808083008a0ffc01940838752006c47b80ed040901ae2d0816f0b09006e1eb86b7003603dc035401b897e020c00d8085004600641ff90230bee0fac4174085810602541d48701096617c48d890808037000c110801a8107020c35b806b205e11e4392909881071014811407b800a227403d8003163901fe00287c880fb0a8c171407b800a05f203cc0050bbd01d64ad800506da2a9a034c899102616b40e885e480cf000c01b4065800a3a42031c0051f9500762d6801c80c300141018e45181d016629a8531131d015e0d3858480ab180c33482ab2416034c83180cc809b0884026405193060dac4a740458446083c0134043800a1042020c0051c2900f668184cd0bda05a402383df0c061cbc3809037004e07c45664009800a002470a4037800a215a00fc005003d00c60028356805f00145c8402d800a0752014c0051139005600a84bf194500561eb8014803b218c0ba40158d0a3242009c9390e4d00464868174801b0f0c02c400b80920c0c64a400580161c140068011000a1ccc3968739069a010c00a801304221cc43978e75085e34c477f87db1dae09143e880590a9e022a00ac2f70a1e2322002c011001a002c00286010dea1882002c00d00161c140088fd7000a0bdc464891d011205ec1cf80090a1d0016006800b0e0a00447eb8003000a011400a805500860d2c00e820d0a46009c2df81ad0aaa437a00ec00b0006004400680150086070422f8312802b002c0028003008a00346d4834c802300340058015002207cc0f690be8023002c00680150006004437b8739069a084402091208023002c00a8873001a000c00e834d00221cfc20c8009217e249c0a8401d800626da008c00b001a00544398003066a0d343dc8011009a1d0c00e8009016a01f48e8922f0082482c31182b903961b24028902d20ca00f41628f7c803b45140064015801a002c00a81f303da04d401287b9123a05ec00491da802b00540058003000a10640224015801a002c0018005002604140f981ed119200940fa891d066a05ec032911f00ce00dc1644013801a002c0018005228a0112006c00b0006005400684190012004c43987db003a1ccc8dc913906661fe461d401d802a004c300800b0e0a23143ed8047042217d40e18b9a8027002c0028003001a10640228009021a01e2006c00b001a003e3dd8008801b002c001800f10e60cd40098105003a1cd439c913b069a00a411687a700fa00343c140298e660d841ae855f22ea46143d2401d8026003c00a800b0e0a00a433d802f003a21a2014c60104221ee404b40138016000c0078873066a005430089130c4208b400e87350f061e9c89d8012803b1804382824f043a17d41288b9b206e0bfc0e181bf0039004e006807c801f002c00980570026002c07c8015021222c4082800f074a2474014835d08520abc32181590772018a014c00b0006004c086802d006201d2007c00b002604340018005066a00b40348075001e020c1b0400f801603e400a8109116204140018005049e022422f867b001e1ce41cf818d0a3632f425e8679028200a202bc3b7001100c654d8014805b0edc009c00b00060014022845b001600b400a80030062001402281130026015a016c00500160054382891304a200b403083a523ee03bc094819880c3000c0228c39182500b600a800b1226093c0028003008a1c1440f86190e6a424200ecabb0bda018a00ac00b00060054082801101fa05aa00ac00b00060054439802d00120074112807b00c2003446d8c73020203e464b822b22420fc403f868f122901fe470807e8107157c13a406180f6002c00a801d044a00b4439800318e603e405a80610d1e065203fc37f019101ee00a800b003a08944ff84050006325c890401d80160054043801d0006055200ec003021a102400e40618d1e2b4a016c0150016000c1c983b702a90056030802d0016002400a800300f3132403a4069962a00340344075800a01d41bf8dd51aea35240a58db280eb2bac5828b1702962b6a016c00b021a00b200ac00b00c200240168003000a447c0868069002a0dfc25e83dc802b002400a406995d62c5c0fc8b1480cf29e41bf8ba880cb1ee4004815d23b500561bf801480c3002c016800300c20e94033834c80c305dc016c003000a00b4022c075162a0df44fc402d80061c140b98145020205ac83d834d03ee1cfc39c88eb0df900a652e8cd31b2e068c14981711fbd00566d98dc71baa0ca46ba8dd1099e20c2005c005001600a400a8045098a0184032802d0c0203dc05e4065808a00542b4800b000a13140148061005a1f6c73a88c50c023b4c20681c5017a04c404c835f0fea46c42b9402d805a132400a402d8052005402284c500ca00a400a8045098a0014030800b080a00b2030cca513a5011600a802900d1010602087d0805b2e8c31240158052011420c8829005a10c400a402d805200b4022841910523924005807911ca031c03d8131002a472c1af888f1d490056014802d008a1064414800b018e008c00a8ed300c101e65429052808b002c0168ed30089019603c806480f73a9c81c4045805a011401483b700ca01ec2f680650cfa335a03dc029076e101403cc687031501960528c9c808b00b4014882902c601943ed83f10f76) (q (ReplayFast.packedGroup 6 0x34132800109b61c0c083810b00d22ecc5f7810d00963d34036806f00721a6c01f8c05002e24bc11440398002109c01c805b125e0b9a037c06f16d2012c034810700de000403680fb17de1a6c16a8c0504fd01b6036842b00d22ecc39e810d0846099434f914d012101b62a4806900da056c224406d89b61524294404b821a01b47aa804b01230cb4020404b80d209945f7804b00020ebc34d80911766027c337892f05c5027e034806d0d8e2eca025c025009501b60348bef04ca01b4025869a80db01a4211854904ca109c1d7806d0121012e30882a9009501a60838265151601a426d810b001a000438180de804f45ac01340779ff228ba034c5490e520fe407d810d05aa0102006c265000a1ccc397872d0e621cdc5d98ed70019005e050801701bd012e33a804b0cf1013e0e380848073181473e4011864e4632003c6870cfa001c00880770d0a027c6c940078d0a004403b80070cfa123c6a24007802201dc0348039017637342e488991026013c00389f881773c8c0344011802216b438883b103a20e3c22e401180d2004401c807b00ee16b40af80bb11262ce43428005192102ee01c88450d0a235c6cb401180ee01a436a85030c4e1a5c7d1868511262264422881311ae013c00880e7070a02ec69a89e1021a30541b2800518f102ee0c887470bba090405d86fb053a17643c581e3095e451c626877c81cf3e8c44986850d2e004442288d700ee01a401c867d1a8a364c7918dcc80ef01a403b83d70726039c34b8fa31132204c02780110cfa0edc4e640e79cea0f5c1c9867d091e352a04fc171076216ba03bc0691cea101401c86d50e8e01ec34b801100ee17b436440779cea00e403d8fa31132204c0278893108a235c44a8821100e10141c2800500ee0e24148836901ce027c6a985fb046a396c57140e78cfa368a04fc09f081d01de64089b10a0a31b2034c06901ce06441c28503000a0c6493588990d0a204c1db807680d3039c034839301d6123c67540eb81ce03ac1c983b124d62264409804f076e26f2073c03901ce01a403d80eb16ce33ba075c5ad0a6208f44198e671119039e4dd80398b5a265401c406980d23e8a071c36500e9038602c80030113038400fc0eb0112039c3b6801f01c6256c2d087c30cfe257a073c0e301ce256a00fc0eb0832007a075c0c901c61a144ad401f92c6038c00f895a811302244b140e381d6038c01740eb8d0e19f44a983d712bd039e345895281c71064064c0c301922a52061c005155a038c0028aad018a2c9c0618b0b0ada219c594914515e203940868ae081cb0ecc22b40e386da2582070c0051505037600281ea81af001445440d3800a3d5a068c0051c4103360028eaa810b021462040cb800a1932064c0051ca5030e064896106da030a064c4c5164e031600290c08187001455640bf8e6618043808ed3013a16fa05bc2cd01c61b9a033c067015502d64199140815b00f48924067876e019a055c0051cbd01f61d0832700f9025e02883450006025c59340a580de00ba051c06f0081027e2b08563005d016601580890f762662015c0ab0056016404f8996805702ac4cd802b228a02aa02cc059133602ac051802b88b600aa02cc0ab0ac20292015c989131e262c02c84d5005602b44c880b504de13c205ac3f3097e261a056c98b04d620cc44683f10fb617b44c980810d320072055c089133100ae4cb802b2342264420285ed038d00ae4c4898b00b21d1c4c789870056215400e88330d2a3b7c446808102a62642052c08922b22662051c0891eaa266204fc3930d0a264204eca7b0c41026e1b28005193d02660028a54812f0dac00a40938eda0102047d13b0081022e37f8705008100560028bd1011632444398b4d011e00144398b4d0d1e0054631408f8d06327a045c0050116005433f8c9e811700148c9406780ce00143f3808b00ea019c643408b80ea019c001808b06d62562045c36d00eb019c002808b00ea1f9c5e3837d00062a9203ac08b012601d404b800506ea0df4047868d1659023e00280030d1a29b203ac08f00060df403a4097805e022c00280970136022c34584bf0131026e04d85ad0e22022c29c8093000a074c1ba845d07560ec43428629179e449c628409b805e022c3dd800506ea0df45e9800315610266002837506fa2efc0018a9c812f0dd41be91451786000c5504093805e1eec045800501260dd404b8bc117a6052c8a28bc2812f022c1be87bb000a000c54f8ab102963bda049c393005d023e00283751791022e017808b0ac200140459159135e1a141c989a8811b152c394408b800a019c4d389a1011226c43dd91451366268c04589a90d161a144cf84bf135d022e2d684d50a62178442a88531066434427883f10fb617b44d58f5f1359022638d802e80cf116c017403b800a00ea017c067005d021e17a8126810b1c6c028c0051bd100660128019045d00ee4d28050806f189431088c5081a00dc4bc813703b500de01d86210c0e231401b825704bd00ee8a28e73024e05a40994037806e18943108439081a11144f988bc806f00ec1fd8037102a4514020403b806e00ec5324037a28a00dc0118021228a19ec0204073874e0c72035c0950fbe01cc23487311122053433b86fb0de60a94035855d05cd020e2f78f6d004d01ce0c084eb1f5d00ce107822300e5) (ReplayFast.packedGroup 6 0x21aa014c5ed07f600a439f873d0c0602740b48033007a29d40f885ef1112020c4f540338bda0fec00e873f0c0602740198ddb1ce22224654908b061e010e052828c806700cc00e85ed07f61dcc17c80410077180c0b488bb220500ce30185ed07f6007439f873d0066015c3378395008220f40904033803205a42758583117600cc5cb40298c0602740b4846900a6418c18581f10bde0a74257875510ba499a012c0070c0602740148ddb0bde0092014c603000e477400281690b861cc45cd401d803a05a401488bb00761ca2014c603004b006439886fc803f038c02c401d8032180c04e87311bb617bc37e4007803e00948a2800700b6001c6018005178a027c00e8c15004a0e4c5fa802901ca019a014c4c50049007600e8047003a001c062401d8052001c00e80030d0a306a016c2ab09ee01243e4831101d10076342801d0053001c014801506da0382014ccab0049001e1b28005004a001c016868501a5001e1b28025000a31e401480070d122d1400d868718b500b601c80b480571a4434b80e6800f001c00f845b019500a620c8c7e800f00e4014801f004a001c0508cab005500a60028911004a32ac003c01f01760144014801f000a032c0218365147a312404f80070059010e00f80430195014600f80668053009400f8029008700e41db805880530d94002802918fa19f463f402da28a31ba014cc7f002a2a8c3428c7900aa037a012c0cb003f00940148cab003d00a60168685005100960018043004900a602880030051007e001801500ea0db400f405190e6014402e83d71b410176028802d00061a1c00a8ac6805b000c01640518086000c20c8024808f000c00a80d08087001400180151c3900b600a80c28053005457c4025802a2c02011c39f221a0b7c172832f034212fc90d401980de006437f87050145006600c807d0e761bfc38280410dce0a341878a10803b00540644019803201f437f870500de1f3c0204019803a0064382807d1d721bfc77186dd00a10066045800500fa1d0439d86ff086a0064049802500461104014828d1de23bac92c81df1fb61c7c4908ecc805310d403e8ebb00de0a347a88249094602dc42d83d11cd5006621a808b00de01f43808703003200a4220828d1ea2380c12484a3005a01c405b885b1bdd00b637f87050e06019403784bd015202ac29880608053022c002807d08820a347048e0303de2d9438f80431c190066023808f0116001403e87010de61cec37f870501260094146801904b2077c060849300a2005c014802d0c8a01fa00cc08b00fa1c0404d828d0e0a024c00c82bd07aa008c023808f086a00e400a862704923d4425180b70322017405780d91016134205bc7030e0a4792057c03900fa386c7118e29019e12440b0409b81160fdc049c0470e0a01f438087410e06105424484c109620a340f78b5d0f7e0b8a047c7010e0602ba00ec08b07e21c0437f8705003a024c00b84bd0156012c37f87050e060194380801700a201bc03e828d03de023c786864500f61e6c7a88061087614c4782408f8dfe1c14381806500a201bc002807d00861e6c7a88061087614c476086db1e01010e379873b0dfe1ecc0ef86750395007603e828d061e07bc047869107e21c0437f8705000a01bc12d8017089215a43cd852f0156018433f801d01ae45a402140938e021bfc3818705002e01941f98098811f01f414681ef000a15aa03fc6ff0d92072c786407d8dfe01f43808705002e1a14028407d8dfe1c143c2804080df1bfc017406d8b5601ba009c2ab0025018e193820880bf21cc0224043801e020402187bb0135010e00281d50086012c00783d700c5010e021805f00da008c156406d800a075403e805f0e02180c021872d00d901f6025800f024e018a036d03713e9010e007804280bf012c0078062806f1ea419682171741004601b83a100be004439980bf094206ac83586c7068e011202fc4c90022330401b4045960e010201bc0050ee2017c01b806d01720a8c03e80450046031a022c011074201141ca834302fe12fc767406d80be004405f808f00220e84024405f8742017c063817f1582443202fc05f22422334008806d000a3fe48eb807d078d01b61d087330e020e5c06380f50df9017e008860100be13dc0368afb00fe023e04980b680ff017c0368afb10c2031c0c291d91ce603ac020406d80be292c430405f802201fc1d086010df6017c00887331da61324380906b11a2023c39e876d0b0a2b440ea8fdb00d9023e3008011074241ac373832d011d00460088a10817b180c8e080bc81d70e8439981b3068d039e8c3807a802b0dac1b980e706fe0052073c3b700e9037e3448b4481a732ac63f40d1800a2a8a062c005178902ee60d80051f1d02d6002890480231da4008409f813e028600787bb0195027e050809f183d0286002800316060dac641409f800a3e2a01dc0390ada00ea048c00f0ece0102046c7131b49004e1d185a10e5e004c3e9406f816a08f2036c2690c5601ea02ac21700a901ae36f806a80d313240334031830a00c2013c7310e0a060c039810f01fa0a9c2f780271ffe21340c3405b80720162025c04b0e361a2c0698685097e0142025c00300961a14062404b800a000c25f813a807f041c017403986da050c03a401780c60344618400d82922f82000c08d005e))) (q (q (ReplayFast.packedGroup 5 0x11c009800700ce00b4002804d08aa224c403800b00a204f4000400b8016059a009c0290066013a003c03b002600640038028803300cc009c08500ae1a1c34280530036005a003c72f00760024023801d002e1a34345804100a600640318013006a00940338051096a001c0168027007e012a013c5a1012a01b426b8ccf005e216c74f401d8012011c01d88850992180c1eb91210096019c02983f10d1e010433480ad018e014402d83b1004e00740034027825a224c41988f9161e3372006c3d700a50006003800d00a20004425880d24ae009a000c02b010a000401480338d0619fc0208031808a005a000c0510762199402a8033052200c41b48677002e112c34680b100820004025403380a20ec40158085071a203444d8033006e1d442d58068806f1ba43a4802e80670ec454c86610dd2016c3da857a805701442b886d50d0e1a14027805700a6005c00d803b001a0ec433280550002012c01580b108960b1c018c691011a009a015c3b11096204440688990542428414886eb00561d3a017c5771096204440688990b9500b62d285ab0b5a001c9268054804f0014026400f8006010a004c00916a22842004c7bb0012036c01440098012003c341802380420102004c0090cbe00dc0174011802a00ca005c00b097e004405e80228023002c00840238062005a005c4bf00920e8400780230442005c0058027000a00b433f80288017012425f8005001e0e84005807680c30054021404980920aac0148873005d0126155801180520044017c67f002d00a60028049002a0d94017800301010086010802880570084015400d8042003202ec021012d016e010807a80b300840534057804202ca01ac021006901560108c0e80a700845f8405180422f82026c02117a1012e0108bfe8093008464f404780423112021c02115a501060108b3c807b008453f403b804228e2019c021152d00be0108b22804b1cbc01283a900d5008600281d500961c6c00b83d700421a3c017803b006500be00281d500961c6c00b8087042208945d7802e807700140ea804b0e36005c0268371008100ce0028cb680631a2c04c401d8ae2007406a4029800a3e0a013c3a7001e16540c1807311ce151c14a82a3004e17040cf8ec71309005e03c8003002d006600c82fc804b006487040218e36026400180dc803b001c012801d00420ab404840218032180c04e80210be900762f683fb003a1cfc301809d02d200a433a867303e211b401888890cb600cc3eb83070076010c11340338c0619d40b4865906e221cc02040318c0600a433a8309078a17b40b48603005219d40f887d10e7e00c2014c029000a) (ReplayFast.packedGroup 2 0x8436a800d0001003e34280170cfa00a4343800f0002000c0f38060801f1a1400b867d00520dc4066400d8006005402c400b801e0262004c0030045001e01c801e800b106402f40018002021434280170d0e014c02b928100210006009800100821a34347800d002d000600080530d1600c2000c4c30012)) (q (ReplayFast.packedGroup 1 0xc00a8039076e0222002c7290003000400680150012017400280170d16002a004c01500121a3c0054009802a002401e400d897e0174000c689001e) (ReplayFast.packedGroup 0 0x28003000e15b400040038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42586 : (runProg 6 (evenMask 217) (s42586,get4 s42586 0) p42586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h74 h79 h89 h96 h100 h104 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s42586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,Z7440,(R u1 Z3 1)⟩,⟨Z885,Z4896,Z885,Z885⟩,⟨Z1746,Z5381,Z1746,Z1746⟩,⟨(R u121 Z2535 121),Z6008,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,Z3859,Z7706,Z268⟩,⟨Z1002,Z5072,Z1002,Z1002⟩,⟨(R u54 Z1934 54),Z5486,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6368,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u74 Z476 74),Z4562,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u71 Z1161 71),Z5170,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z5730,Z2183,Z2183⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6694 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z632,Z4783,Z632,Z632⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5280,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2332,Z5812,Z2332,Z2332⟩,⟨Z3325,Z7005,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7486 u116 116),(R u65 Z31 65)⟩,⟨Z908,Z4931,Z908,Z908⟩,⟨(R Z1790 u36 36),Z5397,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6076,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z302 7),Z4014,(R Z7785 u116 116),(R u7 Z302 7)⟩,⟨Z1049,Z5093,Z1049,Z1049⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5505,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2848,Z6448,Z2848,Z2848⟩⟩,⟨⟨(R u74 Z492 74),Z4650,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1202 32),Z5187,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2233,Z5751,Z2233,Z2233⟩,⟨(R (R Z3092 u58 58) u64 64),Z6768,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u74 Z683 74),Z4803,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u126 Z1535 126),Z5297,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),Z5832,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z7193,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z7582,(R u65 Z68 65)⟩,⟨Z944,Z4964,Z944,Z944⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5415,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6212,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4182,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,Z5114,Z1079,Z1079⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5562,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2865,Z6518,Z2865,Z2865⟩⟩,⟨⟨(R Z545 u79 79),Z4740,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u57 Z1248 57),Z5211,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2258,Z5772,Z2258,Z2258⟩,⟨(R u126 Z3206 126),Z6835,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4856,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5317,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2429,Z5851,Z2429,Z2429⟩,⟨Z3447,Z7261,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3789,Z7637,(R Z164 u36 36)⟩,⟨Z973,Z5049,Z973,Z973⟩,⟨Z1898,Z5461,Z1898,Z1898⟩,⟨(R u54 Z2722 54),Z6292,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z368 71),Z4313,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),Z5154,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),Z5583,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2913,Z6620,Z2913,Z2913⟩⟩,⟨⟨Z579,Z4765,Z579,Z579⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5261,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R u100 Z2282 100),Z5793,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3260 u123 123),Z6913,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4877,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),Z5338,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5869,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3501,Z7347,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,Z7458,(R u1 Z13 1)⟩,⟨Z892,Z4901,Z892,Z892⟩,⟨(R u100 Z1752 100),Z5385,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2544 121),(R Z6022 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,Z3866,(R Z7721 u116 116),Z287⟩,⟨(R Z1019 u116 116),Z5079,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u104 Z1963 104),Z5492,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6392,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u74 Z480 74),Z4586,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u71 Z1169 71),Z5174,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,Z5738,Z2198,Z2198⟩,⟨(R u57 Z3020 57),(R Z6704 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4789,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5284,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2345,Z5817,Z2345,Z2345⟩,⟨Z3333,Z7023,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z7510 u116 116),Z35⟩,⟨Z912,Z4936,Z912,Z912⟩,⟨(R u100 Z1794 100),Z5402,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2619,(R Z6094 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z4033,Z7793,(R u7 Z306 7)⟩,⟨Z1056,Z5097,Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z5534,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z6468,Z2852,Z2852⟩⟩,⟨⟨Z515,Z4686,Z515,Z515⟩,⟨Z1215,Z5191,Z1215,Z1215⟩,⟨(R Z2239 u123 123),Z5755,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z6787,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z691 74),Z4807,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u126 Z1546 126),Z5301,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2403,Z5836,Z2403,Z2403⟩,⟨Z3388,(R Z7200 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,Z7606,(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z5006,Z950,Z950⟩,⟨(R (R u100 Z1868 100) u116 116),Z5423,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2670,Z6236,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z336 7),Z4230,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z5141,Z1088,Z1088⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5570,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2872,Z6532,Z2872,Z2872⟩⟩,⟨⟨Z553,Z4748,Z553,Z553⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z5218,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u100 Z2270 100),Z5777,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3228,Z6853,Z3228,Z3228⟩⟩,⟨⟨Z758,Z4862,Z758,Z758⟩,⟨(R Z1605 u79 79),Z5321,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2435,Z5856,Z2435,Z2435⟩,⟨Z3455,Z7279,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z184,Z3821,(R Z7658 u116 116),Z184⟩,⟨(R u28 Z979 28),Z5055,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1905,Z5467,Z1905,Z1905⟩,⟨(R Z2745 u61 61),Z6316,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4350,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,Z5158,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z5711,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z6632,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z587 74),Z4769,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u28 Z1398 28),Z5265,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2286 100),Z5797,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3292 126),Z6942,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4884,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),Z5367,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5956,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3517,Z7367,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,Z7464,(R u1 Z18 1)⟩,⟨Z899,Z4905,Z899,Z899⟩,⟨Z1757,Z5389,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6040,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z291,Z3881,Z7729,Z291⟩,⟨Z1023,Z5083,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5497,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z6416,Z2825,Z2825⟩⟩,⟨⟨(R u74 Z484 74),Z4606,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u71 Z1175 71),Z5179,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2213,Z5742,Z2213,Z2213⟩,⟨(R u57 Z3030 57),Z6725,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,Z4793,Z652,Z652⟩,⟨Z1487,Z5288,Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z5823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,Z7031,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z7535,(R u1 Z41 1)⟩,⟨Z916,Z4945,Z916,Z916⟩,⟨Z1805,Z5406,Z1805,Z1805⟩,⟨Z2635,Z6176,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z315 7),Z4058,Z7837,(R u7 Z315 7)⟩,⟨Z1067,Z5101,Z1067,Z1067⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5540,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2856,Z6484,Z2856,Z2856⟩⟩,⟨⟨Z522,Z4714,Z522,Z522⟩,⟨Z1227,Z5199,Z1227,Z1227⟩,⟨Z2243,Z5759,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6793,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u74 Z696 74),Z4811,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u32 Z1557 32),Z5306,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2413,Z5840,Z2413,Z2413⟩,⟨Z3425,Z7221,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,Z7619,(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,Z5017,Z961,Z961⟩,⟨Z1876,Z5428,Z1876,Z1876⟩,⟨Z2677,Z6252,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z342 7),Z4270,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5145,Z1105,Z1105⟩,⟨(R u104 Z2080 104),Z5574,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2876,Z6578,Z2876,Z2876⟩⟩,⟨⟨(R u28 Z563 28),Z4753,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),Z5227,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2274,Z5783,Z2274,Z2274⟩,⟨(R (R Z3234 u61 61) u64 64),Z6866,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u32 Z774 32),Z4866,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5325,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2444,Z5860,Z2444,Z2444⟩,⟨Z3470,(R Z7288 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z188,Z3830,Z7675,Z188⟩,⟨(R u28 Z984 28),Z5063,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1919 u69 69),Z5474,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2764,Z6328,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z424 65),Z4390,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5162,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5717,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2950 121),(R Z6646 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z609,Z4775,Z609,Z609⟩,⟨(R u28 Z1404 28),Z5270,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2295,Z5803,Z2295,Z2295⟩,⟨(R u126 Z3304 126),Z6965,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4888,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5371,Z1712,Z1712⟩,⟨(R u104 Z2488 104),Z5972,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3524,Z7387,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7477 u116 116),(R u65 Z23 65)⟩,⟨Z904,Z4915,Z904,Z904⟩,⟨Z1782,Z5393,Z1782,Z1782⟩,⟨Z2576,Z6056,Z2576,Z2576⟩⟩,⟨⟨(R Z295 u69 69),Z3885,Z7776,(R Z295 u69 69)⟩,⟨Z1044,Z5087,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5501,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,Z6428,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z488 74),Z4633,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1196 32),Z5183,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2222,Z5747,Z2222,Z2222⟩,⟨(R u57 Z3034 57),Z6758,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4797,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1497,Z5292,Z1497,Z1497⟩,⟨(R u126 Z2388 126),Z5827,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z7179,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3715,(R Z7555 u116 116),(R u74 (R u65 Z63 65) 74)⟩,⟨Z940,Z4950,Z940,Z940⟩,⟨(R u100 Z1848 100),Z5410,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,Z6192,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z4130,(R Z7849 u116 116),(R u71 Z321 71)⟩,⟨(R Z1074 u69 69),Z5110,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5558,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2860,Z6502,Z2860,Z2860⟩⟩,⟨⟨(R Z540 u79 79),Z4733,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1232 u96 96),Z5204,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2249,Z5768,Z2249,Z2249⟩,⟨(R u126 Z3199 126),Z6812,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4824,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,Z5310,Z1590,Z1590⟩,⟨Z2425,Z5846,Z2425,Z2425⟩,⟨Z3441,Z7242,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7627,Z141⟩,⟨Z968,Z5043,Z968,Z968⟩,⟨Z1893,Z5455,Z1893,Z1893⟩,⟨(R Z2689 u36 36),Z6270,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4294,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1114,Z5150,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z5578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u54 Z2882 54),(R Z6596 u116 116),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u74 Z573 74),Z4761,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1384,Z5234,Z1384,Z1384⟩,⟨Z2278,Z5788,Z2278,Z2278⟩,⟨Z3247,Z6873,Z3247,Z3247⟩⟩,⟨⟨Z797,Z4873,Z797,Z797⟩,⟨(R u1 Z1666 1),Z5333,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2452 u79 79),Z5864,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3489,Z7303,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R Z7683 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨(R Z1923 u69 69),Z5482,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2770 u118 118),Z6348,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u74 Z469 74),Z4418,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u7 Z1146 7),Z5166,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u74 Z2166 74),Z5722,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z621,Z4779,Z621,Z621⟩,⟨(R u28 Z1409 28),Z5275,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5808,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,Z6988,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z856 65),Z4892,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1740 100),Z5376,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u104 Z2500 104),Z5988,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3550,Z7417,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z7441,(R u1 Z5 1)⟩,⟨Z887,Z4898,Z887,Z887⟩,⟨(R u100 Z1749 100),Z5382,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2538 121),Z6014,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z269,Z3860,Z7712,Z269⟩,⟨Z1008,Z5073,Z1008,Z1008⟩,⟨(R u104 Z1951 104),Z5487,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6376,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u74 Z477 74),Z4570,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u71 Z1163 71),Z5171,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z5732,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6696 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z635,Z4784,Z635,Z635⟩,⟨(R u28 Z1414 28),Z5281,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2339,Z5814,Z2339,Z2339⟩,⟨Z3326,(R Z7007 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7495,(R u65 Z32 65)⟩,⟨Z909,Z4933,Z909,Z909⟩,⟨Z1791,Z5399,Z1791,Z1791⟩,⟨(R Z2611 u118 118),Z6078,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z303 7),Z4018,Z7786,(R u7 Z303 7)⟩,⟨Z1051,Z5094,Z1051,Z1051⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5506,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2849,Z6452,Z2849,Z2849⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨Z1205,Z5188,Z1205,Z1205⟩,⟨(R Z2236 u123 123),Z5752,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3118 u116 116) u123 123),Z6773,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z685 74),Z4804,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u126 Z1536 126),Z5298,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2396,Z5833,Z2396,Z2396⟩,⟨Z3384,Z7196,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3733,(R Z7586 u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨Z945,Z4965,Z945,Z945⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5416,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2665 u123 123),Z6220,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4210,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u54 Z1080 54),Z5138,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u104 Z2070 104),Z5564,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2866,Z6520,Z2866,Z2866⟩⟩,⟨⟨Z546,Z4742,Z546,Z546⟩,⟨(R u57 Z1253 57),Z5213,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2261,Z5774,Z2261,Z2261⟩,⟨(R u126 Z3209 126),(R Z6837 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4857,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5318,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2430,Z5852,Z2430,Z2430⟩,⟨Z3451,Z7262,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3793,(R Z7641 u116 116),(R Z165 u36 36)⟩,⟨(R u28 Z975 28),Z5051,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1899,Z5462,Z1899,Z1899⟩,⟨(R u54 Z2723 54),Z6300,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4330,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1126 u118 118),Z5155,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2121 121),Z5584,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2914 104),(R Z6622 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z581,Z4766,Z581,Z581⟩,⟨(R (R Z1393 u89 89) u123 123),Z5262,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u100 Z2283 100),Z5794,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3261,Z6921,Z3261,Z3261⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4881,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u65 Z1695 65),Z5363,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5870,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3503,Z7349,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R Z7459 u116 116),(R u1 Z15 1)⟩,⟨Z894,Z4902,Z894,Z894⟩,⟨(R u100 Z1753 100),Z5386,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2547 121),(R Z6024 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3868,Z7722,Z288⟩,⟨(R (R Z1020 u92 92) u116 116),Z5080,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u104 Z1965 104),Z5494,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6400,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u74 Z481 74),Z4590,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u71 Z1171 71),Z5175,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z5739,Z2207,Z2207⟩,⟨(R u57 Z3021 57),Z6708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4790,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5285,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2346,Z5818,Z2346,Z2346⟩,⟨Z3337,Z7024,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7520 u116 116),(R u1 Z36 1)⟩,⟨Z913,Z4937,Z913,Z913⟩,⟨(R u100 Z1796 100),Z5403,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2620,(R Z6096 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z308 7),Z4037,Z7819,(R u7 Z308 7)⟩,⟨Z1058,Z5098,Z1058,Z1058⟩,⟨(R u71 Z2021 71),Z5537,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2853,Z6470,Z2853,Z2853⟩⟩,⟨⟨Z517,Z4706,Z517,Z517⟩,⟨Z1220,Z5192,Z1220,Z1220⟩,⟨(R Z2240 u123 123),Z5756,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6789,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z692,Z4808,Z692,Z692⟩,⟨Z1553,Z5302,Z1553,Z1553⟩,⟨Z2404,Z5837,Z2404,Z2404⟩,⟨Z3390,Z7209,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,Z7612,(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z5008,Z952,Z952⟩,⟨Z1871,Z5425,Z1871,Z1871⟩,⟨Z2671,Z6240,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z337 7),Z4246,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u54 Z1089 54),Z5142,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5571,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2873,Z6572,Z2873,Z2873⟩⟩,⟨⟨(R u28 Z554 28),Z4749,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u74 Z1331 74),Z5219,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2271,Z5779,Z2271,Z2271⟩,⟨Z3231,(R Z6854 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u32 Z770 32),Z4863,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5322,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2438,Z5857,Z2438,Z2438⟩,⟨Z3456,(R Z7281 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3823,Z7661,(R u100 Z185 100)⟩,⟨Z980,Z5057,Z980,Z980⟩,⟨Z1909,Z5469,Z1909,Z1909⟩,⟨Z2757,Z6322,Z2757,Z2757⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4354,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u7 Z1132 7),Z5159,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z5712,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2941 57),Z6638,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z597 u92 92),Z4770,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5266,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2287,Z5799,Z2287,Z2287⟩,⟨(R u126 Z3293 126),Z6943,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4885,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5368,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u104 Z2482 104),Z5964,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3519,Z7384,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7468,(R u65 Z19 65)⟩,⟨Z901,Z4906,Z901,Z901⟩,⟨Z1758,Z5390,Z1758,Z1758⟩,⟨Z2556,Z6044,Z2556,Z2556⟩⟩,⟨⟨Z292,Z3882,(R Z7730 u116 116),Z292⟩,⟨Z1032,Z5084,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z5498,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,Z6420,Z2826,Z2826⟩⟩,⟨⟨(R u74 Z485 74),Z4614,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1177,Z5180,Z1177,Z1177⟩,⟨Z2214,Z5743,Z2214,Z2214⟩,⟨(R u57 Z3031 57),Z6727,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z654,Z4794,Z654,Z654⟩,⟨(R Z1494 u89 89),Z5289,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨(R u126 Z2382 126),Z5824,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,(R Z7032 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7537 u116 116),(R u1 Z42 1)⟩,⟨Z917,Z4946,Z917,Z917⟩,⟨Z1817,Z5407,Z1817,Z1817⟩,⟨Z2651,Z6180,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z4062,(R Z7838 u116 116),(R u7 Z316 7)⟩,⟨(R Z1070 u69 69),Z5105,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2058 104),Z5545,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2857,(R Z6488 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z523,Z4718,Z523,Z523⟩,⟨(R Z1229 u96 96),Z5200,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2245,Z5761,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6800,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z702,Z4812,Z702,Z702⟩,⟨(R u32 Z1560 32),Z5307,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2415,Z5841,Z2415,Z2415⟩,⟨Z3427,Z7223,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,Z7620,(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z5036,Z964,Z964⟩,⟨Z1879,Z5429,Z1879,Z1879⟩,⟨Z2679,Z6260,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z361 71),Z4278,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5146,Z1108,Z1108⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨Z2877,Z6580,Z2877,Z2877⟩⟩,⟨⟨Z564,Z4757,Z564,Z564⟩,⟨(R u28 Z1347 28),Z5229,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2275,Z5784,Z2275,Z2275⟩,⟨(R (R Z3235 u61 61) u64 64),Z6870,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4868,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5326,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2449 u79 79),Z5861,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3471,Z7296,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R Z7676 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z985 28),Z5064,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1920 u69 69),Z5476,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2766 u118 118),Z6336,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5163,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z5718,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z2951 121),(R Z6648 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z611,Z4776,Z611,Z611⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5271,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2310,Z5804,Z2310,Z2310⟩,⟨(R Z3315 u96 96),Z6976,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R u65 Z847 65),Z4889,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5373,Z1729,Z1729⟩,⟨(R u104 Z2489 104),Z5980,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3525,Z7392,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7478,(R u65 Z25 65)⟩,⟨Z905,Z4916,Z905,Z905⟩,⟨(R Z1787 u36 36),Z5394,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u54 Z2579 54),Z6058,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R Z296 u69 69),Z3886,Z7778,(R Z296 u69 69)⟩,⟨Z1046,Z5088,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5502,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z6436,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z489 74),Z4634,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1197 32),Z5184,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2224,Z5748,Z2224,Z2224⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4798,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R Z1498 u89 89),Z5294,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u126 Z2390 126),Z5828,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7561,(R u65 Z64 65)⟩,⟨Z941,Z4952,Z941,Z941⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5412,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6200,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z322 71),Z4162,Z7850,(R u71 Z322 71)⟩,⟨(R Z1075 u69 69),Z5111,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u104 Z2064 104),Z5559,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2862,Z6506,Z2862,Z2862⟩⟩,⟨⟨(R Z541 u79 79),Z4734,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1233 u96 96),Z5205,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2252,Z5769,Z2252,Z2252⟩,⟨(R u126 Z3200 126),(R Z6816 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4825,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1592,Z5312,Z1592,Z1592⟩,⟨Z2426,Z5847,Z2426,Z2426⟩,⟨Z3443,Z7244,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z158,Z3763,(R Z7628 u116 116),Z158⟩,⟨Z969,Z5044,Z969,Z969⟩,⟨Z1894,Z5456,Z1894,Z1894⟩,⟨(R Z2690 u36 36),Z6272,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z365 71),Z4298,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1116,Z5151,Z1116,Z1116⟩,⟨(R u121 Z2112 121),Z5580,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,Z6600,Z2885,Z2885⟩⟩,⟨⟨(R u74 Z574 74),Z4762,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5258,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u100 Z2279 100),Z5790,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3257,Z6878,Z3257,Z3257⟩⟩,⟨⟨Z799,Z4874,Z799,Z799⟩,⟨(R u1 Z1672 1),Z5334,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2453 u79 79),Z5865,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3491,Z7314,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z247,Z3841,Z7699,Z247⟩,⟨(R u28 Z990 28),Z5069,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1924,Z5483,Z1924,Z1924⟩,⟨Z2771,Z6352,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z470 74),Z4514,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u7 Z1148 7),Z5167,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u74 Z2171 74),Z5723,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2961 121),(R Z6668 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,Z4780,Z623,Z623⟩,⟨(R u28 Z1410 28),Z5276,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5809,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3320,(R Z6990 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z859 u89 89),Z4893,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u100 Z1741 100),Z5378,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2503,Z5996,Z2503,Z2503⟩,⟨Z3563,Z7428,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,Z7455,(R u1 Z6 1)⟩,⟨Z888,Z4899,Z888,Z888⟩,⟨(R u100 Z1750 100),Z5383,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2541 121),Z6016,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z3861,Z7719,Z270⟩,⟨(R Z1017 u92 92),Z5077,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 Z1954 104),Z5488,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6380,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u74 Z478 74),Z4574,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u71 Z1165 71),Z5172,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z5734,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6698,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z644,Z4785,Z644,Z644⟩,⟨Z1447,Z5282,Z1447,Z1447⟩,⟨Z2342,Z5815,Z2342,Z2342⟩,⟨Z3328,Z7010,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z7499 u116 116),(R u65 Z33 65)⟩,⟨Z910,Z4934,Z910,Z910⟩,⟨(R u100 Z1792 100),Z5400,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6080,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z4022,Z7791,(R u7 Z304 7)⟩,⟨Z1053,Z5095,Z1053,Z1053⟩,⟨(R u71 Z2016 71),Z5507,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2850,Z6460,Z2850,Z2850⟩⟩,⟨⟨Z503,Z4666,Z503,Z503⟩,⟨Z1209,Z5189,Z1209,Z1209⟩,⟨Z2237,Z5753,Z2237,Z2237⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),Z6775,(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u74 Z689 74),Z4805,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u126 Z1544 126),Z5299,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2401,Z5834,Z2401,Z2401⟩,⟨Z3385,Z7198,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3735,Z7599,(R u74 (R u65 Z70 65) 74)⟩,⟨Z947,Z4971,Z947,Z947⟩,⟨(R u100 Z1859 100),Z5417,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2667,Z6224,Z2667,Z2667⟩⟩,⟨⟨Z334,Z4221,Z334,Z334⟩,⟨Z1082,Z5139,Z1082,Z1082⟩,⟨(R u104 Z2071 104),Z5565,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2868,Z6524,Z2868,Z2868⟩⟩,⟨⟨Z551,Z4745,Z551,Z551⟩,⟨Z1288,Z5214,Z1288,Z1288⟩,⟨(R Z2267 u36 36),Z5775,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6850,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4859,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5319,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2432,Z5854,Z2432,Z2432⟩,⟨Z3452,(R Z7263 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3800,Z7642,(R Z166 u36 36)⟩,⟨Z976,Z5052,Z976,Z976⟩,⟨Z1902,Z5464,Z1902,Z1902⟩,⟨(R u54 Z2729 54),Z6304,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4334,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1127 u118 118),Z5156,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2123 121),Z5585,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2924 104),(R Z6624 u116 116),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u74 Z583 74),Z4767,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5263,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2284,Z5795,Z2284,Z2284⟩,⟨(R Z3263 u123 123),Z6926,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4882,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1698 65),Z5364,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5871,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3505,Z7364,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,Z7460,(R u1 Z16 1)⟩,⟨Z895,Z4903,Z895,Z895⟩,⟨(R u100 Z1754 100),Z5387,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2548 121),Z6026,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3875,Z7727,Z289⟩,⟨(R (R Z1021 u92 92) u116 116),Z5081,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1975 u118 118),Z5495,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6404,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u74 Z482 74),Z4594,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u71 Z1172 71),Z5176,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2210,Z5740,Z2210,Z2210⟩,⟨(R u57 Z3022 57),(R Z6710 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4791,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5286,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2347,Z5820,Z2347,Z2347⟩,⟨Z3341,(R Z7025 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7521,(R u1 Z38 1)⟩,⟨Z914,Z4942,Z914,Z914⟩,⟨(R u100 Z1797 100),Z5404,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2623,Z6100,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z311 7),Z4042,(R Z7830 u116 116),(R u7 Z311 7)⟩,⟨Z1060,Z5099,Z1060,Z1060⟩,⟨(R u71 Z2022 71),Z5538,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2854,Z6472,Z2854,Z2854⟩⟩,⟨⟨Z518,Z4707,Z518,Z518⟩,⟨Z1221,Z5193,Z1221,Z1221⟩,⟨(R Z2241 u123 123),Z5757,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6790,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z693,Z4809,Z693,Z693⟩,⟨(R u32 Z1554 32),Z5303,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2407,Z5838,Z2407,Z2407⟩,⟨Z3422,Z7211,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,Z7614,(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z5009,Z954,Z954⟩,⟨Z1873,Z5426,Z1873,Z1873⟩,⟨Z2673,Z6244,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z339 7),Z4250,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,Z5143,Z1103,Z1103⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5572,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2874,Z6574,Z2874,Z2874⟩⟩,⟨⟨Z555,Z4751,Z555,Z555⟩,⟨(R (R Z1336 u89 89) u92 92),Z5220,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨Z2272,Z5780,Z2272,Z2272⟩,⟨(R (R Z3232 u61 61) u64 64),Z6857,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z771,Z4864,Z771,Z771⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5323,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2439,Z5858,Z2439,Z2439⟩,⟨Z3458,Z7282,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3824,Z7667,(R u100 Z186 100)⟩,⟨(R u28 Z981 28),Z5058,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1911,Z5471,Z1911,Z1911⟩,⟨Z2758,Z6324,Z2758,Z2758⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4362,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u7 Z1135 7),Z5160,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,Z5713,Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z6640,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4773,Z599,Z599⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5267,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u100 Z2288 100),Z5800,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3301 126),Z6953,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4886,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5369,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u104 Z2485 104),Z5968,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3521,Z7385,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7475,(R u65 Z21 65)⟩,⟨Z902,Z4910,Z902,Z902⟩,⟨Z1763,Z5391,Z1763,Z1763⟩,⟨Z2560,Z6048,Z2560,Z2560⟩⟩,⟨⟨Z293,Z3883,Z7770,Z293⟩,⟨Z1038,Z5085,Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5499,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,Z6424,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z486 74),Z4618,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1182,Z5181,Z1182,Z1182⟩,⟨Z2217,Z5744,Z2217,Z2217⟩,⟨(R u57 Z3032 57),Z6749,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4795,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1495 u89 89),Z5290,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u126 Z2384 126),Z5825,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3355,Z7173,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7553,(R u1 Z45 1)⟩,⟨Z926,Z4948,Z926,Z926⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5408,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2652,Z6184,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),Z4086,Z7839,(R u7 Z317 7)⟩,⟨(R Z1072 u69 69),Z5107,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u104 Z2059 104),Z5549,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2858,Z6492,Z2858,Z2858⟩⟩,⟨⟨Z529,Z4722,Z529,Z529⟩,⟨(R Z1230 u96 96),Z5202,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2246,Z5762,Z2246,Z2246⟩,⟨(R u126 Z3195 126),(R Z6804 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4818,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1566,Z5308,Z1566,Z1566⟩,⟨Z2417,Z5842,Z2417,Z2417⟩,⟨Z3428,Z7232,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R Z7621 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z966,Z5038,Z966,Z966⟩,⟨Z1885,Z5430,Z1885,Z1885⟩,⟨Z2681,Z6264,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z362 71),Z4282,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1110,Z5147,Z1110,Z1110⟩,⟨(R u57 Z2086 57),Z5576,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6588,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z565 28),Z4758,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),Z5231,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2276 100),Z5786,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3245,Z6871,Z3245,Z3245⟩⟩,⟨⟨Z780,Z4869,Z780,Z780⟩,⟨Z1659,Z5330,Z1659,Z1659⟩,⟨(R Z2450 u79 79),Z5862,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3472,Z7298,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,Z7677,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z987 28),Z5065,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1921 u69 69),Z5477,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2767 u118 118),Z6340,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4406,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z5164,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z5719,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,Z4777,Z615,Z615⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5273,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5805,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3317,(R Z6980 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z849 65),Z4890,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u36 36),Z5374,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u104 Z2495 104),Z5984,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3545,Z7405,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7483,(R u65 Z26 65)⟩,⟨Z906,Z4918,Z906,Z906⟩,⟨(R Z1788 u36 36),Z5395,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2596,Z6060,Z2596,Z2596⟩⟩,⟨⟨(R Z297 u69 69),Z3986,Z7779,(R Z297 u69 69)⟩,⟨Z1047,Z5091,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5503,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2842,Z6440,Z2842,Z2842⟩⟩,⟨⟨(R u74 Z490 74),Z4642,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1198,Z5185,Z1198,Z1198⟩,⟨Z2226,Z5749,Z2226,Z2226⟩,⟨(R u28 Z3080 28),Z6761,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u74 Z679 74),Z4799,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1499 u89 89),Z5295,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u126 Z2391 126),Z5829,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z7184,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3719,(R Z7562 u116 116),(R u74 (R u65 Z66 65) 74)⟩,⟨Z942,Z4958,Z942,Z942⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5413,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6208,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),Z4171,(R Z7851 u116 116),(R u71 Z328 71)⟩,⟨Z1076,Z5112,Z1076,Z1076⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5560,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2863,Z6508,Z2863,Z2863⟩⟩,⟨⟨Z543,Z4735,Z543,Z543⟩,⟨(R Z1234 u96 96),Z5206,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2254,Z5770,Z2254,Z2254⟩,⟨(R u126 Z3202 126),Z6823,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4849,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1594,Z5313,Z1594,Z1594⟩,⟨Z2427,Z5848,Z2427,Z2427⟩,⟨Z3445,Z7258,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z162,Z3764,(R Z7630 u116 116),Z162⟩,⟨Z970,Z5045,Z970,Z970⟩,⟨Z1895,Z5458,Z1895,Z1895⟩,⟨(R Z2691 u36 36),Z6284,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u71 Z366 71),Z4306,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1119,Z5152,Z1119,Z1119⟩,⟨(R u121 Z2115 121),Z5581,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u54 Z2891 54),Z6608,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u74 Z576 74),Z4763,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5259,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2280,Z5791,Z2280,Z2280⟩,⟨(R Z3258 u123 123),(R Z6879 u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4875,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u65 Z1689 65),Z5336,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z5866,Z2454,Z2454⟩,⟨Z3498,Z7326,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z259,Z3854,Z7701,Z259⟩,⟨Z997,Z5070,Z997,Z997⟩,⟨(R u54 Z1930 54),Z5484,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6356,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u74 Z472 74),Z4550,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u7 Z1149 7),Z5168,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u74 Z2175 74),Z5728,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),Z6672,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨Z625,Z4781,Z625,Z625⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5277,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2325,Z5810,Z2325,Z2325⟩,⟨Z3322,Z6991,Z3322,Z3322⟩⟩,⟨⟨Z864,Z4894,Z864,Z864⟩,⟨Z1743,Z5379,Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6004,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7430,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,Z7457,(R u1 Z7 1)⟩,⟨Z891,Z4900,Z891,Z891⟩,⟨(R u100 Z1751 100),Z5384,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2542 121),Z6020,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z271,Z3863,Z7720,Z271⟩,⟨(R (R Z1018 u92 92) u116 116),Z5078,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1957,Z5490,Z1957,Z1957⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6388,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u74 Z479 74),Z4582,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u71 Z1167 71),Z5173,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,Z5736,Z2196,Z2196⟩,⟨(R u57 Z3019 57),Z6700,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4788,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1461,Z5283,Z1461,Z1461⟩,⟨Z2344,Z5816,Z2344,Z2344⟩,⟨Z3331,Z7016,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3647,Z7506,(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z4935,Z911,Z911⟩,⟨(R u100 Z1793 100),Z5401,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2613,Z6092,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4029,(R Z7792 u116 116),(R u7 Z305 7)⟩,⟨Z1054,Z5096,Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z5508,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2851,Z6464,Z2851,Z2851⟩⟩,⟨⟨Z514,Z4670,Z514,Z514⟩,⟨Z1212,Z5190,Z1212,Z1212⟩,⟨(R Z2238 u123 123),Z5754,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3120 u92 92) u123 123),Z6784,(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨(R u74 Z690 74),Z4806,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u126 Z1545 126),Z5300,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2402,Z5835,Z2402,Z2402⟩,⟨Z3386,Z7199,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,Z7601,(R u65 Z71 65)⟩,⟨Z948,Z4978,Z948,Z948⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5420,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2668,Z6232,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z4226,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u54 Z1086 54),Z5140,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u104 Z2072 104),Z5568,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2869,(R Z6528 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u28 Z552 28),Z4747,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1290 28),Z5216,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2269,Z5776,Z2269,Z2269⟩,⟨Z3211,Z6852,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z725 7),Z4861,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5320,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2433,Z5855,Z2433,Z2433⟩,⟨Z3454,Z7266,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3806,Z7654,(R u100 Z183 100)⟩,⟨(R u28 Z978 28),Z5054,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1903,Z5466,Z1903,Z1903⟩,⟨Z2735,Z6308,Z2735,Z2735⟩⟩,⟨⟨Z387,Z4342,Z387,Z387⟩,⟨(R Z1128 u118 118),Z5157,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2125 121),Z5586,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2926 u116 116) u118 118),Z6628,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨(R u74 Z585 74),Z4768,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u28 Z1397 28),Z5264,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2285 100),Z5796,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3291 126),Z6940,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z811,Z4883,Z811,Z811⟩,⟨(R u65 Z1700 65),Z5366,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5872,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3506,Z7366,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7462,(R u1 Z17 1)⟩,⟨Z897,Z4904,Z897,Z897⟩,⟨Z1755,Z5388,Z1755,Z1755⟩,⟨(R u121 Z2550 121),Z6028,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z290,Z3880,(R Z7728 u116 116),Z290⟩,⟨(R (R Z1022 u92 92) u116 116),Z5082,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1977,Z5496,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6408,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u74 Z483 74),Z4602,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u71 Z1174 71),Z5178,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2212,Z5741,Z2212,Z2212⟩,⟨(R u57 Z3029 57),(R Z6712 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4792,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5287,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z5821,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7026,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,Z7533,(R u1 Z39 1)⟩,⟨Z915,Z4944,Z915,Z915⟩,⟨(R u100 Z1799 100),Z5405,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2632,Z6172,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z4046,Z7831,(R u7 Z314 7)⟩,⟨Z1064,Z5100,Z1064,Z1064⟩,⟨(R u71 Z2023 71),Z5539,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2855,Z6480,Z2855,Z2855⟩⟩,⟨⟨Z519,Z4709,Z519,Z519⟩,⟨Z1224,Z5197,Z1224,Z1224⟩,⟨Z2242,Z5758,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6791 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u74 Z695 74),Z4810,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u32 Z1556 32),Z5304,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2412,Z5839,Z2412,Z2412⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,Z7615,(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z5010,Z958,Z958⟩,⟨Z1874,Z5427,Z1874,Z1874⟩,⟨Z2675,Z6248,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z340 7),Z4254,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1104,Z5144,Z1104,Z1104⟩,⟨(R u104 Z2076 104),Z5573,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2875,Z6576,Z2875,Z2875⟩⟩,⟨⟨(R u28 Z556 28),Z4752,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z5781,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6863,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u32 Z772 32),Z4865,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1614 32),Z5324,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2441,Z5859,Z2441,Z2441⟩,⟨Z3469,Z7287,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3825,Z7674,(R u100 Z187 100)⟩,⟨Z982,Z5062,Z982,Z982⟩,⟨Z1914,Z5473,Z1914,Z1914⟩,⟨Z2761,Z6326,Z2761,Z2761⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4366,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u7 Z1137 7),Z5161,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z5715,Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6644,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z606,Z4774,Z606,Z606⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5268,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2291,Z5802,Z2291,Z2291⟩,⟨(R u126 Z3302 126),(R Z6957 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4887,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5370,Z1706,Z1706⟩,⟨Z2487,Z5970,Z2487,Z2487⟩,⟨Z3522,(R Z7386 u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7476,(R u65 Z22 65)⟩,⟨Z903,Z4914,Z903,Z903⟩,⟨Z1765,Z5392,Z1765,Z1765⟩,⟨(R u54 Z2572 54),Z6052,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R Z294 u69 69),Z3884,Z7772,(R Z294 u69 69)⟩,⟨Z1041,Z5086,Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5500,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z6426,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z487 74),Z4630,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u32 Z1193 32),Z5182,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2220,Z5745,Z2220,Z2220⟩,⟨(R u57 Z3033 57),Z6755,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4796,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1496 u89 89),Z5291,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u126 Z2386 126),Z5826,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,Z7177,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,Z7554,(R u65 Z62 65)⟩,⟨Z938,Z4949,Z938,Z938⟩,⟨(R u100 Z1846 100),Z5409,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2655,Z6188,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z4114,Z7841,(R u71 Z319 71)⟩,⟨(R Z1073 u69 69),Z5109,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5551,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2859,Z6500,Z2859,Z2859⟩⟩,⟨⟨Z535,Z4730,Z535,Z535⟩,⟨Z1231,Z5203,Z1231,Z1231⟩,⟨Z2248,Z5766,Z2248,Z2248⟩,⟨(R u126 Z3198 126),Z6807,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4820,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,Z5309,Z1579,Z1579⟩,⟨Z2423,Z5845,Z2423,Z2423⟩,⟨Z3430,Z7234,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,Z7622,(R u71 (R u65 Z127 65) 71)⟩,⟨Z967,Z5042,Z967,Z967⟩,⟨Z1888,Z5454,Z1888,Z1888⟩,⟨Z2684,Z6268,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z363 71),Z4286,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1113,Z5148,Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z5577,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u54 Z2879 54),Z6592,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u28 Z566 28),Z4759,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1358,Z5232,Z1358,Z1358⟩,⟨(R u100 Z2277 100),Z5787,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3246,(R Z6872 u116 116),Z3246,Z3246⟩⟩,⟨⟨Z795,Z4870,Z795,Z795⟩,⟨(R u1 Z1663 1),Z5332,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2451 u79 79),Z5863,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3488,Z7301,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,Z7682,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z988 28),Z5066,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1922 u69 69),Z5479,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2769 u118 118),(R Z6344 u116 116),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u74 Z467 74),Z4414,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u7 Z1145 7),Z5165,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z5721,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z6660,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z620,Z4778,Z620,Z620⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5274,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5806,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z853 65),Z4891,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1739 100),Z5375,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u104 Z2498 104),Z5986,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3546,Z7407,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7484 u116 116),(R u65 Z27 65)⟩,⟨Z907,Z4919,Z907,Z907⟩,⟨(R Z1789 u36 36),Z5396,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6068,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z298 u69 69),Z3990,Z7783,(R Z298 u69 69)⟩,⟨Z1048,Z5092,Z1048,Z1048⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5504,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2847,(R Z6444 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z491 74),Z4646,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1200 32),Z5186,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2230,Z5750,Z2230,Z2230⟩,⟨(R u28 Z3091 28),(R Z6762 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z680,Z4802,Z680,Z680⟩,⟨(R u126 Z1533 126),Z5296,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2393 126),Z5831,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,Z7185,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,Z7572,(R u65 Z67 65)⟩,⟨Z943,Z4960,Z943,Z943⟩,⟨(R u100 Z1853 100),Z5414,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6210,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z329 71),Z4174,(R Z7852 u116 116),(R u71 Z329 71)⟩,⟨Z1077,Z5113,Z1077,Z1077⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5561,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2864,Z6512,Z2864,Z2864⟩⟩,⟨⟨(R Z544 u79 79),Z4736,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u57 Z1242 57),Z5208,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z5771,Z2255,Z2255⟩,⟨(R u126 Z3203 126),Z6833,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4853,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1597,Z5316,Z1597,Z1597⟩,⟨Z2428,Z5850,Z2428,Z2428⟩,⟨Z3446,Z7259,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3787,Z7631,(R Z163 u36 36)⟩,⟨(R u28 Z972 28),Z5047,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨Z2719,(R Z6288 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4310,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1124 u118 118),Z5153,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2117 121),Z5582,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2912 104),Z6616,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z577,Z4764,Z577,Z577⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5260,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2281,Z5792,Z2281,Z2281⟩,⟨(R Z3259 u123 123),Z6911,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z806 u79 79),Z4876,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1692 65),Z5337,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z5868,Z2461,Z2461⟩,⟨Z3500,Z7337,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z267,Z3858,Z7702,Z267⟩,⟨Z999,Z5071,Z999,Z999⟩,⟨Z1931,Z5485,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6360,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u74 Z473 74),Z4554,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u71 Z1158 71),Z5169,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u74 Z2177 74),Z5729,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6692,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z631,Z4782,Z631,Z631⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5279,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2326,Z5811,Z2326,Z2326⟩,⟨Z3323,Z7003,Z3323,Z3323⟩⟩,⟨⟨Z882,Z4895,Z882,Z882⟩,⟨Z1744,Z5380,Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6006,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,Z7438,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42586 ok42586)
