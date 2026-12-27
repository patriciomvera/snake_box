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
private def s19498 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150611973642008690728) (lf 155653) (lf 155653)) (node (lf 129205167055019) (lf 8855464095949909688410) (lf 129205167055019) (lf 129205167055019)) (lf 122060556427418) (lf 954855489039663144)) (node (node (lf 1695879) (lf 9371999926323713490988) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 6493929530858903093260) (lf 3959840787) (lf 3959840787)) (lf 66528037642281) (lf 8412417942723020161048)) (node (node (lf 10805780631) (lf 8412553067204515938358) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 891800694129475616) (lf 13356277955) (lf 13356277955)) (lf 17249018073) (lf 8855392002071987912728)) (node (node (lf 125905692565667) (lf 8634058123372137234508) (lf 125905692565667) (lf 125905692565667)) (lf 16174932173) (lf 3547567) (lf 7527082322370501181480))) (node (node (node (lf 872488965) (lf 8486313016404165951532) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 9372063005305799114848) (lf 97318390243469) (lf 97318390243469)) (lf 69825498701915) (lf 1035926879402246196)) (node (node (lf 11879587985) (lf 9150422829054728552500) (lf 11879587985) (lf 11879587985)) (node (lf 450585) (lf 6272613643467817746454) (lf 450585) (lf 450585)) (lf 827469) (lf 6641602569237720039448)) (node (node (lf 119859250946194) (lf 9150539923744552026166) (lf 119859250946194) (lf 119859250946194)) (node (lf 125907840311429) (lf 7305766428382346068006) (lf 125907840311429) (lf 125907840311429)) (lf 17249067249) (lf 8486529178191163850776)) (node (node (lf 88859811084653856798556166) (lf 9372062994310682837068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1531272257522516036) (lf 3490139) (lf 8412535045109425029160))) (node (node (node (lf 1122439) (lf 8412634126500250615852) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 9372063014101892137072) (lf 12819243183) (lf 12819243183)) (lf 15101321377) (lf 1144026464598868044)) (node (node (lf 14295441541) (lf 8265105214304626065460) (lf 14295441541) (lf 14295441541)) (node (lf 104466222637226) (lf 7010555464011580047382) (lf 104466222637226) (lf 104466222637226)) (lf 140203773485287) (lf 7822230218754297856024)) (node (node (lf 2080595991) (lf 9371954895824997842998) (lf 2080595991) (lf 2080595991)) (node (lf 1777801) (lf 972870984980430890) (lf 1777801) (lf 1777801)) (lf 3244303) (lf 8264898035527627112476)) (node (node (lf 57727649128487) (lf 8634103163766457532500) (lf 57727649128487) (lf 57727649128487)) (lf 999917878962077846) (lf 3252619) (lf 8633995053186144632872))) (node (node (node (lf 352267) (lf 9371909854331165917228) (lf 352267) (lf 352267)) (node (lf 62125695639569) (lf 7969741112153366380552) (lf 62125695639569) (lf 62125695639569)) (lf 57731273252903) (lf 1035951068658057312)) (node (node (lf 819738705199775878) (lf 8486529193584326639668) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911309487) (lf 720660609754202138) (lf 105015911309487) (lf 105015911309487)) (lf 679987) (lf 8412535036313332006936)) (node (node (lf 123156108116120) (lf 9371900854828492554298) (lf 123156108116120) (lf 123156108116120)) (node (lf 112713566560397) (lf 972881980096708670) (lf 112713566560397) (lf 112713566560397)) (lf 3211559) (lf 8486529180390187106332)) (node (node (lf 792726454291169416) (lf 8486529212276024311894) (lf 792726454291169416) (lf 792726454291169416)) (lf 16711885013) (lf 774702707851493400) (lf 8634040089182418419752)))) (node (node (node (node (lf 548899) (lf 9150620980841263448104) (lf 548899) (lf 548899)) (node (lf 1053944579064430763) (lf 9150666044325327929434) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15101305051) (lf 1144006673389568040)) (node (node (lf 2214731789) (lf 7822239241346715402292) (lf 2214731789) (lf 2214731789)) (node (lf 12617949348) (lf 7969714092754625363980) (lf 12617949348) (lf 12617949348)) (lf 15973834954) (lf 6346436649659320827928)) (node (node (lf 10805780617) (lf 7822338321638029361206) (lf 10805780617) (lf 10805780617)) (node (lf 1613893) (lf 1071944679627227168) (lf 1613893) (lf 1613893)) (lf 1810621) (lf 8412679151501408124952)) (node (node (lf 99517145063557) (lf 9150593979034708475980) (lf 99517145063557) (lf 99517145063557)) (lf 1974477) (lf 3342663) (lf 8412526037910170271784))) (node (node (node (lf 1122437) (lf 6863008545114027376684) (lf 1122437) (lf 1122437)) (node (lf 846773498580123788) (lf 8855491123045232099428) (lf 846773498580123788) (lf 846773498580123788)) (lf 123710025195727) (lf 1116991672695062580)) (node (node (lf 1812127763) (lf 8633995059783214399540) (lf 1812127763) (lf 1812127763)) (node (lf 434201) (lf 7305631311597431685142) (lf 434201) (lf 434201)) (lf 69826572574827) (lf 7822194189957278826520)) (node (node (lf 1279039888305635340) (lf 8486466144289054965814) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13893165251) (lf 8781505954281794551846) (lf 13893165251) (lf 13893165251)) (lf 17248952545) (lf 9371972893730832941080)) (node (node (lf 100617059377319) (lf 8486466160781729382484) (lf 100617059377319) (lf 100617059377319)) (lf 14832836821) (lf 3440993) (lf 9150404808059149271080))) (node (node (node (lf 1122313) (lf 9150503889449974857772) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 7969669054559328321544) (lf 16040452267) (lf 16040452267)) (lf 9445746397716005191840) (lf 1035944471588290644)) (node (node (lf 14295670917) (lf 8855401024664405458996) (lf 14295670917) (lf 14295670917)) (node (lf 12685107381) (lf 7231979443291280621590) (lf 12685107381) (lf 12685107381)) (lf 140203773485231) (lf 8412526029114077249560)) (node (node (lf 6375596055) (lf 9150611981338590085174) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 8781505959779352690736) (lf 120410282221763) (lf 120410282221763)) (lf 3162391) (lf 6715425576528734748700)) (node (node (lf 3288670245) (lf 9150621005030519259220) (lf 3288670245) (lf 3288670245)) (lf 48934106603545) (lf 3449251) (lf 7896161319033439420456))) (node (node (node (lf 95118293082253) (lf 8634085127377715462188) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849705) (lf 7010555456314998652936) (lf 132503030849705) (lf 132503030849705)) (lf 131407143297191) (lf 1144039658738401380)) (node (node (lf 963870385950048390) (lf 9371972909123995729972) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015844192430) (lf 7969741125347505913888) (lf 105015844192430) (lf 105015844192430)) (lf 2040023) (lf 9150404799263056248856)) (node (node (lf 2617548835) (lf 9150611983537613340730) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 972886378143219782) (lf 5302214727) (lf 5302214727)) (lf 3195179) (lf 9150666010240467468316)) (node (node (lf 96768366002312) (lf 9371972927815693402198) (lf 96768366002312) (lf 96768366002312)) (lf 15101272217) (lf 981868290710913048) (lf 8412697174696010661928)))) (node (node (node (node (lf 1597573) (lf 9371999924124690235432) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 8855464099248444571744) (lf 26941055131685) (lf 26941055131685)) (lf 15101305045) (lf 1008900883591462956)) (node (node (lf 3288604689) (lf 8412535051706494795828) (lf 3288604689) (lf 3288604689)) (node (lf 3691307031) (lf 7969759128750899150860) (lf 3691307031) (lf 3691307031)) (lf 130857655943338) (lf 7822176175558769311768)) (node (node (lf 50031738724379) (lf 8633995060882726027318) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543875) (lf 7969849213937586257956) (lf 15369543875) (lf 15369543875)) (lf 210015244632126) (lf 8265123213309972791320)) (node (node (lf 125905692565637) (lf 9150611993433217990732) (lf 125905692565637) (lf 125905692565637)) (lf 1974497) (lf 3490133) (lf 9150395800859894513704))) (node (node (node (lf 13221601413) (lf 8855256905078282829868) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 9372026978707803340900) (lf 3288719403) (lf 3288719403)) (lf 1144037465621479630) (lf 1008906381149601846)) (node (node (lf 10537345171) (lf 8043735278220454035508) (lf 10537345171) (lf 10537345171)) (node (lf 991273) (lf 8781370837496880168982) (lf 991273) (lf 991273)) (lf 110620845065368920025317422) (lf 8412490000317058220056)) (node (node (lf 10537361549) (lf 8412697182392592056374) (lf 10537361549) (lf 10537361549)) (node (lf 1630405) (lf 972868785957175334) (lf 1630405) (lf 1630405)) (lf 3350935) (lf 9371999915328597213208)) (node (node (lf 8486322021408760414342) (lf 8265123246295321624660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 52232775721031) (lf 3285391) (lf 9150422822457658785832))) (node (node (node (lf 9740061028098951421958) (lf 8412670155297269645356) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8781505959783715651750) (lf 7969714090555602108424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6778560549) (lf 1008923973335646294)) (node (node (lf 954862087250788484) (lf 8634058110177997701172) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12685058205) (lf 855766399552307222) (lf 12685058205) (lf 12685058205)) (lf 9372026984762097385646) (lf 9150395792063801491480)) (node (node (lf 6509830173) (lf 9371981917422762115126) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 999895881279586352) (lf 129207314800843) (lf 129207314800843)) (lf 3326231) (lf 9150395794262824747036)) (node (node (lf 3288670217) (lf 8486484176279750525014) (lf 3288670217) (lf 3288670217)) (lf 66526963769429) (lf 3416479) (lf 8634031081983163662376))) (node (node (node (lf 918828891648401540) (lf 8486529189186280128556) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030800529) (lf 7305766411889671651336) (lf 132503030800529) (lf 132503030800529)) (lf 66527500755045) (lf 1144042957273284714)) (node (node (lf 48930482233367) (lf 8855491096656953032756) (lf 48930482233367) (lf 48930482233367)) (node (lf 516145) (lf 7969786161343779700768) (lf 516145) (lf 516145)) (lf 2089143) (lf 8412634115505134338072)) (node (node (lf 11476967587) (lf 9150666026733141884986) (lf 11476967587) (lf 11476967587)) (node (lf 1827023) (lf 8191327257303536304202) (lf 1827023) (lf 1827023)) (lf 3391797) (lf 7822194198753371848744)) (node (node (lf 58827831877675) (lf 9150666042126304673878) (lf 58827831877675) (lf 58827831877675)) (lf 1794139) (lf 1143997877296545816) (lf 8486511172588747358248)))) (node (node (node (node (lf 1335443) (lf 6715425585324827770924) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9371981940512506298464) (lf 26941055082509) (lf 26941055082509)) (lf 14832738461) (lf 918833289090400308)) (node (node (lf 1187981) (lf 9150404814656219037748) (lf 1187981) (lf 1187981)) (node (lf 450613) (lf 972854492306014220) (lf 450613) (lf 450613)) (lf 876589) (lf 8486258962213521129496)) (node (node (lf 120409073868947) (lf 7896161326730020814902) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295867589) (lf 7010555472807673069606) (lf 14295867589) (lf 14295867589)) (lf 17114718431) (lf 8634085116382599184408)) (node (node (lf 8412526037914533249156) (lf 8855491109851092566092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5839167571) (lf 3490135) (lf 7822239234749645635624))) (node (node (node (lf 73735) (lf 7822338316140471222316) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 9372026979807314968678) (lf 4228243495) (lf 4228243495)) (lf 193520556818464) (lf 1144014369970962486)) (node (node (lf 14295670931) (lf 8855392017465150701620) (lf 14295670931) (lf 14295670931)) (node (lf 1414164371814629418) (lf 8191102048734865047574) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 132507192090799) (lf 9371720692151699734552)) (node (node (lf 8117414157133615939724) (lf 8412724203990356328502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564253833) (lf 7969786166841337839658) (lf 14564253833) (lf 14564253833)) (lf 3211529) (lf 6715371533333206204444)) (node (node (lf 2751782949) (lf 8634085149367948017748) (lf 2751782949) (lf 2751782949)) (lf 12617996333166656897094) (lf 3391859) (lf 8043699242826365239336))) (node (node (node (lf 11342651529) (lf 8043744281021662281772) (lf 11342651529) (lf 11342651529)) (node (lf 62125695672361) (lf 738665112659066888) (lf 62125695672361) (lf 62125695672361)) (lf 15369535652) (lf 1117010364392734806)) (node (node (lf 47832447000599) (lf 8412724202890844700724) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 8191327228716233981974) (lf 8523341883) (lf 8523341883)) (lf 141303419363505) (lf 7822239225953552613400)) (node (node (lf 123705863938201) (lf 9372026953419035902006) (lf 123705863938201) (lf 123705863938201)) (node (lf 1053962173398212802) (lf 891817186803892286) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3522845) (lf 9150503880653881835548)) (node (node (lf 97318121824421) (lf 8412724221582542372950) (lf 97318121824421) (lf 97318121824421)) (lf 14564384981) (lf 3441023) (lf 8043744278822639026216))) (node (node (node (lf 1187975) (lf 9371972904725949218860) (lf 1187975) (lf 1187975)) (node (lf 1080961229026295952) (lf 8781541966586139164680) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 66527500754985) (lf 6346382606463792283672)) (node (node (lf 2214797321) (lf 9372062981116543303732) (lf 2214797321) (lf 2214797321)) (node (lf 175926021586976) (lf 7969849211738563002400) (lf 175926021586976) (lf 175926021586976)) (lf 1144050660230742198) (lf 8265096191712208519192)) (node (node (lf 95119098552483) (lf 8043744298613848326220) (lf 95119098552483) (lf 95119098552483)) (lf 16040714443) (lf 3522875) (lf 8855211866882985787432)) (node (node (lf 102815948431523) (lf 8486511200076538052698) (lf 102815948431523) (lf 102815948431523)) (lf 1558295504352788506) (lf 1116978478555529244) (lf 9371954888128416448552))))) (node (node (node (node (node (lf 286725) (lf 9371972902526925963304) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 9150612001129799385178) (lf 129205167022243) (lf 129205167022243)) (lf 999920078253801626) (lf 963862688294420520)) (node (node (lf 1695919) (lf 9150666019036560490540) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 8781325796003048243212) (lf 1482805) (lf 1482805)) (lf 1925227) (lf 8633778871607937433624)) (node (node (lf 10268893321) (lf 8486340043499488362550) (lf 10268893321) (lf 10268893321)) (node (lf 13624713411) (lf 972865487422292000) (lf 13624713411) (lf 13624713411)) (lf 17181909208) (lf 9150539907251877609496)) (node (node (lf 125906229436579) (lf 8855419052257054507084) (lf 125906229436579) (lf 125906229436579)) (lf 1843407) (lf 3162439) (lf 7822230227550390878248))) (node (node (node (lf 2483101701) (lf 8633886968994110799916) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511117) (lf 8855473108646722584676) (lf 103915728511117) (lf 103915728511117)) (lf 69825498701911) (lf 1053941277911760948)) (node (node (lf 1319057) (lf 7896125296833490157620) (lf 1319057) (lf 1319057)) (node (lf 991287) (lf 6493974572352735019030) (lf 991287) (lf 991287)) (lf 827437) (lf 6715389545532692463640)) (node (node (lf 1286173) (lf 9371900852629469298742) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 7969849215037097885734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17249067233) (lf 8634103130781108699160)) (node (node (lf 96218610196643) (lf 8043744303011894837332) (lf 96218610196643) (lf 96218610196643)) (lf 186922882998354) (lf 3318163) (lf 8486322021404397453352))) (node (node (node (lf 1237127) (lf 8486421102795223040044) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 5903588682303826657288) (lf 16040468655) (lf 16040468655)) (lf 141302345490593) (lf 963886877550231636)) (node (node (lf 14295670937) (lf 8412679166894570913844) (lf 14295670937) (lf 14295670937)) (node (lf 104466222637210) (lf 7305703369191469744150) (lf 104466222637210) (lf 104466222637210)) (lf 131407411994831) (lf 7896017195049270280216)) (node (node (lf 4228112411) (lf 8486529194683838267446) (lf 4228112411) (lf 4228112411)) (node (lf 118760544960648) (lf 7969849220534656024624) (lf 118760544960648) (lf 118760544960648)) (lf 3260687) (lf 8412471988117571960860)) (node (node (lf 2751782921) (lf 8855464092651374805076) (lf 2751782921) (lf 2751782921)) (lf 1777753) (lf 3375481) (lf 8855355982071061905448))) (node (node (node (lf 614411) (lf 8412697176895033917484) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 8191102041038283653128) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 61029808136231) (lf 1117015861950873696)) (node (node (lf 963853893275631750) (lf 8634103146174271488052) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551866551) (lf 7969849208440028119066) (lf 140200551866551) (lf 140200551866551)) (lf 203416228479026) (lf 8486322012608304431128)) (node (node (lf 123156108116112) (lf 9371909862027747311674) (lf 123156108116112) (lf 123156108116112)) (node (lf 13758931085) (lf 8781623061066245931070) (lf 13758931085) (lf 13758931085)) (lf 3260711) (lf 8855464061865049227292)) (node (node (lf 96768366002340) (lf 8634103164865969160278) (lf 96768366002340) (lf 96768366002340)) (lf 14564368537) (lf 810731504870522904) (lf 8855401018067335692328)))) (node (node (node (node (lf 1106053) (lf 9371981909726180720680) (lf 1106053) (lf 1106053)) (node (lf 1053944578930204834) (lf 9372026973210245202010) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14832853205) (lf 810742499986800684)) (node (node (lf 3288473613) (lf 7896026217641687826484) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 8191075021639542636556) (lf 1499191) (lf 1499191)) (lf 15973834922) (lf 6641584554839210524696)) (node (node (lf 14563942553) (lf 7896125297933001785398) (lf 14563942553) (lf 14563942553)) (node (lf 55531042086981) (lf 747687705076613156) (lf 55531042086981) (lf 55531042086981)) (lf 17181671612) (lf 8855401009271242670104)) (node (node (lf 125906229469349) (lf 8486529206778466173004) (lf 125906229469349) (lf 125906229469349)) (lf 1679505) (lf 3375445) (lf 8486313014205142695976))) (node (node (node (lf 11074084997) (lf 7527091331768779194412) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 9150639028225121796196) (lf 846771849111306380) (lf 846771849111306380)) (lf 140202833862875) (lf 1144013270459334708)) (node (node (lf 1237139) (lf 8855355988668131672116) (lf 1237139) (lf 1237139)) (node (lf 991285) (lf 7969714098252183502870) (lf 991285) (lf 991285)) (lf 69826572574823) (lf 7895981166252251250712)) (node (node (lf 156132798865420) (lf 8855401025763917086774) (lf 156132798865420) (lf 156132798865420)) (node (lf 14430036163) (lf 7969885243834116915238) (lf 14430036163) (lf 14430036163)) (lf 1157564758855909600) (lf 8855473066865280729112)) (node (node (lf 127005338443943) (lf 8634040113371674230868) (lf 127005338443943) (lf 127005338443943)) (lf 14564368581) (lf 3490145) (lf 9371765736944066543656))) (node (node (node (lf 79790579942186610048679940) (lf 9371864818334892130348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 8191029983444245594120) (lf 12819226791) (lf 12819226791)) (lf 6913040483) (lf 1053958870097805396)) (node (node (lf 810733705035399300) (lf 9150548929844295155764) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12685107373) (lf 7305766419586253045782) (lf 12685107373) (lf 12685107373)) (lf 9372026984762366017742) (lf 8486313005409049673752)) (node (node (lf 1318945) (lf 9371972910223507357750) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 8191327243009885143088) (lf 129206375243971) (lf 129206375243971)) (lf 3227927) (lf 8412526031313100505116)) (node (node (lf 26940786647049) (lf 9150639019429028773972) (lf 26940786647049) (lf 26940786647049)) (lf 66526963769431) (lf 3506553) (lf 8265096200508301541416))) (node (node (node (lf 112711552966797) (lf 8855446056262632734764) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390276241) (lf 7969786148149640167432) (lf 97318390276241) (lf 97318390276241)) (lf 15503777959) (lf 1117019160485757030)) (node (node (lf 1253401) (lf 8634112153373526245428) (lf 1253401) (lf 1253401)) (node (lf 139650796044470) (lf 8191102054232423186464) (lf 139650796044470) (lf 139650796044470)) (lf 2039991) (lf 9371765728147973521432)) (node (node (lf 2885984291) (lf 9371972912422530613306) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 8781623065464292442182) (lf 7449731143) (lf 7449731143)) (lf 3326251) (lf 6641602578033813061672)) (node (node (lf 96768365985928) (lf 9150621006130030886998) (lf 96768365985928) (lf 96768365985928)) (lf 136904298930329) (lf 1008889888475185176) (lf 9150566937645734903848)))) (node (node (node (node (lf 1204359) (lf 9150666016837537234984) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 9150612004428334268512) (lf 26941055131661) (lf 26941055131661)) (lf 15101305037) (lf 1116987274648551468)) (node (node (lf 9731940489) (lf 8486322028001467220020) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 7969786150348663422988) (lf 34638307581975) (lf 34638307581975)) (lf 925803) (lf 7895963151853741735960)) (node (node (lf 102814874558611) (lf 8855355989767643299894) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 855774096133701668) (lf 117111747289283) (lf 117111747289283)) (lf 210015244501054) (lf 9371927857734559154200)) (node (node (lf 125906229436549) (lf 9371972922318135263308) (lf 125906229436549) (lf 125906229436549)) (lf 1843345) (lf 3539285) (lf 9371756729744811786280))) (node (node (node (lf 1351813) (lf 9150404810258172526636) (lf 1351813) (lf 1351813)) (node (lf 3288719399) (lf 9372063007504822370404) (lf 3288719399) (lf 3288719399)) (lf 1144037465621446862) (lf 1035927978913873974)) (node (node (lf 12147957907) (lf 8265096207105371308084) (lf 12147957907) (lf 12147957907)) (node (lf 991257) (lf 7010510428015306260502) (lf 991257) (lf 991257)) (lf 132507192090855) (lf 8486276976612030644248)) (node (node (lf 14832345243) (lf 8855419040162426601526) (lf 14832345243) (lf 14832345243)) (node (lf 13356277897) (lf 8781623047872106397734) (lf 13356277897) (lf 13356277897)) (lf 3514795) (lf 9150666008041444212760)) (node (node (lf 8486322024707362447494) (lf 9150566961834990714964) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 52232775720983) (lf 3309935) (lf 9371783751342576058408))) (node (node (node (lf 92919001391241) (lf 8634031084182186917932) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 8191075019440519381000) (lf 1450033) (lf 1450033)) (lf 1876164) (lf 1026938371845161046)) (node (node (lf 954862087519223940) (lf 8855419039062914973748) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12684992669) (lf 8781505945485701529622) (lf 12684992669) (lf 12684992669)) (lf 9372022478413690945710) (lf 9371756720948718764056)) (node (node (lf 6509830169) (lf 8855491097756464660534) (lf 6509830169) (lf 6509830169)) (node (lf 129207314768067) (lf 7969876249829001691198) (lf 129207314768067) (lf 129207314768067)) (lf 3375389) (lf 8412535038512355262492)) (node (node (lf 7046832169) (lf 8855419057754612645974) (lf 7046832169) (lf 7046832169)) (lf 53332287332377) (lf 3359103) (lf 8855392010868080934952))) (node (node (node (lf 918828892453732493) (lf 8634103141776224976940) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 797232803100295312) (lf 7969849198544423469064) (lf 797232803100295312) (lf 797232803100295312)) (lf 57731273498665) (lf 1117024658043895920)) (node (node (lf 1677910025) (lf 9150639001836842729524) (lf 1677910025) (lf 1677910025)) (node (lf 516129) (lf 8191147090228696973344) (lf 516129) (lf 516129)) (lf 1892567) (lf 8855355973274968883224)) (node (node (lf 11476983971) (lf 9372062984415078187066) (lf 11476983971) (lf 11476983971)) (node (lf 1958095) (lf 999917871512141912) (lf 1958095) (lf 1958095)) (lf 3277113) (lf 7895981175048344272936)) (node (node (lf 90068884478223274941366282) (lf 9372026971011221946454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1558297154224275530) (lf 819740903148535836) (lf 8634085125178692206632)))) (node (node (node (node (lf 1597587) (lf 7527082324569524437036) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 9150639026026098540640) (lf 97318390292645) (lf 97318390292645)) (lf 8265136760400524181660) (lf 963869285364187188)) (node (node (lf 10805715081) (lf 9371765743541136310324) (lf 10805715081) (lf 10805715081)) (node (lf 3691421721) (lf 5903651740395191353366) (lf 3691421721) (lf 3691421721)) (lf 925797) (lf 8855193843688383250456)) (node (node (lf 102265051635858) (lf 8265096208204882935862) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369609413) (lf 7969786164642314584102) (lf 15369609413) (lf 15369609413)) (lf 17114718399) (lf 8855446045267516456984)) (node (node (lf 8412526040113556504708) (lf 9150639015030982262860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6107603027) (lf 3359067) (lf 7896026211044618059816))) (node (node (node (lf 188423) (lf 7896125292435443646508) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 9372063008604333998182) (lf 7449468967) (lf 7449468967)) (lf 1585320401457315872) (lf 1116994971229945914)) (node (node (lf 12147990681) (lf 9150539922645040398388) (lf 12147990681) (lf 12147990681)) (node (lf 1414164371814629402) (lf 747680008495218710) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 132507192058031) (lf 6715425574329711493144)) (node (node (lf 2214846491) (lf 8486511180285328752694) (lf 2214846491) (lf 2214846491)) (node (lf 1777861) (lf 7969849217236121141290) (lf 1777861) (lf 1777861)) (lf 3260681) (lf 7527028272577902870556)) (node (node (lf 22542605918217) (lf 8855446078252865290324) (lf 22542605918217) (lf 22542605918217)) (lf 12617996333166656897046) (lf 3424627) (lf 8265060171711282511912))) (node (node (node (lf 6198790635083801870468) (lf 8412679162496524402732) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703085) (lf 6494001586253917896712) (lf 7583703085) (lf 7583703085)) (lf 1892455) (lf 1144031962157006934)) (node (node (lf 84022336846697872777953286) (lf 8634085131775761973300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8523341879) (lf 972859989864153110) (lf 8523341879) (lf 8523341879)) (lf 16175194289) (lf 7896026202248525037592)) (node (node (lf 123705863938193) (lf 9372062982216054931510) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758980293) (lf 8781541996272953114686) (lf 13758980293) (lf 13758980293)) (lf 3195173) (lf 8634031075386093895708)) (node (node (lf 92919941079177) (lf 8486511197877514797142) (lf 92919941079177) (lf 92919941079177)) (lf 16711885015) (lf 3506559) (lf 8265105207707556298792))) (node (node (node (lf 1433745) (lf 8855473077860397006892) (lf 1433745) (lf 1433745)) (node (lf 1080961228892078224) (lf 8191327221019652587528) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 66528037642341) (lf 6641530511643681980440)) (node (node (lf 48930482233353) (lf 7822257256844736544822) (lf 48930482233353) (lf 48930482233353)) (node (lf 1597507) (lf 8191210140623480274976) (lf 1597507) (lf 1597507)) (lf 2039929) (lf 8412670144302153367576)) (node (node (lf 99517145063587) (lf 8265105227498765598796) (lf 99517145063587) (lf 99517145063587)) (lf 16040714439) (lf 3350935) (lf 9150359772062875484200)) (node (node (lf 129205167038635) (lf 8855446081551400173658) (lf 129205167038635) (lf 129205167038635)) (lf 122610379350171) (lf 1144000076319801372) (lf 8486529186987256873000))))) (node (node (node (node (node (lf 548869) (lf 8634112146776456478760) (lf 548869) (lf 548869)) (node (lf 837765199746654370) (lf 9371972930014716657754) (lf 837765199746654370) (lf 837765199746654370)) (lf 120960977551514) (lf 1008898684568207400)) (node (node (lf 113261375783046) (lf 9372062976718496792620) (lf 113261375783046) (lf 113261375783046)) (node (lf 169328347856932) (lf 6272586616372495335436) (lf 169328347856932) (lf 169328347856932)) (lf 61030076604459) (lf 8855139800492854706200)) (node (node (lf 14563877015) (lf 8855274924974350483510) (lf 14563877015) (lf 14563877015)) (node (lf 13624729795) (lf 8781623044573571514400) (lf 13624729795) (lf 13624729795)) (lf 2105565) (lf 8043744270026546003992)) (node (node (lf 99517413531813) (lf 9150566957436944203852) (lf 99517413531813) (lf 99517413531813)) (lf 1974479) (lf 3227975) (lf 7896017203845363302440))) (node (node (node (lf 4630585349) (lf 8855247897879028072492) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123812) (lf 9150621013826612281444) (lf 846773498580123812) (lf 846773498580123812)) (lf 69825364451415) (lf 1053941275965161483)) (node (node (lf 1450129) (lf 8265060178308352278580) (lf 1450129) (lf 1450129)) (node (lf 8120623145) (lf 7010483406417541988374) (lf 8120623145) (lf 8120623145)) (lf 630829) (lf 6862963498122637312024)) (node (node (lf 18143888236557) (lf 8265105215404137693238) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736546106338197510) (lf 8191210143922015158310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17249018097) (lf 8855464059666025971736)) (node (node (lf 100616656707747) (lf 8265105231896812109908) (lf 100616656707747) (lf 100616656707747)) (lf 186922681647172) (lf 3375457) (lf 8633895973994342301736))) (node (node (node (lf 1368199) (lf 8633995055385167888428) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 5903633718300100444168) (lf 11745452199) (lf 11745452199)) (lf 15101304993) (lf 1008922873824018516)) (node (node (lf 12147990661) (lf 8486466143189543338036) (lf 12147990661) (lf 12147990661)) (node (lf 103366643761306) (lf 7969786155846221561878) (lf 103366643761306) (lf 103366643761306)) (lf 131407411994799) (lf 8043591147639215128600)) (node (node (lf 6375596059) (lf 8634103147273783115830) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 8191210149419573297200) (lf 1663051) (lf 1663051)) (lf 3293455) (lf 9150341751067296202780)) (node (node (lf 7046766631) (lf 9150611997831264501844) (lf 7046766631) (lf 7046766631)) (lf 53332287348821) (lf 3408249) (lf 9150503887250951602216))) (node (node (node (lf 1155085) (lf 8634058105779951190060) (lf 1155085) (lf 1155085)) (node (lf 97318524526761) (lf 747672311913824264) (lf 97318524526761) (lf 97318524526761)) (lf 16040911047) (lf 1144037459715145824)) (node (node (lf 7896026202252887867526) (lf 8855464075059188760628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 140200551866543) (lf 8191327230915257237530) (lf 140200551866543) (lf 140200551866543)) (lf 2089209) (lf 8633895965198249279512)) (node (node (lf 123156108083344) (lf 9371954898024021098554) (lf 123156108083344) (lf 123156108083344)) (node (lf 990904631520952460) (lf 1071961172301643838) (lf 990904631520952460) (lf 990904631520952460)) (lf 3309863) (lf 9150611967044938924060)) (node (node (lf 792726454291169416) (lf 8855464093750886432854) (lf 792726454291169416) (lf 792726454291169416)) (lf 136903762026649) (lf 819738704125280280) (lf 9150548923247225389096)))) (node (node (node (node (lf 1204357) (lf 8855491090059883266088) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 9372063002007264231514) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14832853197) (lf 954857688062918700)) (node (node (lf 2214731785) (lf 8043600170231632674868) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 720652913172807692) (lf 4228309031) (lf 4228309031)) (lf 130857655943338) (lf 6715371531134182948888)) (node (node (lf 972865490711134344) (lf 8043699250522946633782) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13758931139) (lf 7969759141945038684196) (lf 13758931139) (lf 13758931139)) (lf 2089087) (lf 9150548914451132366872)) (node (node (lf 99517413499013) (lf 8634103159368411021388) (lf 99517413499013) (lf 99517413499013)) (lf 16175079629) (lf 3391829) (lf 8633886966795087544360))) (node (node (node (lf 1155205) (lf 8412535047308448284716) (lf 1155205) (lf 1155205)) (node (lf 846773498580074636) (lf 9371999957110039068772) (lf 846773498580074636) (lf 846773498580074636)) (lf 1008928926708973774) (lf 954863185621057590)) (node (node (lf 1269907) (lf 9150503893848021368884) (lf 1269907) (lf 1269907)) (node (lf 8120606761) (lf 8191075027137100775446) (lf 8120606761) (lf 8120606761)) (lf 69826438324327) (lf 8043555118842196099096)) (node (node (lf 10805813403) (lf 9150548930943806783542) (lf 10805813403) (lf 10805813403)) (node (lf 15503777987) (lf 8191246172719034187814) (lf 15503777987) (lf 15503777987)) (lf 3187075) (lf 9150620972045170425880)) (node (node (lf 6715398561535624495238) (lf 8855401042256591503444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 120960776315076) (lf 3514795) (lf 7822257249148155150376))) (node (node (node (lf 9739988966106397196292) (lf 7896161321232462676012) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 675614717875765256) (lf 16040452263) (lf 16040452263)) (lf 7181492323) (lf 1117009264881107028)) (node (node (lf 954848893111255172) (lf 9371909858729212428340) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12685107357) (lf 7969849206241004863510) (lf 12685107357) (lf 12685107357)) (lf 9372026984762366017710) (lf 8633886957998994522136)) (node (node (lf 6509830175) (lf 8855473083357955145782) (lf 6509830175) (lf 6509830175)) (node (lf 129207314784459) (lf 972874283515314224) (lf 129207314784459) (lf 129207314784459)) (lf 3277079) (lf 8633886960198017777692)) (node (node (lf 2751766537) (lf 9150666041026793046100) (lf 2751766537) (lf 2751766537)) (lf 53332287348761) (lf 3187075) (lf 8412670153098246389800))) (node (node (node (lf 774704907479523460) (lf 9150593961442522431532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030833321) (lf 792708308187611144) (lf 132503030833321) (lf 132503030833321)) (lf 130857387475110) (lf 1144040758250029158)) (node (node (lf 18143619768329) (lf 8855473082258443518004) (lf 18143619768329) (lf 18143619768329)) (node (lf 139650796044462) (lf 7010528447911373914144) (lf 139650796044462) (lf 139650796044462)) (lf 2089191) (lf 8412553050711841521688)) (node (node (lf 2886000675) (lf 9371981919621785370682) (lf 2886000675) (lf 2886000675)) (node (lf 1695947) (lf 999907975907491910) (lf 1695947) (lf 1695947)) (lf 3211569) (lf 6715389554328785485864)) (node (node (lf 1400875) (lf 9371981935014948159574) (lf 1400875) (lf 1400875)) (lf 16711884953) (lf 1026904286984699928) (lf 9371927866530652176424)))) (node (node (node (node (lf 1335431) (lf 9372026945722454507560) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 9371972933313251541088) (lf 24741897609229) (lf 24741897609229)) (lf 15101304989) (lf 1144008872412823596)) (node (node (lf 10805715085) (lf 8633895980591412068404) (lf 10805715085) (lf 10805715085)) (node (lf 12282290327) (lf 7969849200743446724620) (lf 12282290327) (lf 12282290327)) (lf 876645) (lf 8264898033328603856920)) (node (node (lf 120407060603027) (lf 9150503894947532996662) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 972867686445547556) (lf 125907840311491) (lf 125907840311491)) (lf 141304358887647) (lf 8412724187497681911832)) (node (node (lf 6641602578041397330052) (lf 8855473095452583051340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1974417) (lf 3359063) (lf 6863008542915004121128))) (node (node (node (lf 1613957) (lf 9371765739143089799212) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 9150639029324633423974) (lf 3154468903) (lf 3154468903)) (lf 193520556818520) (lf 1053942377423388726)) (node (node (lf 14295441555) (lf 8412670159695316156468) (lf 14295441555) (lf 14295441555)) (node (lf 8120508441) (lf 7305658333195195957270) (lf 8120508441) (lf 8120508441)) (lf 140203907735787) (lf 8855211858086892765208)) (node (node (lf 10805813389) (lf 9150566945342316298294) (lf 10805813389) (lf 10805813389)) (node (lf 1777863) (lf 999890383721447462) (lf 1777863) (lf 1777863)) (lf 3383707) (lf 9372062965723380514840)) (node (node (lf 8486322024707295297670) (lf 8412724220483030745172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48934106488855) (lf 3342703) (lf 7822338313941447966760))) (node (node (node (lf 10268844169) (lf 8855392013067104190508) (lf 10268844169) (lf 10268844169)) (node (lf 3288703017) (lf 720650714149552136) (lf 3288703017) (lf 3288703017)) (lf 1876132) (lf 1035945571099918422)) (node (node (lf 954862087519273092) (lf 9150566944242804670516) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1564735) (lf 891795196571336726) (lf 1564735) (lf 1564735)) (lf 1974385) (lf 6863008534118911098904)) (node (node (lf 6509830161) (lf 9150639002936354357302) (lf 6509830161) (lf 6509830161)) (node (lf 981897982156300482) (lf 7969885257028256448574) (lf 981897982156300482) (lf 981897982156300482)) (lf 3391773) (lf 9150404801462079504412)) (node (node (lf 57727649128457) (lf 9150566962934502342742) (lf 57727649128457) (lf 57727649128457)) (lf 66526426865689) (lf 3383707) (lf 9150539916047970631720))) (node (node (node (lf 918828892453707908) (lf 8855464070661142249516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1080961229026328744) (lf 855758702970912776) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 66528037642343) (lf 1144050653854679160)) (node (node (lf 48929945346057) (lf 9371999930721760002100) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228259873) (lf 792721502327144480) (lf 4228259873) (lf 4228259873)) (lf 1892535) (lf 9150503878454858579992)) (node (node (lf 93469629776035) (lf 8412670172889455689804) (lf 93469629776035) (lf 93469629776035)) (node (lf 13893198023) (lf 8781650096957661364312) (lf 13893198023) (lf 13893198023)) (lf 3391803) (lf 8264916056523206393896)) (node (node (lf 102816082665643) (lf 9372062999808240975958) (lf 102816082665643) (lf 102816082665643)) (lf 1558297154224275482) (lf 954848891969896476) (lf 8855446054063609479208)))) (node (node (node (node (lf 1597603) (lf 7896017206044386557996) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 9150666047623862812768) (lf 97318390292621) (lf 97318390292621)) (lf 1826911) (lf 1008905281637974068)) (node (node (lf 11879456905) (lf 8412553066105004310580) (lf 11879456905) (lf 11879456905)) (node (lf 8120623157) (lf 7010456384819777716246) (lf 8120623157) (lf 8120623157)) (lf 925773) (lf 9150341748868272947224)) (node (node (lf 119857237680274) (lf 8412670160794827784246) (lf 119857237680274) (lf 119857237680274)) (node (lf 15369674949) (lf 792724800862027814) (lf 15369674949) (lf 15369674949)) (lf 1153061708313116862) (lf 9150593950447406153752)) (node (node (lf 56628540153895) (lf 9371999943915899535436) (lf 56628540153895) (lf 56628540153895)) (lf 6107619411) (lf 3391835) (lf 8043600163634562908200))) (node (node (node (lf 319495) (lf 8043699245025388494892) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 9150666053121420951658) (lf 11879702699) (lf 11879702699)) (lf 193520556769312) (lf 954875280248963148)) (node (node (lf 14295474329) (lf 9371900851529957670964) (lf 14295474329) (lf 14295474329)) (node (lf 1414164371814563866) (lf 8781397859094644441110) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 140203907735759) (lf 6862999526919656341528)) (node (node (lf 2214846487) (lf 8855446061760190873654) (lf 2214846487) (lf 2214846487)) (node (lf 1613961) (lf 855777394668585002) (lf 1613961) (lf 1613961)) (lf 3293449) (lf 7822176177757792567324)) (node (node (lf 3288670247) (lf 9150593983432754987092) (lf 3288670247) (lf 3288670247)) (lf 14967038151) (lf 3506547) (lf 8412634124301227360296))) (node (node (node (lf 106507) (lf 8855401020266358947884) (lf 106507) (lf 106507)) (node (lf 62125695672337) (lf 7010510420318724866056) (lf 62125695672337) (lf 62125695672337)) (lf 61029942616135) (lf 1053962168632688730)) (node (node (lf 84023517438318590189256710) (lf 8855446060660679245876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341855) (lf 8781623039076013375510) (lf 8523341855) (lf 8523341855)) (lf 17248952497) (lf 8043600154838469885976)) (node (node (lf 123705863905425) (lf 8855355991966666555450) (lf 123705863905425) (lf 123705863905425)) (node (lf 14832738507) (lf 7969903271426765963326) (lf 14832738507) (lf 14832738507)) (lf 3309861) (lf 8412724189696705167388)) (node (node (lf 97318121824393) (lf 8855446079352376918102) (lf 97318121824393) (lf 97318121824393)) (lf 14564384921) (lf 3539327) (lf 8412679160297501147176))) (node (node (node (lf 1695889) (lf 8855491092258906521644) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 972852293282758664) (lf 3959857203) (lf 3959857203)) (lf 62129454227497) (lf 7526974227183351070744)) (node (node (lf 5972959257) (lf 7896044233139708969014) (lf 5972959257) (lf 5972959257)) (node (lf 4765294659) (lf 855771897110446112) (lf 4765294659) (lf 4765294659)) (lf 8121032793) (lf 8486457120597125791768)) (node (node (lf 125905424130211) (lf 8855401037858544992332) (lf 125905424130211) (lf 125905424130211)) (lf 16040845519) (lf 3408193) (lf 9371720700947792756776)) (node (node (lf 102816082649251) (lf 9150593986731289870426) (lf 102816082649251) (lf 102816082649251)) (lf 122610245001371) (lf 810740300963545128) (lf 8634103139577201721384))))) (node (node (node (node (node (lf 286739) (lf 8855473075661373751336) (lf 286739) (lf 286739)) (node (lf 1053937981860438178) (lf 9371981937213971415130) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 122060489179290) (lf 1116985075625295912)) (node (node (lf 1140957193) (lf 7527091336166825705524) (lf 1140957193) (lf 1140957193)) (node (lf 12685058213) (lf 7010483400919983849484) (lf 12685058213) (lf 12685058213)) (lf 131407411765419) (lf 9150287705672744402968)) (node (node (lf 88520954929289) (lf 9150422830154240180278) (lf 88520954929289) (lf 88520954929289)) (node (lf 111063963566275) (lf 999887085186564128) (lf 111063963566275) (lf 111063963566275)) (lf 2105533) (lf 8265105198911463276568)) (node (node (lf 125905692598437) (lf 8634085144969901506636) (lf 125905692598437) (lf 125905692598437)) (lf 1843405) (lf 3293511) (lf 8264952085320225423400))) (node (node (node (lf 9463472261) (lf 9150395803058917769260) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 9371981942711529554020) (lf 792728653582860428) (lf 792728653582860428)) (lf 123710025195735) (lf 1080962875676033076)) (node (node (lf 1204243) (lf 8412634130898297126964) (lf 1204243) (lf 1204243)) (node (lf 434217) (lf 7231844335302459260950) (lf 434217) (lf 434217)) (lf 1957999) (lf 7527046284777389129752)) (node (node (lf 156132798865434) (lf 8412679167994082541622) (lf 156132798865434) (lf 156132798865434)) (node (lf 12027736550504854511622) (lf 855775195645329446) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 17249018081) (lf 9150611964845915668504)) (node (node (lf 127004935774371) (lf 8412679184486756958292) (lf 127004935774371) (lf 127004935774371)) (lf 186922882998340) (lf 3408225) (lf 8855256902879259574312))) (node (node (node (lf 1630343) (lf 8855355984270085161004) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 7010438362724686807048) (lf 12819226795) (lf 12819226795)) (lf 17248821409) (lf 1026937272333533268)) (node (node (lf 14295670941) (lf 8634040095779488186420) (lf 14295670941) (lf 14295670941)) (node (lf 104466155389082) (lf 792716004769005590) (lf 104466155389082) (lf 104466155389082)) (lf 140203773485263) (lf 8264952076524132401176)) (node (node (lf 4228112407) (lf 8855464076158700388406) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 855780693203468336) (lf 58829979623499) (lf 58829979623499)) (lf 3326223) (lf 9371702679952213475356)) (node (node (lf 57727112241161) (lf 9371972926716181774420) (lf 57727112241161) (lf 57727112241161)) (lf 66526426882133) (lf 3424633) (lf 9371864816135868874792))) (node (node (node (lf 42334217805837) (lf 9371927868729675431980) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849709) (lf 8781397851398063046664) (lf 132503030849709) (lf 132503030849709)) (lf 16040911015) (lf 1117018060974129252)) (node (node (lf 963870386017198214) (lf 9150611980239078457396) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 140200551833775) (lf 7010510433512864399392) (lf 140200551833775) (lf 140200551833775)) (lf 2040039) (lf 8855256894083166552088)) (node (node (lf 1335331) (lf 8855464078357723643962) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8191327255104513048646) (lf 1695823) (lf 1695823)) (lf 3326247) (lf 9150620974244193681436)) (node (node (lf 92919873962120) (lf 9150611998930776129622) (lf 92919873962120) (lf 92919873962120)) (lf 16711950553) (lf 963853892201398296) (lf 9371909852132142661672)))) (node (node (node (node (lf 1335429) (lf 9150638995239772962856) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 8486529217773582450784) (lf 1417261) (lf 1417261)) (lf 14832853149) (lf 963864887317676076)) (node (node (lf 3288473609) (lf 8264961099116549947444) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 7969732107153134878732) (lf 4228309015) (lf 4228309015)) (lf 15772237994) (lf 7527028270378879615000)) (node (node (lf 1269787) (lf 8412634131997808754742) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 7969786163542802956324) (lf 14295802051) (lf 14295802051)) (lf 210015244632158) (lf 9371909843336049639448)) (node (node (lf 125906229502117) (lf 8855464088253328293964) (lf 125906229502117) (lf 125906229502117)) (lf 16174915729) (lf 3424597) (lf 8855247895680004816936))) (node (node (node (lf 11074117765) (lf 8633895976193365557292) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (lf 1144037465621479638) (lf 963870384875814966)) (node (node (lf 10403111059) (lf 7896161325630509187124) (lf 10403111059) (lf 10403111059)) (node (lf 335897) (lf 720658410730946582) (lf 335897) (lf 335897)) (lf 69826438324303) (lf 8264916047727113371672)) (node (node (lf 88521223397517) (lf 9371909859828724056118) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486466157489704943750) (lf 8191327237512327004198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3318163) (lf 9150638986443679940632)) (node (node (lf 8486285992611741450374) (lf 9150548947436481200212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1761367) (lf 3539297) (lf 8412553059507934543912))) (node (node (node (lf 9740061023700435124228) (lf 8265096202707324796972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040583343) (lf 7010483398720960593928) (lf 16040583343) (lf 16040583343)) (lf 1876069) (lf 1144030862645379156)) (node (node (lf 954862087519273106) (lf 8412697181293080428596) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12685058221) (lf 8191210135125922136086) (lf 12685058221) (lf 12685058221)) (lf 9372026984762365821102) (lf 8855247886883911794712)) (node (node (lf 2214830105) (lf 9150620988537844842550) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461699) (lf 8781623053369664536624) (lf 129206509461699) (lf 129206509461699)) (lf 3293463) (lf 8855247889082935050268)) (node (node (lf 7046766629) (lf 8412697199984778100822) (lf 7046766629) (lf 7046766629)) (lf 66526426882073) (lf 3219847) (lf 8486457129393218813992))) (node (node (node (lf 918820095555379332) (lf 9371954890327439704108) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030833297) (lf 8781442887394336833544) (lf 132503030833297) (lf 132503030833297)) (lf 62129454243941) (lf 1117021359509012586)) (node (node (lf 2214797335) (lf 9150620987438333214772) (lf 2214797335) (lf 2214797335)) (node (lf 139650796011694) (lf 7010555469509138186272) (lf 139650796011694) (lf 139650796011694)) (lf 2089175) (lf 9371783742546483036184)) (node (node (lf 11208532131) (lf 9150639005135377612858) (lf 11208532131) (lf 11208532131)) (node (lf 1695943) (lf 8781650087062056714310) (lf 1695943) (lf 1695943)) (lf 3375413) (lf 7527046293573482151976)) (node (node (lf 32438747504683) (lf 9150639020528540401750) (lf 32438747504683) (lf 32438747504683)) (lf 9150593986187843240088) (lf 1116976279532273688) (lf 8412724196293774934056)))) (node (node (node (node (lf 1597575) (lf 9372062974519473537064) (lf 1597575) (lf 1597575)) (node (lf 3020251149) (lf 9150621011627589025888) (lf 3020251149) (lf 3020251149)) (lf 14832804045) (lf 819754097288069172)) (node (node (lf 11879456909) (lf 8855256909476329340980) (lf 11879456909) (lf 11879456909)) (node (lf 104465886920854) (lf 855760901994168332) (lf 104465886920854) (lf 104465886920854)) (lf 876621) (lf 8412471985918548705304)) (node (node (lf 120409073885339) (lf 9371864823832450269238) (lf 120409073885339) (lf 120409073885339)) (node (lf 125908377182403) (lf 8781623046772594769956) (lf 125908377182403) (lf 125908377182403)) (lf 141304358887615) (lf 8486511163792654336024)) (node (node (lf 8412490009117514285188) (lf 9150621000632472748108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1080987069697327248) (lf 3424599) (lf 7527091329569755938856))) (node (node (node (lf 13221798021) (lf 9371783753541599313964) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 9150666050922397696102) (lf 7449468971) (lf 7449468971)) (lf 1585320401457315872) (lf 1116992772206690358)) (node (node (lf 12147990675) (lf 8634031088580233429044) (lf 12147990675) (lf 12147990675)) (node (lf 11511308763640348606488) (lf 7969741119849947774998) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 132507192090831) (lf 9150359763266782461976)) (node (node (lf 14832378013) (lf 9371927874227233570870) (lf 14832378013) (lf 14832378013)) (node (lf 1630345) (lf 8781650069469870669862) (lf 1630345) (lf 1630345)) (lf 3178761) (lf 6346436651858344083484)) (node (node (lf 1384489) (lf 8486511196778003169364) (lf 1384489) (lf 1384489)) (lf 52232641372183) (lf 3359091) (lf 7896125290236420390952))) (node (node (node (lf 11342585993) (lf 9150539918246993887276) (lf 11342585993) (lf 11342585993)) (node (lf 26941055115281) (lf 6125057697579801018376) (lf 26941055115281) (lf 26941055115281)) (lf 15369535652) (lf 1053959969609433174)) (node (node (lf 1237015) (lf 9371927873127721943092) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 8781541974282720559126) (lf 4228341815) (lf 4228341815)) (lf 17248952559) (lf 7527091320773662916632)) (node (node (lf 88521223381137) (lf 9150666024534118629430) (lf 88521223381137) (lf 88521223381137)) (node (lf 1053955576194228418) (lf 8191246185913173721150) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3440925) (lf 8855355975473992138780)) (node (node (lf 7046766601) (lf 9371927891819419615318) (lf 7046766601) (lf 7046766601)) (lf 66526963769369) (lf 3408255) (lf 9371900844932887904296))) (node (node (node (lf 81605370723245044590002182) (lf 9150611975841031946284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 8781505937789120135176) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 62129454243881) (lf 6198808653873847435288)) (node (node (lf 5972893719) (lf 9150666023434607001652) (lf 5972893719) (lf 5972893719)) (node (lf 401441) (lf 7305766425083811184672) (lf 401441) (lf 401441)) (lf 1761463) (lf 7896161310237346398232)) (node (node (lf 88253503491431971867082756) (lf 9150539935839179931724) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972619) (lf 1071978764487688286) (lf 14966972619) (lf 14966972619)) (lf 3506491) (lf 8412490009113151242280)) (node (node (lf 129204361732267) (lf 8412724223781565628506) (lf 129204361732267) (lf 129204361732267)) (lf 1558297154224209946) (lf 963856091224653852) (lf 9150593959243499175976)))) (node (node (node (node (lf 873787397950718084) (lf 8412526040109193527340) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119232770189) (lf 9372026976508780085344) (lf 95119232770189) (lf 95119232770189)) (lf 53332690034775) (lf 1026919680147488820)) (node (node (lf 1187977) (lf 8633913994989921583156) (lf 1187977) (lf 1187977)) (node (lf 450601) (lf 8781343815899115896854) (lf 450601) (lf 450601)) (lf 925741) (lf 9371702677753190219800)) (node (node (lf 119859250954395) (lf 8855392018564662329398) (lf 119859250954395) (lf 119859250954395)) (node (lf 15369543813) (lf 8781442903887011250214) (lf 15369543813) (lf 15369543813)) (lf 17249067257) (lf 9371954879332323426328)) (node (node (lf 88858040197222780681601030) (lf 9150666036628746534988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1744981) (lf 3440987) (lf 8264961092519480180776))) (node (node (node (lf 581639) (lf 8265060173910305767468) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 9372063010803357253738) (lf 11879702695) (lf 11879702695)) (lf 17248821471) (lf 1117004866834595916)) (node (node (lf 12147957893) (lf 8043744285419708792884) (lf 12147957893) (lf 12147957893)) (node (lf 105015911211163) (lf 7010528442413815775254) (lf 105015911211163) (lf 105015911211163)) (lf 140203907735727) (lf 7527082313574408159256)) (node (node (lf 4228128799) (lf 9150593966940080570422) (lf 4228128799) (lf 4228128799)) (node (lf 14564237449) (lf 8191327239711350259754) (lf 14564237449) (lf 14564237449)) (lf 3211535) (lf 7895963154052764991516)) (node (node (lf 26940786663433) (lf 8486529211176512684116) (lf 26940786663433) (lf 26940786663433)) (lf 14967038103) (lf 3539315) (lf 8486421100596199784488))) (node (node (node (lf 221195) (lf 9150548925446248644652) (lf 221195) (lf 221195)) (node (lf 7583703081) (lf 7305658325498614562824) (lf 7583703081) (lf 7583703081)) (lf 61029942616103) (lf 1026943869403299936)) (node (node (lf 100615582834835) (lf 9150593965840568942644) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705591) (lf 7010483408616565243930) (lf 69823216705591) (lf 69823216705591)) (lf 140753663541424) (lf 8264961083723387158552)) (node (node (lf 88521156264080) (lf 9150503897146556252218) (lf 88521156264080) (lf 88521156264080)) (node (lf 13758980237) (lf 8191327250706466537534) (lf 13758980237) (lf 13758980237)) (lf 3162407) (lf 8634085118581622439964)) (node (node (lf 97318121808009) (lf 9150593984532266614870) (lf 97318121808009) (lf 97318121808009)) (lf 15101272277) (lf 756688309341978648) (lf 8486466136592473571368))) (node (node (node (lf 1433735) (lf 9150638997438796218412) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 5903633720499123699724) (lf 3959873587) (lf 3959873587)) (lf 66527500738601) (lf 7895909108658213191704)) (node (node (lf 5972893705) (lf 8264979114614571089974) (lf 5972893705) (lf 5972893705)) (node (lf 5033746499) (lf 8781505950983259668512) (lf 5033746499) (lf 5033746499)) (lf 206716307046488) (lf 8634031073187070640152)) (node (node (lf 99517413499043) (lf 9150548943038434689100) (lf 99517413499043) (lf 99517413499043)) (lf 1695949) (lf 3522881) (lf 6715425583125804515368)) (node (node (lf 129204361715875) (lf 8634103167064992415834) (lf 129204361715875) (lf 129204361715875)) (lf 122060556427466) (lf 819747500218302504) (lf 8855464068462118993960))))))
set_option maxRecDepth 524288 in
private def p19498 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31e453681c3163931ee01585cc98f3074c0de81d114c931de2b685c295af010c56b4bf197e20fd256bc04707812b5656a8ad708be2ad2068c03301a111a623481b498eb091c0424077807601da192c36b08ba0c92174c0af01d109ee12382e884eb09ec03d827498e72e0c28743eb87d62eba638c28f156d31be1cc83c50745163e1cc858e98db108c2e08c6b886e31a62d585da8b1f0f142e083a30b1e1762633c2db0a25319623f84fe98c7104428540d5815a046a067c0d5001a033a630c2d50b81317e2aa85a698bb091c1774c5b8a4a142a62cc09900e1315e21185c105e610da62ac1170589314e1b984d098a314a42854c4f87be0eb2626c1fb1759312e206834d07fd310e2078c4298931634623c423188b169c21a4c43822e1002620c31d08a530fe056811c87ef10841fb4c3d9792167a61dc5a7087930e61e883a28a97099c2a54c37897e021261ac18b051130ce19883ac986307ec2454c2f83f60b0229bc171040d04a60a881288883103420242ff8146110201cc2ff004b0c9429b8038800f00941928537000d30b6013806e985702bc08d4c29975e058a613c0ad025a046a612c2d10511308e26c850a81c7040c05580e309ee0382610c4db04ed11062208162983f105c2854c1d89ba142a60dc3d917b5306625b8084980f02ac0744ba5849e2e925f4c24f09a12e7605b817b003d17561b7832e8ba30c6c22942638462098c0f945b5812a16d22e7c24f05dd15361488be90a9a2fba2e4c24f0a2e0bba2dfc523171116de29285028b6b11140b145b3813604242d6c0290b99165e22081648a9f13dc071403d807a153a002c03f000908d605f8b9c81b7011c603404f846a036a01cc039009d012e01c804a83e701840f94325807e0c92193c03f064d068601e81a081bb00ec06e45818b92165a2aac5d10aa915fe2c0857e8af316042bc45598b0215622d5c5ad0b5516862d685a08b2316b42c845b18baa16da2bdc57b0b69168e2d185b28abb168c2ae45738b6215ca2adc5cf0ab5138e2df84e28b7b16f427145b78b6e138a5f4c03d17d12fbe054803b17dd2fd60228bf4835b01140d641b5808a06d20d8c045036106be02281ae836701140d940e180860382073c04301cd03a602180e881cb010c07240e38086038a5bec04516f9305e295850a820304042b1c0430ac530561678224865f011c1974549837e1522609c4b51823148428e4549811e1522607c1410522000242cc42310b1303600d8322981705bc0cb4c098492134a603c0a506de02122c1c0a506e2021229bc5830a6d301604c8072980702640364be9846a2fa2600c23d0109152e1378084806300c4037407780ee152c06e4beb900e203425688148f2b011411f808480eb00bc03a438b871602122dcc07d04f11596124820c80a300e4028454f97d606822a4c0f30001067e2e885b909c5013616c8794800f00e40264001807200042d18565033e001c0018548800300e429e854f000116262bd858897ff05c40ca453f8a7e01da5fec31117252fee1ce841f07e92fe620f8a1497c301145f045758bae157e2e885748443025c110855e97ef05cc122820c97eb08fc0d645338a6616425f0c23f17c12fc62eb859d8ba216722e3c5c90b8d15162a280768b3316642d685da8b1b17442c645d384fa0aea2e0c4230a25161e13f82df0575161604a8bf08adb17542e985128ad30dcc042456186fa10c2297c0930a5d016e020809f00b5098e2b4856d04c5157e017806c82f305e40f140db80c200f40b680db03e615842a3c5cf0ad114c601880708a5f009c036452d8b1201dc2988546800b157c2b2852d0a5e14dc2c38005009d150603b83250a8217042c240db82da0682000c04b0002036a2b6c5cf0ad92fce1b680848a87150c03b454b8a9617042a045438a862eac06d4005800a0c925f8c13517c92fbe0a080da8b9b010402d45838b9a160a5f6c24105d9158e05580e08a9b15342d885628a93036c02585490b9a14da5f5c56500ee14bc2a24be982da067a5f3c0ad02412f96016806c97c701141258be182de06b25efc07b05d92f762888b85970a13fa5edc31917b3105c1d645338a66172a5ebc05903d12f5615d84e107e9165608881268ae317442b845358b2a14d42d2843497a70bb45e8c08308652f3e155881e979b05440934bcb886e0e642d48bc98b1e0e8a5e3c58d0ba2169a5e2c39b0745155e2ab858f8b92163a5e1c033032d15de2d085ad0aed166e2ea859a9783028413945bb87ea138c2cf85c90b752efe2c58bbd8baa16525ddc3cd01b20eea5dcc24704092ede1228206976b13fc21a8bb38b8e17242d44bb182e20b124cbc2c3058a05c44cac247040d111e18284469317262c4ca846f08f6265a4cac99f08e226524c5c991131e11d44c54baf8a4e140a5d6c2cb05892eae2d8854c97530b241444ba789ca13a42174ba586fa02125d1c0ab01992e8603c8162973f0f9c2814b9d816605fc00f4b9b84861342223c37506a9111622384450a152e660c58458972f0c0c1ad8b9586da0d525c9c1930306007a5c8c419171f0b4c2854b8d8832142a5c5c17304092e26209850a87f30d1c1fc4b8787060e4c0424b858b862e0e2ea85d297032e044dd83c713b92e061e583d113592dfe13f82d705712df60b9824503692dee20f839d07e52de615182b10f4d) (ReplayFast.packedGroup 6 0x27626a0c499104d05f60be84549a7f060422a4d3d853220ca69dc39913a933161368c9d998a327269cc2ab11c512b6256850e9a6f0a9c3f54d3585621e4a65bccb711e934ce25188229a63108c2874d2f85561d52429c49510a5336666c82849a5b126443b4d2b84e209a40424d1f892a126440f498d9a3e2632694c49709322122693c3c707a22762692c2a31031348e24c8497103534860528272931b263425184a11089263643984a51319266e43f84a51335347e24b849509322102684c823094a22a2683c02f00dd0666229819899db33b468488ba99db0aac6764cc7853224fa2acc47109fd04a666382ab1a0d01962ac857f02a20b2c5d682c1021e0b5409482f900ca094c1144d1d892e12544c84099813201ba68dc2ab1955346614c89149a2f0a9c3e2478185621e0268ac36d19ca0d5a689cc8d08a5344608c84009a1f0db41ab41e580b207925e5c42317953436250899a9a170c2c2a24cdd99ba23d2684c2991241341e15387f69a0b0a6449a47918f220a7c44c4d03823a0b124e7c39b0732273a680c2a70e89155e2ab8c6e99ff05440a787148e630acc398468382a21a0a5d9c437176613fa67ec423139d195e32b84230ce133ee153881299f30ac43c14cf7854e205a67ac2a3128d33ce087813899e30a8c4a24cef8a4e142a676c2a3111133ae151888c987317142c68c3899d30acc3644ce784da078a1acc37904920d62672c30308a50d66106801d06b1338e23a84fe99c3061c22a4cdf895611d45ee4cdd85b6225266dc30908a5336627083a299af0a8c4474cd5830e1162669c4ab0a1d33460528278999f07a410d81e6999b0a9c14c87a699970a9c14c87aa9347108421189a2999310944ed4cc78f0e0ac446f4cc5854e0aac4074cc385621e222cdc59b0b49330624a8968993b32744794cbf980e043265ec2990c6d32ee1e2865582a219546374c5f892a317a65cc2ab0532252265bc2ab147d0c86190819108ad32d61558a2e99670aac5194cb185621e3a657c31b08ad317e2498a2e824f054421e8c5f024d32b619a846c99570a8c44a4ca9852e13e2653c897054623da37bc3cb0ded161e11e820d002a0212288c2df0b0e15d42884ca58da20a8c35d4ca3947a126c51544cf8492133a650c3d1078a232a64fc2a311353276158878c99370f441e986d0846308c4471849311c908c624d849511e100f6118803c97cf10545f34b9d83122e72607c1c3181d0dc61b884328a9308cc2a44c9981420592649c2b31931322e2068c9282d3008c0b44c4f8822313a0ddc08f037511a61268468973f149c5cf4b8b848a2e2a001c463000530ee1be8c2d849202125f0c01d03692f1e1f68502977f0f741e04bbb85920b025dbc23f0365088e11f809704452e360b781b0970b0b24161400583b22f82001c00300092dde5bb8b85093a126c4c64b8596ee28a4250899896ef124c24b8495131d2dbe0ef809d04f12db6162821b132d2cde0498c2c805300a4055810301992c960b8819694df2e142874a6382e62eda522c0f9011a012a1b0c2cf06c126f61a584888cdb10541698c50899b05bc0da44cb8996020c266464587920f341e789bc8c8719b432283cb0c8519b61e883c70ca119861cd83a08cab163461d4649896611b2319c5210a15088e111827283e307c45bf45338a6613fa1d3c5c50b1a0e9a2d1c1510bf101de1a68488804b050403b4009978e0e9a001c009000600922bdc2d50b1d15161cc83a0800f0bf4003425d85b62c920cec19d04ba139427584e700fe011402185030a4a0bbc59b86330cda16f221dc4e90865097604084e909ca10ca0d0c0f7148906762d1857b07c2139404083db0866298c1e18047008a010427584e704ba29bc26d81e90c9206840ce843b0a891926075807902c9097604084330086010412e45a38af6139404083db08660f841e1804300822cdc27584e704bb18cc33086490caa168c1cc814b04b9298e02280430082298c0798ab8966f020403f8047008a116c2688b2d94de2cd4596845d166d29be5378b6d08be2dba537c46108c62dda2bdc3ed0af519b616d866c8af713ac2f285eb09ca17c41e182db0ad7144c2b3c5db0b5610d221dc1530c61097621d825d1775151e1688b8c8a8b01140208aeb14a6071c583453f843609ca258c40f0a150d860c7828884c3070c537425d977a169212cc39918de2efc5dd41a18c061814040807f008a010c27584e50bfe1824177843305b6322a002c0050341095e16582c283e70d84031c30306a9013e1668b8c807b00fc2318063090a05b40f9803d0342013c2b3825d0af612c20f9c25703e615ac2a3857b0a7e0984258425784b2095c2a284b099330abc1548790992f0acc3734be785a62f9c09c4c95821e0aea371c6e308e21b822ddc27f022216ea2eac5d50685324e1a68364992307dc2454c8f85a601ac1144c8d86220c7c00f4c0d801a3032645c4230b79322602c81ea957b2b4c1468abc8b7b2b3c1488b248b47036455680f9149516462de8591074115162d1854486d32a5c10a8b1280430084025403986d200e2643c42107e932165718af9024a2a52641c533074532061228173035d31fe11f816f03b206ba521c5a7086d02a6052839680ef02a403b41bb811602445214169837605a40bb4c7d88020d5263cc23d04362c760b8820494db)) (q (ReplayFast.packedGroup 6 0x1e4e20a8cee82af055c04244d99a6a23e221fc41906c910ee20783fe83e7332c3c9415b86420b4c247837908a611541818187031e06040ad84b3097206bc0f9843b06aa103c28584d9045210fc0348084887f2f9c3c8443b85a610646118c8e83e721a462d840f06a9056e22a8181030e114c01b848f02b60b4c0f9840f0a1614ac273815b05a6123c2298455006e061c0c081f3081e142c295830306f2134403f801f022a10ec20041f386060de4169835503e61064647824304f201e4050801f015a04e20adc48f06420b4c20a850b0a5211540c381810322056c62a84f50a52114c181837906aa1054268807f003e045421f840097cf010c176829682b701ac647834d048609e40ad8be698ab0b4c20a8cef030e063c3c8cd690f210c8616981fb18aa07ec245848f06f20c8467283549aaf0a7c44b47919aae1e42190c1fb091e122c169806b0832013c1908c8f069608ac12184d9030e060413c80790142007c08981389ad30aac6b44d87879e1c02426c84d078e0f54355484d909a0f3c3544d7d90ae217c1e486b69a7311c423d88ec994b13ec1598ca4945b324c36849ff80f60bba4ecc2ab1035274e12082ee90b30a8c41547319b0e0a222ccc5990a1d147e2518826840f0e6c1ce89ae802b081c00a851f10b235f4509459f8e2a0f3c4ec451f802a21641038731145634e4063801510b2081c3988a2b13a628b44e0851f13fe167c69c451f8e62081c00a88591456147c69c4d8b8796362a68fc2ab11d11cc63988207002a126415986b1055602ec68f4d8b87ae1c226c4c2b30e5134b66938c6b8796269a398c20710b20054696420798d60aac398849511b631ac15982069ac30f5434a486581b2319c2ccc59907751cc643287309a6702f445b47318e6212546994d5b85661a82432c2ab18d5214e6ad8d608e63031c635873110ca214a6c3c17b0312007a432c51f0b3e125425188649b0b0a8c3ce4cb785461e62398cc6b13a621643988495196d327e1558c9e8e6302ec24a87309b070bbc127824b08d922f615588bc98d7005442c8c6b1ad9360647c829912b535f66be8d7f855623626bec015017635ee15987149aef0a8c4164d6f85460aac44848b5855622d26b6c877093228aa6b5ccc711bd34961558d2499d70aac6754d6580b20d0a68ccd191159341668288d49a470a8c4184c6b90b221fe251849510fd2ff6238847f0fe1214e251885297e30f541e3870693a700544e98521009e26324e9c015108926061ce842517e2144a440c2a10d8d21ce635851290d3106462d4859802a263420c8015059a316c422c8730926126424a8874907b108421189d28fe7108442c47058842108c38246dd85520a64153868c8ce3103c08b8c430cbb3594202465785321b7228fc2cd0a3d192e1bb842c87170dfc1c5463580fa10ca00acd770029147e08b8d7a802b18d432b80150c96013c28f883c8c6b195c00a865d09e20a8c31a465d802a192c027851f1afa35ba32bc2cd002a192c027851f1ade10643198d290926126415980bb0d69192e1668015108a18cc09989808c8302a431ec0a5010609da2f4c17117510fe6158879687ef0a843cf43478146059200bc18b1751005600a8389002e005600a8868840f02ec38c4015802a0e2400a8017809e195c27d852a802b195c27d8d6f188200545fe864b0cba167c338401598820b3432b84fb1ade03145fe8981002a005c087820717760b542f483470c82193c1cd83d1187a0fe21a3c4210b3e144c31e85d7068e16741fb46579ad60b34440865711b602ec61a8719055e1fca32bc5d10cad20f66b7866f1af9195e44086571ade19bc5fe4657907a31046b582cd09d2195c5fe88f5116e231c4c083c5021e35b462346ff855e1bfa440c5d1107a174443485d11102266c2108d6b033a348c5fec2cd1302114c22a811317f917a615980bb0bd135f616689810226114c22a83151725167e210839b07a22f242cf85d9130e144c08782d5170935ee4cb8ba89ad70a0c6b54009801210d26bcc42319a535de08b82cd130135d614c89369ad735bc6b585d11089195e32b819c9ad70b3462d841909d60a646b54d73858a31741614d7186ee0d5a6b7c5d11a121744155899a9aa705c46a94d6d8b3a261a6b5cd6b094a125c4174d6b922212644154d099a463422643c39b07e90fe61cd83f89303265c22a483d9302125c24c883c930f0e6c643486990d2125c24c883e90d3261c25288689ad30a8c158877e9acf0a9c34e4ca59ab632926b2c3770865357602080430219081e1038d5c9ac70e242954d618da20a8444c420780fe081a6afc2b30d8d3576166801f022626526adc2ab05320aa43744d598556355e14c82a70f51354e11e8206933b020c21648819102125c24c884a91032204252899c908b211424b84990926211a694cd530932124c441499b9a52266a6aac4230796159c287498190ca12944c04c738556331a218c37708612f2e14c82a90dbd26661e28bca90fb12ac2118c72908b21f424e849f108921f64cc84a510f9354e51e849f10fd21ce6a9849f093621ca6a9ca29094621f26a8c12d023931865c18c6099fb108467e4d4f8a4a0f842814d4d85b6170204bc02d012e01b26a5c4250842277a365c2b30d95352615887849a8f340c05682c4932b0b144ca82c29a8b020c1774d43884a) (ReplayFast.packedGroup 6 0xa6e15182ab110d096612c884910ca276212cc8651036210c28184eb1056096441c83e505361a9a12cc8430a0609641f3883e84b3210c274883b09d620ac28184e51096108c12c83ed0d4d210e293883f0a4a211c28284e5109613a441d88ef10720f84273884308de0eb418e884091df108c42383c5188a16342a2849b0612114c4204865929e2b5c424884f10822194292884708de139c421486595ae2124272884b11de20ac28184e9078620ec5cf83ed07c220fc353883908460e644324ad791de21624a7c76f11de0a7c41548ef91de13ac42448ef929e1dbc23c88ee95730e641e38c82929f13ac424884f108211c4477c4f51085213e0c58454909b02cc00f4663881e316a1bbc37706a9193e32786af07a21aa232fc85710da0f4c35b464f87ae0f544274643909a35f231cc35307fd18ae5be81e28c4f00dc6cb45778aee0fd2310c043058602bc00f41f383e60a9c14f889a8c3b253c14c88ee8c3708040fa80148bfb05bc0d645e7848a0212267c487099d14d625a84de852712d42454039810e00e212ec5eb04ba0a4c0ce84e509d214d42f380bd0be20f34154861a8bcf0a4c27484e5033a17ac275861104ba193c211863885270a4c29acba104ba0f0c009800b1aba032a149c25d052614d42f583d70796190c05e85e68a6b17ac12e829307ae0f4427b82a30c5a02f42f242938c5217ac12e83c3008601041498ba10c4219641e6810d0bdd0a4e12e862b0bd636c41e680bd0bdd09762fe861d033a18a4313865f0bfa18740ce85eb04ba198c32683990a6a0ee212ec5fd0c3a197c1498081075e10cc0ce85eb00f2011455c825d07c617bc0b2815315d5097632f861d033a17f404083af08662ae412e8045008619d42f5864d0b1e0b5414b425d8cea01fc022863705de097255cc65f0c3a06742fe86750c5217ac331864d197a13d433584630a1e2ade2eb86658b1a31ba331c5fd0c3a197c14983e30bfa18740ce8629055217ba149c081075e10cc0ce8675052617aa32fc5fd0c3a0674315461d8bfa17ac30e862b09ca13ac27486110c730a6430d462b8c521964310c4f7197918762fe85eb075e1884314861d0c4f13c465e46218bd6108c27284eb0c560a6431c460b84fe32522fec0450086010415582b1054617f430b84f509e20a5c310862b05aa337c31381e904da0e2430584a50c3118c616682c28acf04445fd4293808e01140218b2f15b22d9c2b385130a1e0a4c231863709ea19aa2f8c5f10846179a30ec67508461962308c62f084618e2302c28f051a2ae22f5c5eb0cc636d4302807f00f2011402081e903ce184413b81850c3918460228db50c0a01040f381e904da184431884a30cbd18c62f58db50c0a062c31845b184fa16c2328c07f008a010c5d4829709e20bb2318c6630c3b0aac30e45eb8c6201140218665033a107456b8651008e2ad41d88ab707da36fc2f5463189d618c40ce841d15ae19443328047008a0edc1d980d91b6e2caa332cdb30522199256bc3db15ad19960ce841d00fe011c0218dbf0bd613ac27286310cca37041f68bbf0ca20bbc1d882db15993706275863109ca01fc0238043051a0bbc5654dbf89d60a843184c83990613fa6dec4b5091136ee2c68544985f0b2c6174db983f62eea6dbc3ed0bd536d6158829f0cc636ce27586309b630ebc321864d078a198a2a4c2910a9110fe035843e86b3121c1ac4a9188122a4208ac40f0229150e20583ac807700ec2a1402580be00926d7c26d030a07aa6d6c2cf030a0a226d5c45302fa32326d4c059197d352e167850a8dcb0acc3724d358a46142a61bc25b05f112f625e8c369a2f06145d44cd782a210da63bcc7709fd31ce21085128127024c0384317862e114a389c71316860bdc57c49fd98e6335a429cca510a51b5616c86d48b330e642cc40d1827202b406849a39a96268c4fe4a2d945a0aac69a4b39825a35ca586cd1711592a462138400951f0b3457842198966122a10ac50709bd08461088b39152608545874211951e084410c8a90951f2a3c1098b0c90530b6c16c88289b4f02ec0b24da580f201fc1394115822a1002104c23d0411368e11e82430915368611e82049b3f00dc2294d9d97be09041394d9b82e2082a6ccc0af01c1365e181801e9b2b202415388ee9b27092c0d74973849e134a4adc97305ae256a6c8c489091e05c45f34d3b85620acc34f4c0f81e6303a2a7c54f052d26ce15882a30f55081e1038d3b1365363e05b8b928f671eac16b87b2809b0b6c0264d8d9196359e15387e499f30aac67c4d4996862c441088b3a99ef0aac3b54be7891e12e4102486f816e007a433c04500fe2f9a430c86f10ce107c430415b82b6122a0dfcb4714ea06fc5934c93849a06ba628c24d036927561558d489347108c4ea470793461c1a32dc115080915d616c85130aea0af2327c64f078a196a26cc4d9055633da5a2c79d08421e7a578c41518a123f616c82db11f926c61e888fa8e270bc41798af08e230b6415c46ef85ae1bba383c9a5084a26c2382c7050e221094383470f8e26107c3874af395e60bc417b8afa95e72d141798af2945b28b46498d669a6b324c158868a9997332c14f82a10d39332e37482af0f51315615982a305621a32611c7d5054e22ea536c2db05b2241a52dca6d03ae074c0e28a5a8eff1b743bf82a10d15))) (q (q (ReplayFast.packedGroup 6 0x13bc2ac84f311d613842e18b831bae236c0a8874d0aea157c47a803b09ee225466e8c7311a2103c62182bb080115d62ac823111e6171415184e11b0222522accdd711b605443a681530d9a08c447983d11a651386270823111e6375c46d81510e9a054c366862308f21e340588daa89c308c427f88f2877708c426a8ddd193908c61dd852504610eee5e38dd30d990d9e6348cd68577182c44f423191e208c424e85d1115107be45b88c71bae236c1e881ef086e0a062d382378b1a371a0f7cdd711b60bcc1518895118e22dc2c784f111e905561c48d08807710746eb88db1bc60ebc217866500760f0c1e585b711e500ee6f18dd7075e10bc332803b112a0a8c15088f30d9a05362928bc68077375c6f183af085e236c47a85590a26176c2d58cd70e9a00ec5f888b709d623cc15980bd0d9900ee6eb88db1bc623d41d7842f0ab2144c2ed85ab19ae1d346ea8dd711b605340aa82f702a6378c1d7842f11ea19942ac85130bb616ac338889f17a60a2c2ec85810bae157c312810f0aea0aec21984e105020d9c1be83bb007608dc0f784eb169233144114dd59bae10bc207865c8ce3375c46d8cd70ce21d322acc8f505aa0bcc16c8cdd113e37542d485c709d6095e31188f3193a0acc27a86cd11d615644718dab01be046412b82969bab375c21b88da8ccb23d46eb88db11e237a433288f31baa0a8c45488951bb2170c5c18d791b01199647a866507da0f846f388b68ccb37a46eb88db1bca199445b4de99bae236c1e183c51bca22da332c4350cca169a6eccdd909fd379e6eb88db0d9a054c4cc4de58a860c741184de3918e13a44798de1995613dc4634ddf861e0eb26eec8f1093e127411888231152376e0c38cae9baf375c1c388a89bb311ec2e888e29baf0e446eac49d11e1374e27582a11129360627a88ea9917322c5be82c0994f329c14c82ab12ad327e64f8d809ad710341a4831506c9198e16686629acb0e441f74d0b891e122412484d09917092c0da4c638222219260cc2a70ef5300e211856a97e30f1463642fd807e0bf25eac3c51a152b5e463889f13e70b642e046058c0a27ca556c44b09c529661a68ad694a732cc22b8c8b005e087c6014a4b8a26175c2af859d17a928860078019019907760ee81ae9417035420249fd831e115a04cc02d0131025604a806f805a01ba4fdc9fd1ad5218e25284a110c527e64d18a208c0b071430249f38c0a070c0dc8a588a5b0074102820b049226f21dcc45d07710bf617e836b0a59024e0498d34935f0f746b249a58a52318a38bc52104d22fea322c4b918310f4e32283d307aa0f5c4d246fd8e2e1bf21e9c64513be19141e989ae9307260c2508a0093a3107c4f9470393a2108c4fc46f993f620f450546f78dee1c7438183c50e191bde37b8bf10df11bde1e886f68b07160c55680f314a5160e07c80ef149506862c181a09ba310346a54dbf8406344a6a8c1fb091d32ce1a6848e8ddf02b46a846d58daa0b6c3774c21848630822aec4cb09a20de4247453f847a14fa29ec55d0a790b1e243856484af095c53182c68097023c0254c3d975614ec0284b0b89d21e6a555c33d08a529b60ed8c0a94cb09c404f81ea94af0a2401980cc94a30acc3904325864a0aa415988ac93d71294378484b8946212a474ccb311d1212e250884a92db128c25086a692d70f541eb89b492a309b46df47ad8fae0b643d6490392da0b5c4a8490192960b5c4b5483785b60b64480483585b60b644814829905220d416b88369363197c49186ef07a60f5451046ef8dde1b52266c4cd03651b5636a86ea8343068452880f31555068607f81a092c703fc527495b94da256a32fca6d05b223fc16d89b0899b13340f5464f8c9e197a192c6f505561afa17ec2fd064925861e28c228e8327ac23f87de8c0b181458581d714ad18160e681cf14c916f630285bc8cef1d0433b43f3873630f41f948ff85b20b6c47f474182a6053c3a046778d2a054433b492392460b5c4b0492f92c60b5c4974dcf873a0ee26e6cda31b9712e426f4dc98662114a6e3c399078e0e8a6e2c4151a6929e62308a788b0f08ac2c3822c8883006c08d84409b870b2c6e081f90581370600f811905852eb600d81fb1862123c5d6837902320d526dfc2cf030a0892297cba900662b6210ec21d0a5d36de15982ab0d9136d6238872a9acf0aac6b34db3893623da6d8c49b0d9d35f60da81e09abb126c6b746fd936e0f5c37e471787a20f5438b4cdf87a20f5438d4cbd8942245264ac24d03d12fee25f84de95d709a40d481e88e3f0f54384470f854e239a382c7050e1e1c7a56cc1fb0406065a1f2c3e5176e137a56bc0d5088105160a0813b028a2ab254ec2cd0581024e20484150239009e0138092950b00bc62c42b985be09fc15c4a49815a1002511c4b30911276657e894f85ee0bcc5a3400386d6000a477c0a30891201e3fd88ef1002204c23788088ff7253c40387ff08ea1fea403c47108f6201a4a7c47908fe120451148ef91de28bc23b8a2491df11cc23e8a368097008c025458381de03e407e8a488397368c2c1413f827e2a72025c1cb0095219613f82ba80bf018402f8a84833300ac0cc48438d8e1b0c21186d2907705cc12281ac8137026c0b2437586ea0c14197467f82a6054433f45b9848616e45cd43e7869a11021f2c24d0365) (ReplayFast.packedGroup 6 0x296c31b853f1b4a0a5c05d82cf031e199c24a84a10cde18fc65984f11a060bb21e9c045008236bc1e981e68a8306741ae809301760e8c2d185930afe0be21dac39104b90d760ce835d076a0acc15782a90c0e18a46d6865107a7184c0c584a30ccd0ed60ce835d0bde0ac415585df0bc636b432885e10316128c2f643a5808e01042be858d074a0c241a14093808a010c16a82970c6e0b6c16b86750c760b245c280bb021e17e42778659012617ac2ab8bcc8127004c049436b808601041ee810c8017010c020800b021905662948d4a80170564005435f8c0636b40c5860f0946194a1aec35d05460acc2f2435d8c6e0a842f7419d89d60672193c291163109862558261163d06762728b9f09d217ac0ce8611064e0a842f8432789d20c9c03c804107da02ec0f74327973e097217ecad90bcd0a3e147828d157508be4808b2683bb122c00a41db876e2b720ccc05d159904961a28b7a80b705bc22a403f88a62b62015c489187900960ed816f024a0104015805b067a0664059801f050e32040ee8337060e0094229835f0452302a012c337188605bc0ed81251b2600fc2d9805b067a066405981af15be02ec08d81dd045e324c1a08a6d01d62cdc01284530ab100960c788071496253c57a8b0115c22a34581808b06d60ed401241258056076c5558c0b024a05bc19e8199050e016c05d8055070a0e241dd8795166e08a2092c4f502490bd624d82f485f704444c042f58942267a092c02b03b62aac02d816f067a06640598a6d00aa010441d81ad0106093400f848b065a13b4183835d070e2dda04cc2a30ed902461b5832680c30f4c37b405d80ba0edc1d98b5480bb2d5c1da8b5e807f016c081833d03b605bc621803f03ba2e346c984eb0b660174229880680bb2abc56882f5158d00fe0ed85b3008200ac0b7805b03b60cf40cc8c6109ea06b4117808310762eec002856908b6310c02a846b016602ec06a8a6d003e04ec17d830709da0d741c38099011200fc17e8ab0807f01740488061007e2b0a048ca9f15060494584406181220bd45688acb1592018455f42fd955e2a845548aa700c3018417e408981122a8c0458a7e811302440448a80807f00fc1b5854086bb0e5c29585d106ba352c6054c6183b613d45f1456980b60154020824d0ad1310e62184f5000a0cf462184530056076c605816f03320b3c02d838909ea20ec11480bb166d310e19e805b0712076c0b7802b03ba32040cc80bb166e114c60582cf04512b0617982f7158130f65fb8228984330844a48c2d85621e82610c2a3178f0a7c4004b8192ae0b5c4b84b0996120a7c158875496131ce4151874480b700ac0ed805a95bf05bc0ed8d93190200ac5dd85e703292b5e1e383d10fb52a6e14f881294db139c2758b8c94a70c0c18d848b06ad292e58482f316c929160b78be309ea364a2f3c2cb0581051e0e68a4482870aac2f341418e660aa447b413f970228744f883c5139904f607a8c3d01b904ee09d8141027a051c56f413b827e04ec0a18aa4827f04fc54d4a1596fa122a506c3c71b0d2576043800292a7350c50a490185222b4243bc8770936220a201c351080523d651d8a4108de28ca214cd7305d5100e2048429080523ce3cf87a907a21e6229ac5210a6923c61d883b3159523be4778991094a21da477c4a309422122475c87f1ad9096625184a104b1238e16988eb0eb20e24169876905a6238c16782d30ea223ac3ac8ddb1a0123ae16982cf0ea212843b28ce11a01238e24d876491b70f8c5ed48d1997a2522463c03b092e0e2445648b78936239a454cdb311cd227e24d8ca68f03368c668467d8cfa1284340459b990e166c66b455b85b21e020bbc55b02ed2256210878090cb16842ed85128b2b0b5c2bb456d892600ea2a9c2d90b2a15b42a9483783ee1232411c95d0942259a005c00b0026034a3c6cd3f1a2515de088839b0aee21923c0c11114951d2669787488043021c010444991de057c224475f85ae21923a6c49b11551c6e1558cc28e3333ec47b470f8e1e2002379c2ab0f011b3646c81510e951a1615588a686cf0d9c63346838636294a338c947092a254a332c2d90a251896378849b0de5055614d8d18829f05543af814f0e31188e38d81510d09182e5be81b5049a122a2f3c2b30d9d16a665a88e48b4b20dc48045819b6e1c9c15488e68aeb0b7c2e040c19346283205ac0b50182007a220c3490881077611f81dc8ab300ac53644e1814a3082267c1030ac5041e083809a886f0de426743bb808a179a04ac40b07fd017e09a809480bb017402f403d86d600f21cfcc5519950aee244848f06f630b212bcceb1a09092e12484870a6d08c612581b283df30a465f415582a61a0a01dc23111e60aec11888f31bae236c47a803b0846378201dc23111e6055427e8de311ea00ec6eb88db086e07bc63085a483df0ebc11888f311ea055401d8dd711b610dc2d485a50546171c2c08b83112a2b5c69884f504ae23ac468845d1b9d055611888f31bae236c0f788c707960e7c47a842302a90e7e11888f305770a8c278889483df08c447984f71955055611888f30076375c5d988da80770eec478803b11c612841c488a88077375c46d81510e9a054c3668d330076231c1dd88f11bae236c0a8874d046223cc1cf81ef0846107c47a88d1081e18cc16981548077)) (q (ReplayFast.packedGroup 6 0x1c24340842319ae16bc1c486f10cfa125c25287230bde1ac2039c3a505ce18dc039861507720a0430c43b98796108c0a8887305660ee2039c3a505ce18dc0398281818e36da039c2e7074a18dc140816109fa18640a882ab19d236b41ec8c1b05661bb435886f105b2019c57c8a8917be01ca1d2c2e7017a0e9417384f7018618dc0ae862d07961832316c0c30c1a108c155874b0712335c45385af094a125c316881e874b0b9c05e84fd09ee0b9c31b83a508460aac06186cd113a0b6443943a58556030c46142e78c6e0b9c140864502b90b9e31b862f1b1218bc31b863f0c6e0b9c27b8d2d0c5e0e9430a43b985b21bb21d2c39908460e9463785d90b1634c45de83b88c8b15ac6bd463f85661bea31cc71507a21bea173c2e70c6e13d431c8a5085cf18dc27a8a27141e26fc15588e114a202ec27b876105ce278231cc0c30bf518de3178471050213d415586cb1b5a0acc25186b28c5f05742b582808c5b17bc01d456b80b211fe5758602888b102428542e782a22662140c15d0722057414082e7050213d431b815d07120b5427e86390c5a15ac27b862e850313d4140844508e211fc1598698888b0acc322428189e2111427b80bb09ea02f4140462f8c5e18b4211863e8c5f2ff4211862e850318dc27d812913aa108c27e8cf9050210d2222c4f502ba13c431b839507120e140b184f70866194422286390ca519460ae84f109ea0e1427b84330c6e0e540b183890ca20964329c62d0c7e108c579465182ba180c1c484dd1b9a2632326c01d0022065a323c497193918e6238847f09421efa31bc6370c7118b631687ee8c8b1a5c23c87208c7f1f7423c89e08c77254c4fb4639900611e4513463788e211fc405462f89f611c43a0462d88f2283a314c40b1415189e02a80848c3f054439f42e785ce180a309c4951939181e6dd85d68c070e1414a460198d626d22adc7c907961f2a287c3ff17da0d12201c7070a1d0b86170808487e7032430f43458a0a137a14ac395010905760ae847108f613d427d8807055634e46d684a310f5057627b86030c2613c430386030ec613d427d880713ca28c40ae8a01084a156c4b382ab11ca030c68b89c3074a0f1c2ec83f30a1e21141a284a709110576301860109ea13ec403815d0b52345c43a84a5070e263a0aec6030c0213d427d880700b20fa415588e51b5a21d424c8a290c4e06a414a810d02ba309c20180848c4f13ec403805903d2079c63c8cb3094a262a30fc0b9003d186615986808c2f0f3c1e386fa8c2b0acc3844611861e02d2303c4f50c0e184c05d860e8c0f11d45288475017617ea300c6070c22180405d861385661c92308c6070c1d18262c68c448c0f180430380bb08ea18222ccc4230b31183615588c28c03180430182ab11ca1d8c15981510e4a030c4e184f713ca26642788a308c0718343038dad09ea11d4301460f85562392306c4f50ff5182627a8a508c0f11d427a85fa8c0b0b646364603893e21c21aec11106b91806508847509ea283a2ffc2cf046b08d414445fb855623822fcc0ad019917de1a98d5085bf0b7c44a45f586a612222f9c52b0a8d104e2098d4a8be3130c262808481db2b3453980ed15f116ee20f839d0b7517be0fd806484d7099413580848bdb01ec0b142ff85a60bfa005c00b187502d600580b48577002c15d45eb80161e322f2c00b1a55178e0058dbe8bc3002c32245df80162fca2d1c00b0c4d166e0058dc28b27002c6e041cb8016072a2bfc00b109912f600584bc8ad3002c6d541578016055a2acc00b1b2d155e0058d8e8717002c1c5454b801632322a0c00b180111860058c74888b002c2a5441180162e721f3c00b174908d6005823487a7002c5c94085801602121dac00b170d007e005801e874b0e641e38bc886d712d403b435f85a2142a1aec41f0b350bfe035822a84f30b3c144426180160f9c625834d057e12341c78ba484bb002c31c801e845b02cc0af419d898230c20afc00b0e61048e206850a812704b40af408186262f6203fc00b018a21ba03cca4d01f22aba02ec0f301de2952023c23b12b901162088d3480872d94594846116b5010602e8ace80270b4c035822c80170d7400982a30556002c30b8041017617ca020c00b00260a8c1ae82ab0c2e030c316804107860fa41ee85eb0caa18ba020c0130546002c1ae82ab0c2e048c15885ff00f2010c020810d02c6011402081e7050e1112005c01305620d740228043052e0b5427b800b07c60fa42f5825d09e202ec4338ba9008e17dc2fa858f0bf5011e0a8835f010236b40c5807f008e128c30a404797e2011a040c6010b1e182203fc66917e2191a005c35d0082010c08684f110ce002c05d82c9088a2e82023c60d0946191a005c35d00260aac12e800b17b6313c30c831d0942187a009c35d033a004c339804704ba0fa40058bdb093a18fa023c19d06ba011c021807f012619645df82ff06d501fe0ce80130ce6020403f8079008a010c020860704f20a7c12f8637052e13c427a86750cd62fa41304093833a004c339835d01260f0c1f183e90c9a17ac1cc8541008a0104129825b03c206143094093833a004c339835d008a010c020810d0186052c326839901260e9461b82f90c26094c0c281e085ff02ec17f4013876a0d740ce807f00f20114021804100260f4c303829f0c0a) (q (ReplayFast.packedGroup 6 0x1954503841f13d918ee433846f0c75219e32a8a18909b127c2518a2e907b0cb427c46ad86960e5a060c9a313f2030420f89f48d4b0d3c1cb46a39106126451e4679879e0f5c4bd42df8d4619e435286af0d5a0b7c35c4835893e128c392482f966206f45a64821826e0d7a318c63102660d7a40fc49509261ffa40ec01504062eea0afc34b02bd1f263e48a5f08ba299a406c5f1035612241a780848a7b2c9424541698a7a05a2405c55d09151fee12482048f97146c27c47c988be29e23dfc7bf037a070c53547bf94c2074458d407980f20a441468acc80f331c4591405d80ba01e23c6c01b002203323b1c21b1aa516162c282108df31d8c37c40d98e3a036449f45778eca25a44a4857714051be64ee8a1f084a1be23b1c83d13a21be23b0c0a3072d1b961448033174518be15186e50ec218bc3b182b10ca21e92317c2a30c5e0a8c3728763056236b43d2476185461b943b087630562213c3d247618dca0a8c3b0420d841a02ec3b1c6e51a351d864a284a112211d76158879e8dcb1b943ae836105460ac424c884f0ed91d76151862f0dca13ec24a8dad18411b9615184fb0eba126437286188ebb12546b7474b881234d2384c3d108791bc61cc8c388dcb33843c846378de222bc1e588b283f307e46a3415988120562315c7fd09362032106c20d18a9095612a885c85ff060c144420d85461b94151820d194a1c243288637041b32941b0820d194a0bfc315473f86821332398c5211a951c8e24f882c8e13126424b882a8ca3062c6574597847e06d218bc3171a7e0fca0a3c023028d08ee0518596800708ec001461d8ca218722abc5571849069e0d381e68ce319c424d87088def053c24a868199fe1a040a9875c861b0c344d742ff9b5a1c8a106c6f70936124c678401385fe004c132820c8e5700d41914723909e13d431b47218e16313a38fc4a30c9d1c2e18783f2847b069c0f181e702ea08f402b82768e13124c4a2459f9b16167a381c4a91a61057e2bf801902bd1c0628382248dfb28c42388a388df70c34208422d9b6a1c920d6c2c90459016e126805b03591bde151867087ab28344d683d50e1519be37b866f12351bde1e883cb12311bc61e883c7118100e65aa8a7316c62c4454a8b5d0046117401c40ab81560432376c34103d102d61f18ddf01691b8e2368cad18651b360fa86028d9711c433446b3978a371c4eb467d84da06144a88bf703c519d667e863a8ce72eec30d80848cdf0f1c492466b866e0094236462b84da25440c2862a8cd320d44814335866a0c1a333c27100ae133626681e88cb3060c2d746019a4e180232ac7030842332231cc6fd08e218e2329c03d05460acc371465185460aac44946478306265c08c85ae8c7325ac31c464585461baa208c4111849164618585908c7f11b40d586028c6f0a8c317c62f105a1254417462f8932128c4a2462d8b4a128c414453785de0b245d4853705811866155881889fb13f411246178546325a308ca05083e27a2304c035019917be6c18bba897b0e5425e44c780fa09da240c24303d10c5618a8452856b122c24784c706a900f6278803c80e71bf423a8480807b13d401e847500e60ad422a818b19c20aac24f8820807b01cc22982b508aa062c670803d0556209418d850f894a22aa240ccdf13760f5c38042b5890200f427a82b5007a13d42f784818a1e064c03942b5890211e415a872a8a1f00f427a850f09ea00f4155878b08ea1e3a2f7c2b30d3211d434d455b816616ba287c48108f20aac476440780f6020c1cb42e195ae156a01ec3910079051666a826d030e0cf40f540d78bc2122a01ec03d00e63384039803d109e035c1c484fb064a0aac2528d5a81af15ac01ec0731882035c039845508a60c442ab807301ae11540c184530a9602ac06b80730326058403984f5007a035c22a8183023e0a5c27d819309ee0fbc0c78453070a0e5419e82e1034236446ce8bb914a6296c253869f0d2a3554349411f9902324c245403d80e6035c2f781830b5e006c2ab807301ae17bc0c185af031e00f416480ad132d00f606b80730bde063c6cd84fb071213d40c984f707de060c2d7801b0a1e02ac22983851a1e372419e8161034205145e98d9d1b26047c4b984070e0a00f22f7c45500e5064e22a81930306114c188857e8b5f152c2294599884618242a240d789f6035c516450f8dfa11e4287861907ae1a42287c3d11ac1035e0398c4109ea035c27b850f0b320f2c30c450f87a20f1c4ed84790fb5035e03980d70bd6037c1c484f509ee01cc69f85af063e0a5c16a84fb09b2185c67c431f835e324c648411f92e6047c5e9850e81af01cc27b85ef063e11540ca8bff00b6184424584a701ae33e230cc9b708f21f2a2ccc9a908f21f2206bc59901ae0a5c16a84fb09b2185e094858f13a9185645184a51039166627d84d9025216644ea4611871216ba2f7c45300e516be27d86470de513f66838228828b11540b0829718fe1c4a01ecae516ce2dc45978b4b167e2dd40a2803c8773108c66b438f871e0e0404243a580fa058a0aec6170e3e269a033c6810de2019c358407382ba0e4403942e787122632039c4f10c6e01cc6bd863700e60b9c0618d7e85030f8c308854280e718dc0398d890c6e01cc17380c31a3d01ce1738637074a0a0403983a50c6e13dc6c5815d0566) (ReplayFast.packedGroup 6 0x47426b84e10822004462c818b018e007403382eb06be04dc389864f136218e42d2411d89960d4c2b1856107810366279898d01b212e4270873e81b30f0c1bc84a709a22e6c03d8165023a10c413080d90a85047617589d900eb01d436a4067890e082a00bc017070e11d403381ad061a17bc00b801b1a2e047429b840d077a0ffa186c017070e17bc00b847500ce06b468b830d0a6f006c08e840d07fe10cc041837d137a14da31fc86109461be2186c01708ea019c18681ac8bdf005c23a8067035a006c1a4811c865713840f4401780ce07bc0338475035a005c195883c802f005c033805908ea06b400e8d170c7e0d0c1c283030bde322c2f281e88bdf12ec511846d14c617ba31fc06707ba18fc27c46b189b6122231fc475002e345c25d863e8d5f2f146e3886312f11a1e34384a1094620e225dc4b3097614da355c353060d005e23a80171a2e18ea1d3c3a709fd11d66d6847486530c141948d0a8d53264424e8a2e8d0f2144252897488eb1a1c1c884748d0f30d403386810c462112340c84f0c7519fe3178d6c8ca7248c16c82db11f5189602c8c890c4a079a23ac06708ea07be02c83ed09d232fc05181ee8b2f07ac2cb81e688eb0a240c5848508ea019c311c289031205ec0af862288eb0a240c5898d051211d403380590312062c0bd857f0c76229c1a9841b183a142c0f484d71716122a311c48f0ff61222242c62f11d511d6061806685bf18a41f94217906a1ad424d86b080cf36b40338391042d0aee24f83d4842f0a240c5821684c311d447a421780ce01ce1c3863a80cf019c14481850316062403984e9090a085c2fc899705860b5411682bb0b6e0f0c16f82610c23128c4f542df89461a0438a88410e510aee0c5818509d20b5441a822d845a1ae210bc289031612140c28073031205ec15d820b108a0e5403686d505d605844c686f718b62a1c576840d042e0b7a15dc289090a01cc0c5818502f619fc15d883514b20b7a242c485051206140c582e70c451216144818900ce12143298073051206140bd86110cff14946e68205091612dc14a46118316061417584e901ce0584316867f085e184233fca590c75194e27380728c4706140c58844845b1aa4357858f0d5501ce03980670512062424240d98ca62f72039c2890316019c0c2816105d608b431186d5115e1b9406c841d00e6077c1a0871300c20cdc1e0407380ce0a240c2818b00e608b431186d5115e036420e88e101aa061433f40d98e3e036233fc78d0cfd036606c86e90e6a1a1c1b3871c81b3194c06c467f8caa07a42668b8b010609341c4834518fa123232ac2690c05188e1168289030a0bac039818b00ce058403a862303be158c43d86550e2618e631c838911dd1956175816100ea0d04311c563116508b60398289030a08b44708219171631e432a81e8845b0a24175816100ce19fc37284f3034201840ef871280e70a240c48067090a0a240c58073115e188c451822d0e5a11bc399422d88f608b2311c0670512062c03988af0daa0bac0b0867f09e6018457c8b610c4611ec386407385120614175818b00ce058436581df108e0d04372807510f61c4c32780731099211e14481df05d60584033867f09e6018438946cb85d60a240c5816100ce1b2c33f856300ba10c445946cb8dca068233fc0670c8b13cc1f74543909a21da072c49d0936264206ccc770c8901d6159895a80cf0a240bd8721051205ec03380b900ea0fcc1878543023901d6144890100ce05ec0c285b700ea009402b80d905122404033817b0b6e01d460d84f3030a16dc0c580e301ca25b445745a5967a2d1c1098a9681cb058445580e488631694365895a81cb0bac316887a80eb0fcc1878847107a0d0a033c34112020e2407283a907560a240bd83f30ac60f841ec890102c2062c0c28075107a30740f48c8b03560c1c29b8353086219fc382806704b22c1c17b8b5080cf05843408067151519fe0b0858305660302072c34101c903fe07382eb02c210bc43a862f11c2256c06088c081cb0f6407383a905120f844808185183a07a45c580e50a16135c24540e585d6058431788e112b622ca06cc0b901ca2f6c175816107e60c3c2a183ad085e141428180ff0c5e23844ad80c101b22bec5af83cd0cfd03fe07f887492032404144818b030a05ec481c3f3010218ea43ac87509f124061d483e1182d23b63178d288e4b373430140d9885e277c06080d9159d1c3638e870d18061cd2312c23f04ed12162fc8d72888f2d7459d848516c50aee312849d09421c9207fc447057503de07b8acd01e629ca07bc0f701fe291a472cc7903d1238631786b709321cba308c87b0c22230656780ef15f522ce45980f901de291a459caa501e6293a457c72705461b82455c65311dd229e5f38488823b04746b948a385d6058436a8afd0c46126c340489d885e1c145af489584ee35f243dcad101de2bf2314c3530c5115de2bb89c48dfb110400f44758dfa11d423d8a268df327a45fc8a048c23184437c48758be211b2438c407101521be102880a90cf0d2c247484787b20c3c1958342908319d443946ad80ae07a232ec65d080119ae196866b060e015c356466b83d211ac1a1465580ae17c4335463b8c76127c24e849b108118ee31d8875094a263a31dc4a10946211a308c63b0caa11bc67e86108cab))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee07a803d09ee14cc07d8167093e270c6e389e482cf21446e3885a81f7126c25188551b8e217207ac0fb02ce03d202bc49b00ae128c1e88854815302a45bf41778c2e059e24d80fb9aee127c67a40f58946348a078c4a31061036e47f8260815307b4659409f9a3a343203ac993094a21e2034cc3f1329019e357868680bb19d43f984a1107d00e66cc8d72806b00d407d80f1148d00d652780f51549005e17782c08027213c009803505a20b3c0f78485002e004c283803500b2019c01c8271070a0172033c01305a20b3c00b803500b207bc24282cf0592027c0bd81a680bb09a42a084db0bbe123201cc4df192a133201ac01305a202a4143806900ba02a419e801305920b4416780690152019c18c8017072201d40b0830f075600d41438a6500da0bac14181b703ce165c0f58b7d02ce05dc1c2833109b6122c1ab88e101b600e20bbca7515fa2c4c59e814700460da40b9c1770a71036e07e89628153004c16880a914420a1c00b845900d20b3c2cb80db090a03fe1a085b681b7141c39240a980260a1c00b8459059e02a46a784848153004c00b80a90caa0852054c4b90c050296270848a80d3004c2738069002e0b3c16882c91442213c242809f896608646d0821480d3004c28482c9059e005c0348c4109ce1212034c4b304322e2c371401780260a1c00b40578946126c4354017802e004c1678625014a322200bc01700260b4402b80a9050e0176510833d0b2d015e009801700ae0cf4143805c80af005c00982cf0592141c02b884f09ce140c19f80691089019e283850307c2139c16882871442027a02bc013059e23b406d8013050e02a41688a2105920b3c02b8066813f0cfc2cb405780ae027a06dc01301b618bc1678d2881b7004c00b80a901b6213c16482d1006a1e34279832307de01840b940db859e0b24427862c8153005c00982cf06320c7431d401780260b3c5cc8845002e004c2838503059e139c164834100d1027e06d8a21013d01a6034848b171623940f3401780260b3c5cc8073002d01760f381ab0769005e0098b99059e211400982d1002e02a402c8a2100ae0b24167805d050e027c06d401780260a1c02e82cf0592019c00b8d0b0316068a054c0a9002614241d640a980260a1c02e82d1015213e41ee8a210619036e07f848b1716078a054c3d909f101760098b99059e21140098287059e0b44164850901520eb406d805900ae058407f84f300c2017207fcda304ed036e0f583431b46036a054c013059e0a1c11e82c9015203fc02c864481ff07ac0f38da108ce122a054c013059e0a1c11e82d105920f8c27983f3065a18a406c8307069e02a402b880d01fd02a605481ea80cf21bc6d18067142a07820d1c48b171606140f0418b80ce10dc2ae81a302e906166d1813282e70bac0b080e714b22be456680ef113904ce0528276802f020c03e880b04ee05cc0f040138266004c578801682cb2b0417b832682732a941488ae68267005c612818b1b5a01cc009409f826e31440f14067841604dc44a824d03c1017617587128027004c00b84111b5a005402e80670912122c1a7839508c219ca042c117081e0d4c20240678026005c2088dad002a01744de81651751017600b8013082236b405d85631752062c063806709d2021429288690b6e198c62d863110422e9c09982d5058a092c02e8335067e18fc04f405d866a0cfc04f87050cea096402e409f8b0618441164085802e004c042820b0b9e0dcc339408589ce019e00980171b5a005403384bb0972199c2f04067802e004c29585cf058604cc2854013802e104403380170026021433e8013013e005c033808505cd027e1888b98810b0e54008801b003a26f4244848b06a636b40388da1068a027a009c067010a26f400b801d00260c544224013830a004a042c08506022e6400b8067048612245bb412188be11745904085909e2ddc03380850911027e0908da70271021604284e7013e015c352409f803a165c0c281b4810b0c0c1a780850686027c1cb4085802e019c042801d041a0614186c3410b2d039607282f5145d08361818b990c7506d600e840710dd021618180c7069e13cc61280bb08da07641f7866a80cf005c0338243010a104418081b5041a0ca2042c0170822005c033824306f60074234830d06be02142db84e709a60ce42404085803a15944a8808486bf229c0c28ce6861b019c1868329865a132a186c067058f0cb41944243860a1042106c4d70a8d06d621f841101b314b4433406781b206d400b86fb00cd06d60da801681b3019c00b80d910d2005c03384110696083400e82c701b22544328887f0cfd036600b84110696132c27385f280cf005c033884f01b236b4612817b114e263206cc0d9109e019c00b80c7036a00d4191801d05120614273824284c3259416b89408487132c685808310dd082e03d807d09a106d6183841082cb062c31d4137848609da06cc017082236b400b80670d0200744538085841a266a034c069049a1202034c4d1098e1332033c0170176019c0c280170822007416383790456089403482650109019e00b84110606031c1bc8c250316019c06c81370b6e139c20384d0826f13e44c684e1096619aa06cc01d07de139c31d80d91319047647e892e81b312e40da84e10dd9019e00b8411184a062c27484f301b2) (ReplayFast.packedGroup 6 0x19bc11681930496319425085c5046e242a125c4a1121108b633789390f421d4c4a1891d08f213fc2e585ab02a21c220bac17500a60d8411689490936255a116c013178e126c54d41758026014c1b0824a810b01140298085045a0d84131817484c30984496426380a608b41b080130497308411ec49b16f108b6042804500a61cc41c4841a842f063c6574085842e08340228013072202140bb4217841a014c16785bf07220a8c10b84a10936244a10bc947093a243a106c36100a508263d482090fd5011602980450c520b3c144817f07e5011602280c30026332a104c8090fca1d1422585ba83c308f43fb417790020a7c4a4404580a605dc167804500260a8c3ae82b10f3a1ce43cd87a302a20f2c20f8471176505de029836101eb004c61040538026014c0bb80f503c208241b582be8413004c0bb805301ea23bc0f0c62f06d60ac461081df8546064e250879681eb05dc2a180f502ef014c0bb8217071209c20bbc01302ee064c34182630459064e009805702ef18bc341824a82db07843bc84a50f8501ce317820880a701cc0298389041a09c2039c2bb0326004c0398a210f1a17440da82b5040a020c2648355091101ce00980c3188205dc66540538722014c03940a5856232da029c38700a609c202ec7c5094a1dea029c05308aa060c05280b30b46114a029c0530b7e0a1c657405383be148c029842b08121114524816d050e0f7c304845680a7148c22a8287014a01143c682b500a60d6402e42d785ae0f5c1e5869285af1f6c1e78694857f08b46b6829f094620ca15dc0f50a8509ee3d8829f120d09de1ae893484e318bc4cd42638d460a7c24f883284c30f1449f4259878a2482125cb79093e127442c41eb83d6204a121c2e10fee1f941e287d4842f148425a848b1b9a085a11ec29f127d08b6317880f09321dea10bcb1d08a908561e2897e841b12d4149848904f6192c60941ef8fd61fdc3f2841f03dd082614f895483df1fac3ea87450f5216543d841eb893e1dea0f2ca3508e6203a02bc0571092127444141e1893e12743b741df802606d63178cca804f004c6658c550027009c00984e5004d06b626b89bc834f07ec6a341a3977606260fa838a82f7317c651408b86920dc421d4027804e0e2404540279b5a009a0bac0c9010b126c04240c99406279c064841f1425021651b89f112e22734517895702ea0e6404241758ed225c45c0895718c62822064c0c90aed009e013884f0a8505b6291842b0891004e27580128117022c0098dad109e009c0afc4eb11dd057638b86028267279c4e28c6f142503264b482d712910296247848909922c72045c4e5004e36b442788ee810b09fc2bc8aac80eb112c1cc859080cf0afc3e5849080bb09ec28e4057894a127c4cf40279b5a213c01340538a320ddc2444027804e13b427a8012805310341a4837107fd009e02b8389131a04cc03a818902f6057c02b815d019213dc01380c700520b244d280b90346351c0bd83f30e16014c0f48341075a0d141258337060d014e0ef8c1d0752014a014c15d004e031c03a817b02be032427b802900ae00f4033839103d20b7c3858341075a0d14253805d0b3e128c25086790d4d019e03a8c790149009e0ae807509ee009c0148057007a13ec045839107de018427f8b4d0b8a16340b6808500cd05b60b080e385ee2c0a045c17b011630342d186b08117077c6b2805386860dd42708488804f015c03a817b02ea0324014815d007a13ec0b6817b090613540db839100a63594030802701162ee4071829682db077c6b2816d0685068e205818b04ba12dc219405387220fbc2ea8343114e090c3c640298186015c0648029035a068c25b85e10bca014c0f441a389161224100834f052900a606481a302ba02ec064807502f6015c2458b1d17720a5c0148aea81930574064805682db0dd4453408b96622a645a08b4d011605b41098262834701641954175981a168c453407580ea04ce1c48056819306a430140758346057414485091752057c02b8133019202e403a8175034e00740da41a7914e15641d6834103cd05d60d28b8b114e156424583ad0682078203ac0b9184a2ea431483f3034a05d40ff82ed0a9d017603a8a6f0cea128c02e4075909601d2099c15d184a068c5d48a210266015c2458a650bc1068e02b838902be2ea402b815d184a0a2428480bf018602cc0d181a7003a06940dacb95036a12220d3cba902ba309406181a683c313840f541a78266069c24541b589c2078a0d3c4e1191104ce5c58bb91b4204cc14b41a394160d4c1a8801f034a05d40ff82ed052e00a42f281e0831717d400f415f89e2057602b862f002603ee1ca8dbd0e2e177a06ccda10a69015e02b80d902f603ec1e1890281b303d45d480d902be06940ae81e282bf03ec1e180570512142438583ac81b303d402b8ba901b1015e07a84f500ad0576104817480af211407d80f500ae13dc0ae4085810a10420aec15d09360f5202bc0f500ae0b245d4818909e2057c0d6405781ea03ec02b84f709f60aec321405780ae0a1c311863a80af03d40c580fb09ee069c43781a50346015c30041a78352368c0f241a380b20e4c13b81e0831713c407a41338052078206cc63b01b20fcc0d2817503fe04cc0f140fb81f6030c159821682bf18ec0af89bd06e6342a0b3c37d1a15)) (q (ReplayFast.packedGroup 6 0x13dc0d181230a0a13d408f84ff0b8a16340c58261085e068c15f82c305ae2d4459a8c77037a1eb20c5c25d06a6062c31a83e7185e282a091c143059e17fc27b80c3017613ec0138013007a032409181e48193050c00980c309ee068c27d8027017600f422784ff0b9616ac25082b101921eec3e383b90f6d05e60d28178828706bc0a1838909f612841924143828606be0d78391041106a60d4826503d109ee15582b10f1508260d78387041106be27b827b035e0e24156427b835e00f413d80bd057509ee01e81af09f604a44ea83cb09fe172c2d5827b035e236c15641af8ad606bc138803d09fe126c14e41af80b211fc46d820882eb030c0ba41938a661254161819282eb1254158817483270ac43e84189856206220bbc4fb00c200f40bb84ff0b8a16341f78a570dca05840c98c7705aa0a5c0d7823f0e25064e20e819305af0b0c38342d38942090a0f2c1a309fe12542e285c30b9616345c185ab057e0b0c20184a7137a07944d542c3978a371c15887d8857f1acc15887d680a70ac402942bb83be13ec4ea812919f20e6461c84fe855b13ec151c4a10459087e20b886706260d2c10f83648287126c0a1429d8556237446486f111710a1e2c6857119b109ee138849b05562374143874e84e30aac31b420985560822125c1f7191d059e0b38488847b009c2f94115881e045412e41df85c20ab431b409583be025423d823d00260e245bc423d812a11ec0ef84fb0712329a04ac4fb012a08f4013889f0712077a11ec4fb1366004c64f409585460254317844f049609840098c55047a030c27d829d05622d140268c7684c30b24138423d8496004c1c8823c84970a8c0ef809509f609844fd827b19d610845da83cb1836092a15acbb305e631da13dc4fb04c227ec15a8cec84c313ec24d8391194d03160888986812b0254062801304790316130809583be18bc06280951ad209ec6e84095854613ec0ef8013071a27ec15a8ced0c5e0e342868094856b13ec1e884ff0b9616ac3a4828782a210f2062c2a3050e004c25180c4853b0ac447942878546128c30c427f96b2118c593427b869a135c41b838e812b0d3460d8371012909de15183f884e301a46a3426395721f3204fc2b3013d090e15982b10d1d077e158824303bd098627d889e84970aac151888a848713ec00984a102a908de14e866e840f128c1034235859608d2116c6f31619083624d8822841312843a642078942206a0bac7e115721f42071c17501c5080e16984b083f30aac6af41ef855606720f2c9b907721d6a0d1c2b105c101d60d1807483c30dcc604419d833a143c41241a3893e1274415419d893a127c40d41978ee212943da4193881a29220c4c4fb004e004c3eb83c70fcd05de27d8027002634ea0bac4a109461dba071c777094a1ef2062c2b10ed9027e1588696804f13c4013407d903e18aa033c0e31699009e2778026807f0b5c34e87e5079a1fda013c175007e009c0d182e5071500fe0138067007e12f4062406780ce01f4317809e82eb01f4317806711d5031629082c90a16180c1728b8507f6304203ec06702ee00cc01382c900262b64160848b09821f2a033c06702ee063c013803f0592191a033c0270592019c00980c500fa332a062c013004e0b240338c5500fb02cc2f140678582146c245403f807e004c01382c9051205d4033807d0c5e062203ec027018a004c0ce8c310f960bf2033c07d02ea004c01382c9007e0a243268015018a01fc0c98bb1103a13b45ca8066832700540278013032e14f428b881c831302ec6654175807e02dc0ba85ae80fb009c1648dc5007d01a6009852e807f009c1648d47007e062403e80270592351c0c985e900d1064e009852f004d01f62e8803f89da00fa034c2c900d100fe03e803f0186064c39881b58722106a0c9c07d007e009c1648d4703f618bc0fc80bf0166007c0c9809f813e1aa20c9c31113f900fe03e8027007e030c0da841b032506d61c8803e83270b24319403f80fa009c01f805682ef2ea4013403f8592351c05f80b30c5e080c0098ba9007e152c592407d804e0b240098d4700fa05dc013801317520b246a38171006601a425a8489172e00fa03ec02700260b246a3807d02ef07ec0da407d804e004c5d482c91a8e00cc592817100d209d40c9803f0bc602b416187cb0912018c03e85cd14b6315402e417585a20bfa0acc1e51455011615881de804f011405d8026808b13bc02240c98e86128439d40859076122a03ac831094a244a022c4ed008901ce24f849b0eed014e3fe84a10f810116042804500a618bc0ba852102b201cc490892d120e24fc3aa826100ea374413b40758c5e0d84468407380a6011404281750a4205640bb862f00ea3744039820d092a032203ac62f00260d8403a8cc112dd05de3178013101e07bc6e884970f890566317801302b2081c0f0807306c212540bb41e18c5e203c40487a90f621d143f5844d04fe044427185790ebd0216029822d0e62102c16789a50a42307c0428045062e004c0f082091a3a01ca104c7b104122002116c045010a014c18b817a8327004c5c68288810b18bc022c053059e004c02280850e9605d41b58361032609ec468807584fe01d46104215842a262203ac29f10121f943ea824300ea1f120c9c05302ea0214022836b06c20b3c3a580130546) (q (ReplayFast.packedGroup 6 0x17440ce40c98556022a062c08b09ee002c68f803d0556230c060c3cb08460ad2045c4eb0016022c509886d08a60c6c2528988811713dc27884eb0116310422983090636030406280c7894a2682062c45306120c6c06084a512ee25fc10a85988183221442f8857078a1662045c07f0712057a040c827093e23da03fc07f09d6114c18d805680ff13ac2a14067855632c2032c2b119ed018660c8826807f108c21a8c6919a500a60b7811e801713ac014810909ee13d4033819309d6009c04080290016032401f80c3033e11cc3a08a1702ea272201fc06709d6009c0408029034600fc063819e807f068c3f287f70192113c081803f00ca12540ac400b80ce064c167828902fe13ac01380810052002c05d85ff018601fc0c4849500c101fe0cf84950942018408f807f088226844bf897702ea262203fc42f018201fc3ac89a1130a25dc4c480c512bd01fe4338c79166a06f45a84061947e272c4f781751435002e0338193059e0a240bf84eb004e0204014812307de01840cf800b00fe12840d3407f80fe009c0458140801700a404084eb00ce009c0cf806107de0b3c144817f031a1b942fc800b189a0b145b68c81105d002e01484eb0102019c013819f00c20fbc22784950942069c00586f70dfe27bc51f89991435002e2758067004e0204014811f00160a5c21780c117be2cbc2e681c314f5048e040806703260b3c14484eb0052031c0d2802702461fdc40b87450fca1254032880e834b009c01f8123892a12840d381230349069e15786f4834711cc0d1418b83161dea0c9c4f709d6019c0c980290186009c251886d110a217c0ba8856834b0abc39741a3855e1cb20cfc7f7102e1f540ba87e4832713ac04080290326128c3bd41938946062e15786b6807f19dc3fb8817007e1f9430287b0831317dc0d3406789d602040338189071a0a8a0bdc4a50459040e3a284730ecd032640b84731475019e27884eb0206062c04080290326032427b8613189a30bc087811705aa019a064c4f7005213ac081808109b2064c094817b0192176c2d580bd1196108c0a184348327020427584d90052040c0c58751032613dc09488cb0c2601960fd8c2f00ca0b542ee85c0818b0b6421088650189064e01484eb010204a408184f711421d4446580c90bae167424a84a10ace00ec4568a5911a9040e2788103010213ac3094103834613ac04084d9031600a40818c4d185e043c08b82d51a6e260427b8d66820713dc04084eb09b204a40c480291ace0a9c3d8819304fa0b642eb855f0ba61c4408781ed04322024225819f07320e743ea81030fd5068e04084eb031604a40d18613005202042758d0109b213dc61782d503f6359c2e080650bb9068e04084eb0c26020427584d90252128411684f7005202042758d011ace0a9c3d881930bae16742b38a590fd5062e27580290316147a0c9c9f30f61062e04084eb0052128c60c4189805213ac6d984eb010200a424d8cfa82f713ac0408a2c82ef0f143eb41758b1e0bcc4cc4161908a32cc31d414f88421f9a088c11111a904be0978228828310bc0608b72810313ac0098081028212841c483248283020400980290936050209fc26b03d1020604084eb005204261c8838705e902062b5808081c7181c698408189d613dc040814f09ea004c24d8029089e23dc50e89cd146e27c409f844b073204240b08a4102f61144071897104fa16c42b7828482c3108c2c7845105e60a1c5214109805204220a7c4eb09360204009802909ea28dc27b844b0052273450e88f7089e04fc4f883990a8a162c2d889710a8605ec0718c2f0af629020a1c8df194222ea09bc20b026d04262278542808f293c5438ae715ee011c57f410388161972040c08100b2040c0d486028207236c01484eb05e9038e1718c2e8103038c1f180590632306c04084f50ba9002e6258077196618d400540e38052113c0af40c991f2237c46589f31141019e47c88cb13022352029c843086a1b1a014c0530286004c01482b30562128c344405389ee050c029802900ce032424d84a300260ac41c68778819302ec27d8027002600a401e81a309fe172c2d584a305621df43b9877507721cda033c0c30285014e01480530026113c15880e280a700a415582068053014c1c3802880a7014c014838700ce00f40a184f7002605d2033c02909ea0e440a180b3059e0a2427d80270bfe0b1c01483e902fe004c01e81030b460d0c06481090f02019a081c3831a1503260a182cf051205fc27b80c90312004c08f84fb004e17fc163802907d202ec22783430d56040c130829705aa126c2508983041a25f417d8756819300a40a182cf051205fc3904029828600a4167828902fe13ec0138013007a05dc0a780c700fe032427b84fb00c2022c0c9414f82ee050c014803d0192062c27b816109f601841f78495029e2c0a0c5c4fb004e0b3c6b18c1e82ef050c167828902fe13ec0bb807f0192151c0d6823c82ef00a40a182cf051205fc00980c9024613d427b8176824705fc10f83f2819300a4029c14300260b4a014c1430052030c05d84fb004e004c01e85ff09ee03240f28dd109ba14aa014c143018602ec27d8027002600f42ff84f700a600a40f240538246050c009844f092a014a091c143059e17fc27d80270166030c05d828902fe00cc009803d089e) (ReplayFast.packedGroup 6 0x15fc317880f0036205c22384af0b460c145a9800716a900be077817910761e440b38bbb009a012c0028b430bfa01ec59d809904262a5401780710ba2302a025c0ef02f220ec3c881671776013407280eb1ab202ec0c88b09013a29cc0118bf5047e006414482cf04462f0409e8c848047008c59d816b168635240b9804a813b1e4407781791076059c5dd804d013a352460a809981321dea04ec23f013a09e4139417982f21e440bd8005047e0a241678d2082f720ec07781790f22059c5dd817b031607240e98191004a29f20c8c0e50f2203bc0c884551841064605d8b11012a256a0c5c83b01de1e440b38bbb01ca29ac5a1802512b602ec22a8095184105ee41d80ef02f21e440b38bbb03a22d0c158895a82f306040bc817a8303139c5db417b82f606040e781c9169906060128b0f03a62c520bdca6b03a629f20bcc1d1039a075c5a680051629059e1758be3175103be27280ee82bf139407e4159895612a440240cf87e22e5a066c0cf019a00cc5d4414387a6034a0a0c637028504f66128ba9023502960058ced0026029200fc65b003d04ee14c8782826707d4114411580163082076c69700160a843d040dd8ffe1fbc3ee80dd0e0634c43fe84a718621ebc2ba800b0f4103762ed85ab0fba1fbc07680dd0e8503b62ed85ab0846054421c40dd8fde1f742118435079a0f1434b80bd0f99036e265824d16fa202a06bc01301c901060208198818f002c6b740b187920f1436340af851e08ba053c3f1085d02460b383fe811b0ec41db8ada811306442cd40638322060400f4047801635a201bc00b0f21000e0058002806b00dc2988d0703020452001c3951a2a114c22a836d000603b401a804702e2035a028c78505321e6a023c3310c920cec1b680630b46011c20085050e49011e05786030782373429284f8806b05bc30583bb0431002659583b31569000e0e5836d08a6018c1fe8455061210740768331067a0cec6208391072a180c1b885e101ae09140ff8c91040213a427b85a3016230140b183bf014e0ebc09d80031052194c06d80090ca6036c32f83d1018d000e01a813300062d8c5a48a7715a606ec09e40038266011c00180dd0aa22eac2c4853b00a229c453a87c90121014604680508007291c5658ab30112000a099c1bf026607540e38b18826729a40e08a5c81db14840768c13096a072c26f40ed99ca03b207ec00b01df009c3c840ed86ae35c41bc8c1081bf037c07580e580160e7a06fc0eb0b5a03bc00580eb013a039406f8ac081cb03ac00580ef01fa158c56640df87b6039a068c00b012902c605880b78066037a058c0b10a522a3c07240b18162186c30140b1950a05c407684530a9600dc62080e51b2214142838b97022a02dc058823b01a104a60058d728213002c429410380161872076c0151b3503960b8820518f2372c6cd40df82e2066c0098b24819303241c489568193174424d8948818b2adc69840b9812635ca01ac03501d901064788040809b01343d9406780ce1dcc12d87e2816b005c1208bba8117149c209406784be0952006c019001a066a005c4f7001501962728026801713d4005406180c214cc4e783a280c3269c4e389b50e0e02d2005c0610026002c1b084eb00ce022c032803d0cb202e4059824308a60c2406284a50c8503161d380c480cb022c030800b00ce13ac1b080130cb202cc0c58065094a069a062c2b1032d022e2e8800a80cf11540054065894a1f12005c4eb00ce0184013806500260e44005808b056228cc4f389c502ea284a045c7dd0fde200c0ba87cc80cf0184061806680cb018427580670026002c40380c30116019415880c1870e0392032c02700c9022e3ee826310010196158806480cf004c00584eb013e2004157872680cb284c5128a330266279c517887d0b150186033839109ee13d4032808b09d628b462080c50192040c03085eb01be114c18485450b162e0c69f8129018213c426c84230a2612b416a8c9d063e0a5a081c9d51b19032667c8c22818b04a40ef89611b19019e045806509d6019c229806509d60c6c24e822c818309ec6ca406780ce1c62045c06500161c6c04540b587962ed2045c4eb00ca002c387407f874a1d82032c4f700ca0e440308ce1016a00f4275800b011601fc060800b09d6050205ac065072202d46708060816b002c275814100ca13ac00580611426279c2c080b5018a040c62340b584da05e400584eb1426279c2118389017a0a0405a89910eca0e54501850902a2125c27e8553145607ec4b4406580c2338400584eb0b5213ac032800b01ca127434240c58c020f144e24065870e019406480bd001613ac27a80c50212050627888e88213002c045807f0b5235e42eb85d90b8e040c01e827109fd040e2c6813281930194275800b11b6022c03f80c9007a09c445a8399190503263b28cbb138903162fd8a24811718344f3407f9afe284a032c06119c2002c275858080c301841c8806503de0e1c030406580fe0e44030c4eb0116018403280c50191018604584eb00c201fc062c38902f5022e06480c5011615ac0fc40c589e20312064c1030116002c307849f179d031627b80c5011600f40648109119a0f2c62084ff117a1714091c399023f163466d83a08213022c06280c9007a310413884ff0b86172c5c185ab18ae174430a41038192)))) (q (q (ReplayFast.packedGroup 6 0x1b1c01e86d10b82175c2c68bd50d820f8404785b70d9d026601e86d109d60b6c35d4097807a13a4368408f9882126c36440879b3e1152017c3e9005d01f6005815480e70a7c02f40618a4a00da02fc00b1132017c4a4800b06c220cc25280c91229017e00580c9001632f202ec02f00162f2c02e804f005e220202ec04f005e004c02e829f0d290176150804f805e002c027805d1796223c15780130f3d0176027805f00ba018400582a9055e01cc251881880e7002c00984a30ed9017602e8013055e03b2030c027009e002c030807d009e12841c4807280fb01f4211804f079a017c0058153055221cc16a82d9093619c444b8db9120901f6013804f09ca002c15482af1136004c3d5407380160aa4157888700261e5a036c4e9004d018615482af09d2222c009879a80bf009c272804f00163104154805f1112226c0ba84e91115017e02782af09ca002c00987990f5605d4585405d80160aa4448404f804e013c1f0800b009e16dc373849b18821b82027c00b005e1b7c36c803d0dd2139427486eb0db6013c37084a109361b5c1c486e6809f108c1cc83c5086a047c2d3404b867a1332024c4e50d3d00f627d8026805f2e7c013c0d70211008e27d80218016329a00ac109173e042400586bb09ca1b4c27486c30b6e0f0c29286c7108635341b385d70cf6157c2ce804f17221af43508b7f03e207b401d8cb3091e0494362400f8936031c0108015001e13ec249849b004e0b3c011803d051202ec2ff80b3017e05fc01789c11572278a017c03d002a126c1c381890c021bf40304023802630b2010c4fb09360a2c07a828b1ab9005624f849b179e126c24f801300e6002c152882c801f126c0078013013d003e24d8db6800f0074008819a80030004003800501de008c0268b23002a29cc0108101009603dc5a1802f001d0086077800100460134003801514e6001457c80f9001e02ec346856300f1005607780010046013400380050b66133c57c807901be1a3405d800f800e0014077800100460134591800f14e616cc267801500f22b3439c868d0166046c5718c850a9a087459d400f800e0014077800100460134591800f1686012c389400f81de0004011804d000e0014129800f029604046138079159a2b8c39c8bef05f22eac2be853b0aaa0084095400f8092001c00280ef0002008c0268b2305062be402e800f09f63154584810d18563212007c02301de00040268007050600145918af900ba2a54010853b0ae6003c03c82b6801f30ac00784e9180d017611080971622083c0b481468097023c1198101184e2b346078ae2802b001c00a402f81760b4407287931931008e0038005004616cc0178b23038a2d82017c00505e62ba40e28b028047001401181c5038629f2011ca6103ae2cc2007c00701de2c244ad8c848003001c5dd8ba9170a00cc05680010ec6196456c40018592001c00280ef001e2d0c58d828d0472008c3d5871305ba16cc0808b3914d62b140798001010e16d45494023800e00143df80158b661c4a007c007001e028c389400f800e2e1416480ef001e0bc438985b302022ce40b186ef14e62b342a4814916be110c222400f800e00141788b22800f001407789ff05d6001c5d48015001e20bc0e981c51635003e00380ef05d600bc05982c9001e008c40a804b002e124c02f88108097091c127848b09262042011c0ef136616dc40b400f800e03bc175802f01760b2404c800f004608d40c4807c8047003c04c80ef05d6001c164806d005e02ec0b08d46801f026407782eb000e0b240368017049e00bc05d8d470166030c4ff8ba9002a00cc245818f028618bc5f28d6b00ba139c007804b0045026600380ef05d600bc5d480b30cb20b2403682c5021e02ec2db8b09184202541c881270fed01b60778c5c80bf178c034404b82b22faa017c0ef13fe0bac0038ba9002a00cc1648d45000a173407280b90ac606843df868d0b6e139c34d869f17d21a642558b3305222b7200ac2c90a7e02d2003c0370b6e005407781f3006e017c003802f05de09042738023095600b63c582990f45001e01b800700be0014025802c80bf03bc6a284e717d1012e15380ef03e6012c2558037053e139c449404b999a355a016cb33037200b2017cccd0f1d00b658b802d04822dba016cb33037a2d3a00ac5b3000d003e2458baf002a30a2003c0ef05d60014003824704821efc007802f006e00b402f81950b0a012a02fc2cb045204d402f85ed0a4e2e22017c005000e09043df877f005e00da016c033005a089c04c400f81de003c00c806d01d603840d0809d019501b601b812d0dba00bc00380ef00da00da096c005000e09043df80ef006e1a2c017806d80da140a04ec2eb059a04b4214406d8a0e149c214812d0bd900be2748cbe80472d3c17b8b04800f03bc1774005800a001c2738230800f00140c08179107603bc003802f05062eec0268b111a9209e43b682a10e26008c2d98a72805f001c002818102f220ec0178d4900961c04281402f82f203bc026806d005d0266108804a80db001c002818102f220ec54e85e70096003c108806d00f601c627381b280971dac14c876c805f001427381b0800f00142738b8c800b05e441d80ef0f2203940b38bbb01d6013402585fd02de2e340028025049a116c5a18a7316c6023c017818d0916) (ReplayFast.packedGroup 6 0x338400984e500c6141c08f84530ad213a4188809509d6139c437860b1b4607a402c801581e6005204ac5070a0a164c68884eb008d022e04a809909d2029405980a5117e002c446812b0116233c62088b1017e03d402e40bf87d60262045c08b018a022c0528132811702fc052808b0026126c469401783f6179c00b824f0915022e24d808b017f029405f803f0542034205fc14d0131029614c800b0132029405f849b0279029614c8099001624c405285d1093a243205fc1090259029649880631265026605f8095812a02640a680c88133029424d8098812b004c06080948133031c00980988193004c01f804f054200f2063c5d1018e0294009849d007e1ee2052c0130149031e060801300c60252062c013007e04d2060c00b002600fc6c240a5807e02c204cc03f0fd1025601f87ea80df0b241628225045609bc098838900dd022e01f80b4811307dc6d182288103108404c407583f6049a02fc2670495015e1b08060801f139427880210a46015c007805f012a019404480c6801f008403a8065001e0e440ce400f80ea0084007838d09ca01942e888a8801f008403a84ef09ca01942e8838d001e008a03ac2ab00af01d422a815f09ca008404080750722061c02b40818ba201d603a802109ca030203ac3910041017e20a8b8e8043139404080a50102008402f849d00ca0392010c08109e2008202fc08109e201d4010c62f09ca019402f802080eb0204277800f00ca139427680750102022c2e2858d09e218bc062845306121984070408b99c6040a040c0810116139427880c88117057c27284f101022454045849d12ad022e27284f1122a12844a48ce100be266a040c29909ca01940458023010222da062c0770a32312a040c15f19c2139404580650101022e272808b09ca01940af88c7013b09b429a407589ca01d427784e500ca0504278823680eb13bc032814109e2027414c8074813b13942778065028213c4663408f807e03ba021c3b103b5010602080fb01e2010a031c4530a4a0cec2814061828a00da018c00b19c21154018807b03ea023c030801b0bd5018607b82cb00c60b0421481130712341a018c03101ee13cc03080f70596005a018c45519c20b2c0188a450582320427a883a806300c4273808999c200da018c2cb006217ac08986cd058900c622985d101ee022400589ff0062023c177408988a60c4462085d1010e11541658d3f011218840628ca880c3018404e40f781ee180a090cbad0bd503ee090801301f62312090c03f0fbd03ee0058299125103c6090827e818b0b2c0da8c5a8117019402f800b0c5e350401d407584b224b202fc0fb02bd011e6a28432807f0a7c153803f0562017a01fc04f00160fb42db8047007e01d406284e9125501d6023800b007e0fb42db80750ba2251c04580f0818b002c061891f00ca25640ba893c80eb013c03a804700160fb42db89470942244a03ac04f007e002c1b083ed0b6e01d2023c03f00161274023849b121e127c1b0882a808f1744023800b007e013c273849b128612ac061891d09d2249c062893901161c8a023c49d007e019400589170ba2126c4a5403f854e06dc0058109002a011c44c84e707da057c44985b71136225c24d8891188213a41f58889111601741e2803e808f06dc0234143830615fa09ec14d126504d6005879c8267002c446412d8016195a07bc52101ed04ae095806509ca02fa095c12d0256235a096c00b00261fb414f89368257002c6ba412981421502093c2cd08323074647409981323112092c4d700ed048e1c8805c823f1024677411b823204a2059c1090029011602284fb0942039424d8389004101160098045093602ca022c00b00260e240224111817a009a087c05d00ca1fe2084c2a101d6013a06bc0c701ae239a080c111114103e62b6802281bb037440140f784ce2fea079c299009d034600a8013009303bc01ec101007a034429285470091034607b80f30d2d012607b869701a2040407c869109d21a4c275868d00920e4416d86950cee2fc2068c0d10d39040605a80f709361a5a07cc10101f21a72080c05301ee1a5c2db849b016903e607b80d10d2d00f601e869c81ef009c5cf8c410d22009c34a84e90d2613941cc83c50d3e047c62340f389421a3a05ac0b1016a1e3a058c00b0f4e03cc00587a70166204c05887f509ca205427487e301ea030c3e940f585b6163a079c2a10d3503be005877e81db002c13b40e580160a6a070c00b19d5037e00581f281af002c65c40cb80163562011c02311ed02fe005825681730bcc0b240b580163332058c0b50d360a8405840b587d6204c059c00b16f102c600587a6813f24ec16d8a18813b086c0f084de813316345e2405d8132017446e849b11b2114c18d849d114901762db83ed00b9026600589fa812f025c005879f05321e1a04bc00b053e0a9c447408f8596099c099407380420a0c0098073102501b602c802680a70f841f18026802b005401e84e50da100560298015011e1b3a00ac01500a71b4c04f8097173e014a00ac6d3002a027c35f8c410d922e7c03680990139014e36086c70d8602c41cc805301661b2405a8c49074102d618583890d7d02ce3618123188d027e01e86d080a7014c6d885d10d91014e36086c30162143436386bf00a6169c2c68bd50a8a336c364409d8d86)) (q (ReplayFast.packedGroup 6 0x4c01f81090092030c01c8031009e04e40018013006200fc08480490186013c148803900ca0e942f684330b7a0ecc3f3814d09ce008c26880fb09562ca2027c79b0f3e0f143cc404d802600fc08480bb0091010e3cf803b8f3631b43d5403980160194009804d00060b540328013170a2eec16480ad107600ec1f6802107b60f840668037009e00c403280a7007100ee5d482d5177605c45c280ad0b5e000c16a8ba9177605c40098bc300d216dc41d8b85006213a4174803b015e00fc03280130f4a125406e403b80060b545c284e905d2139c5d48bbb02e2004c5e185b7107600c4032804300f200fc01180dd08de019400980fb013e0f341e2804901861f3a01cc5bd007e00ba00bc093002d00c65cf8002805f0194009802f029e1f6a017c0130506107c212810e8043041401c400f89ce000e001800f007e00ec0398031005e1284010403b807e00ec2528020807700fc01d805a801f0e240398003893e015c00784d500a6000a02bc49b005e127402b80030026085c0434057893600bc67080ca804f0c240134053802600fc05240458f120a643d04021804201f201dc0130075010e02187a3129a11f44a14043808611dc2398946808702d423787a0807b10040454037822e022a01ac40f011500060098000802f019400b401582120052018c06300ad00160058004804f0f140714023802602c200ec2cb1ae5005e1648d728007008c001806d09461294021400380060254250806080070e3400e8085006a000c02e80310016023c63385d70abe005c04880a9004d00d601a806f01f1000e0118037000600d201bc06f00470114011400380a600740428003005e128c250806d012a19b402f8075013200dc02e80910702022c018803d0222022201ec41900d602041cd8c9b007a055c6794003803a02140298c4107221744229808900ba025418484a500da056c19081ed01220b6403b8003011501de63985d70abe163415c8661011e13dc6504027811602ac0228023004e00d4037c499092a01b4030c061005d009e048806f03da009c245406f81220b640228023057a15e42ee85130842048a022c49d0936010e04a85d1005d009e2538511004d00f61fa85a10bb61992018c41d0842312c04540278016023a010c01300ed0026010802700122b52013c45d011900860218ad507662daa004c0090766117c5b4401d803a002c01084ed0a4205741f240218722180c04184bf05ca13bc608842d0042139413480fc80430e4401084bf05ca139412881fd0502009a00ec4e5006200d401e801d0526036425a848906a20a4c0ff8294803b00f40188035096a0e2427782930912011400e8b94808b0e441028bb9133a304a01ec031006a027407e40318062019424c803b801e01b2018c0fd19c200ea00bc017071200c4090803c8063005c018403d807a00ba00bc04505960194037818f005e002c00b84950069021e01f8076808b01140fd803506c200ea022c1fb006300d4018803b892a00ba01ac00b010e00fc14c8045002600ea007c00f006902ae007810080e7003c03940a5801e07aa04cc00f11c5025600788ac8123003c450408f801e2262044c00f1175021e0078954810b003c47c4077801e1f12036c00f104d016e007877a80a7003c3a84045801e203a01bc1251721003e02284fb005e174400784a500b600dc029405b808a13ec01784550306156c0134037808a13ec01b802e80ab0ffc04540538016349201ec4a100f9000e1f88003040500d60058d3c805f045400980d6805300fc1fb8048803f014c5ed400f89f601f400980ec8007022c0178453063a003c229831d062200f401a85070a0a021c22a801f091612240b8854b0052000c2c98c790a5601b4648824500b601540ca405b80b6109c524406d8916115458e803799c20d8401b4029803e122c12382ed08a6115400f848b02e2152c283811a803f007c00585c8803f114c188803d0a0e141404384550052000c24781710b26007c505402988a60c4401a8507010e00a40be8ce10b2621bc6d1824d00ab01b40f4402980aa115401480350a0e114c188831d0a562a4401b805b810e11540c185570afe1b94654405588a60c4401a85070a0a024424382c1006e155c06a403d869a01dc659824918960df428a838f1a1500be0458507010e114c22a8311001600bc0be8ce10ad20154276805b08da122c0d5803d1639016e67084670966061435685f080ab0ccc232846b0916141c27681e918f200f608c8054805f002c045803d1b9200ba02ac4290b2500f602d8084805f174400584f30c9211b426184c5005e00f401a802700aa17c201ec78114b60ed43b08c07197e0684024402f805e13b4324852b006b139c27280630a0a02441a880990a0e047c0528035011e11540148453062217442728063010e09d40448a5b028600f2047c5d100c617ac04783ed0ec202aa044cbff10e100d604c85d100c600d469f803f02d900d61a88453062213a42e8809909ca141c08f808708aa156404a80b300f631ec219857f006a02240ca40b386a21394031886f0c4e023e1b0808e814b13a41ba809908aa00a4229831109ca018c283811f010e03ac052833f18f601ec105863509d6202c07382ef008205c42c9804d807e0132052c4e901d6141c08f84eb01ce1404075834703410266084808702fa) (q (ReplayFast.packedGroup 5 0xa40078003005e01640518007000a00241bf843300aa0dd41ad83428013101c1b885df00a9001e05e801f00fd0016001800f0052006400280590002001c1ba833106de17543b0801b002210fc0694007803200bc01480a70016000c0078031000e01641a1801d080e303462980e900122f84395401d800a001c02c8343019e028c1bf8363000600bc00780231a16132c2838587027e07640154007805e00a400580230a0e0014003800f05822df466780590135001e17589ff1a8a11844e9801d025e058a002c00b005200bc003800505d627fc6a2846103ba058a002c0070046141c0058031001e000c00282c116fa02dc0f1863d0251001e00b800b001e000c017813701b62f5a002c017001600640148031001e000c0178001006618f4050879508660014004832f00b2001c0f340058002041c00280e8806700d40008031002e00cc0cd816f17ad00d664480168063002c001800f0052114c67085d1080e1904025400985d60104334811d00122cb2001c5b7000500be272800280532ebc001402587da000a011c5030005008601f800b00a100662748002801b00fc005800c802f000400a40138002037a006c13b0f31001600c800d0b2d0006005800309d2000c01f803100ca004c00289ff1a8a005c2db8001016a0e5c00f85d10936008a00bc00300ca001417582c9175200c402389ff007e00e400983c307da00840248029002e31ec2c1802f004a19dc150803a804b00d401b803c80471f743e683c50fdd00166038003007e004c0848049008600140018013007e042402480431076008c01c803100ca0f0c026807b17a208fc05d816315f62bbc552810d01fe0ecc0128c1500cd0136001801300e1008e0018031018600fc01c8013029601341e1810d004a02ec0a6802308aa014c24d87ee809b000c009800587da0012021c003002600fc08480490072010c02b8003009a010c009803f0212012406180390062019402780bb029a139c01180530fe21fe425580b90b722b4a02bc3ed1599013602b804300722a94009803f02120124061803100ca02ec08583a50bda0004219804f159e01340bb87e6809b000c0328423029a139c01184d1009a03ea02bc003008600e45528013007e0424024803100ca1e7c3fc80bb074a17b40a684e7004613443f8804d89562af2021c0430006004c01f81090092030c01c803100ca013414880bb029a139c01180530fe21fe425580b90b722ca2029c01300a6015c2c7861e80af054439e405380ca004c0a88746809b00fc3cd879f0f56163c3cc40438062004c01f803900ca01340218003009a004c01f810900920fb403c404d809a) (ReplayFast.packedGroup 2 0xc00080250029000e0058003000200140078011007e001c05a84ab001a126c004400d800200640028021000e3104014800d012e009c2294011807e00b2004c03f0089001e002802f002500160058019000a00046d48014800b005c01185050032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19498 : (runProg 6 (evenMask 217) (s19498,get4 s19498 0) p19498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s19498 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5181,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1064,Z5825,Z1064,Z1064⟩,(R (R Z2344 u105 105) u125 125),Z4150⟩,⟨⟨(R u71 Z329 71),Z5309,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z6906,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2684,Z4745⟩,⟨⟨(R u74 Z573 74),Z5425,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u65 Z1689 65),(R Z7472 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u123 Z3103 123),Z4865⟩,⟨⟨Z897,Z5728,Z897,Z897⟩,(R u104 Z2059 104),Z3620,Z5077⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5852,Z1114,Z1114⟩,Z2404,Z4294⟩,⟨⟨(R u71 Z368 71),Z5338,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7190,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u62 (R u54 Z2789 54) 62),Z4768⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5471,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1757,Z7598,Z1757,Z1757⟩,(R u126 Z3292 126),Z4889⟩,⟨⟨Z940,Z5752,Z940,Z940⟩,(R (R Z2157 u46 46) u58 58),Z3739,Z5096⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5262,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z5872,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u104 Z2489 104),Z4550⟩,⟨⟨(R u74 Z481 74),Z5383,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7239,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2862,Z4789⟩,⟨⟨(R u7 Z716 7),Z5493,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z7683 u116 116),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3385,Z4914⟩,⟨⟨Z977,Z5775,Z977,Z977⟩,(R Z2237 u105 105),Z3854,Z5144⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5284,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,Z6814,Z1201,Z1201⟩,Z2623,Z4654⟩,⟨⟨(R Z540 u79 79),Z5403,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1590,(R Z7305 u116 116),Z1590,Z1590⟩,(R u57 Z2947 57),Z4807⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5550,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1957,(R Z7792 u116 116),Z1957,Z1957⟩,Z3500,Z5042⟩,⟨⟨(R Z1017 u92 92),Z5802,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u100 Z2282 100),Z3982,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5185,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u69 69),Z5835,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u126 Z2377 126),Z4186⟩,⟨⟨(R u7 Z336 7),Z5317,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z6942,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),Z4751⟩,⟨⟨(R u74 Z583 74),Z5454,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1712,(R Z7488 u116 116),Z1712,Z1712⟩,(R u126 Z3209 126),Z4870⟩,⟨⟨Z904,Z5736,Z904,Z904⟩,(R u104 (R u100 Z2068 100) 104),Z3651,Z5082⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5208,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1126 u118 118),Z5857,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2429,Z4306⟩,⟨⟨(R u1 Z398 1),Z5369,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7195,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2827,Z4774⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5476,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1792 100),Z7604,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u126 Z3304 126),Z4893⟩,⟨⟨Z948,Z5756,Z948,Z948⟩,(R u74 Z2175 74),Z3760,Z5100⟩⟩,⟨⟨⟨Z141,Z5266,Z141,Z141⟩,⟨(R u71 Z1171 71),Z6760,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2503,Z4570⟩,⟨⟨(R u74 Z486 74),Z5387,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u126 Z1533 126),Z7257,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2866,Z4793⟩,⟨⟨(R u7 Z723 7),Z5497,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,Z7704,Z1902,Z1902⟩,Z3422,Z4937⟩,⟨⟨(R u28 Z981 28),Z5781,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2246,Z3861,Z5148⟩⟩,⟨⟨⟨Z287,Z5294,Z287,Z287⟩,⟨Z1215,Z6830,Z1215,Z1215⟩,Z2658,Z4690⟩,⟨⟨(R Z545 u79 79),Z5407,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7419,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u123 (R u121 Z3047 121) 123),Z4811⟩,⟨⟨(R u1 Z814 1),Z5575,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z7828 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3519,Z5054⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5806,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u100 Z2286 100),Z4018,Z5166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5189,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5840,Z1077,Z1077⟩,(R u126 Z2386 126),Z4226⟩,⟨⟨(R u7 Z342 7),Z5321,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1349 28),Z6978,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2771 u113 113) u125 125),Z4758⟩,⟨⟨Z609,Z5460,Z609,Z609⟩,⟨(R u100 Z1741 100),Z7535,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4876⟩,⟨⟨Z909,Z5741,Z909,Z909⟩,(R u104 (R u100 Z2073 100) 104),Z3713,Z5086⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5219,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5861,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2451 u79 79),Z4342⟩,⟨⟨(R u74 Z467 74),Z5374,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7201,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2848,Z4778⟩,⟨⟨(R u74 Z683 74),Z5482,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7628 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z3328,Z4900⟩,⟨⟨Z967,Z5761,Z967,Z967⟩,Z2194,Z3823,Z5113⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5271,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1177,Z6789,Z1177,Z1177⟩,(R u54 Z2579 54),Z4594⟩,⟨⟨(R u74 Z490 74),Z5393,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u126 Z1545 126),(R Z7263 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2876,Z4797⟩,⟨⟨(R u32 Z774 32),Z5502,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1911,(R Z7730 u116 116),Z1911,Z1911⟩,Z3430,Z4950⟩,⟨⟨(R u28 Z987 28),Z5791,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2254,Z3875,Z5153⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5298,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1227,Z6849,Z1227,Z1227⟩,Z2668,Z4718⟩,⟨⟨Z553,Z5412,Z553,Z553⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7440,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u123 (R u121 Z3057 121) 123),Z4853⟩,⟨⟨(R u65 Z843 65),Z5584,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7837,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3564,Z5063⟩,⟨⟨Z1032,Z5814,Z1032,Z1032⟩,Z2295,Z4046,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5193,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5846,Z1088,Z1088⟩,(R u126 Z2394 126),Z4270⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5325,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7032 u116 116),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u62 (R u54 Z2781 54) 62),Z4763⟩,⟨⟨Z644,Z5464,Z644,Z644⟩,⟨(R u100 Z1749 100),Z7579,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u123 Z3254 123),Z4885⟩,⟨⟨Z914,Z5747,Z914,Z914⟩,(R u57 Z2086 57),Z3722,Z5092⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5258,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5867,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z4366⟩,⟨⟨(R u74 Z476 74),Z5379,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7224,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2855,Z4783⟩,⟨⟨Z702,Z5488,Z702,Z702⟩,⟨(R u100 Z1853 100),Z7639,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3352,Z4906⟩,⟨⟨(R u28 Z972 28),Z5770,(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z2210 u59 59),Z3835,Z5140⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5277,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1195,(R Z6804 u116 116),Z1195,Z1195⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4614⟩,⟨⟨Z503,Z5397,Z503,Z503⟩,⟨(R u32 Z1557 32),Z7287,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2913,Z4803⟩,⟨⟨Z797,Z5507,Z797,Z797⟩,⟨(R Z1923 u69 69),(R Z7780 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3458,Z5010⟩,⟨⟨Z997,Z5796,Z997,Z997⟩,(R u100 Z2270 100),Z3883,Z5157⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5302,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1233 u96 96),Z6868,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2675,Z4734⟩,⟨⟨(R u28 Z563 28),Z5417,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7457,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u123 Z3069 123),Z4861⟩,⟨⟨Z891,Z5717,Z891,Z891⟩,(R u71 Z2019 71),Z3596,Z5070⟩,⟨⟨Z1054,Z5818,Z1054,Z1054⟩,(R (R Z2320 u46 46) u61 61),Z4114,Z5177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5182,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,Z5826,Z1067,Z1067⟩,(R Z2345 u125 125),Z4154⟩,⟨⟨(R u71 Z332 71),Z5310,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z6916,Z1288,Z1288⟩,Z2719,Z4747⟩,⟨⟨(R u74 Z574 74),Z5426,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u65 Z1692 65),(R Z7484 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),Z4866⟩,⟨⟨Z899,Z5729,Z899,Z899⟩,(R u104 (R u100 Z2061 100) 104),Z3642,Z5078⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5204,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,Z5854,Z1116,Z1116⟩,Z2407,Z4298⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5364,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7191,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u62 (R u54 Z2790 54) 62),Z4769⟩,⟨⟨Z652,Z5472,Z652,Z652⟩,⟨Z1763,Z7601,Z1763,Z1763⟩,(R u126 Z3293 126),Z4890⟩,⟨⟨Z944,Z5753,Z944,Z944⟩,(R (R (R Z2159 u10 10) u46 46) u58 58),Z3756,Z5097⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5263,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z6716,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2490,Z4554⟩,⟨⟨(R u74 Z482 74),Z5384,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R Z1496 u89 89) u125 125),Z7241,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2863,Z4790⟩,⟨⟨(R u7 Z719 7),Z5494,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7701,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z3386,Z4915⟩,⟨⟨(R u28 Z978 28),Z5776,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2242,Z3858,Z5145⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5286,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,Z6815,Z1205,Z1205⟩,Z2632,Z4666⟩,⟨⟨(R Z541 u79 79),Z5404,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1592,Z7366,Z1592,Z1592⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z4808⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5558,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u104 Z1963 104),Z7793,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3503,Z5044⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5803,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2283 100),Z3986,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5186,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u69 69),Z5836,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u126 Z2380 126),Z4190⟩,⟨⟨(R u7 Z337 7),Z5318,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z6943,Z1341,Z1341⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),Z4752⟩,⟨⟨(R u74 Z585 74),Z5455,(R u74 Z585 74),(R u74 Z585 74)⟩,⟨Z1729,(R Z7499 u116 116),Z1729,Z1729⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4873⟩,⟨⟨Z905,Z5738,Z905,Z905⟩,(R u104 (R u100 Z2069 100) 104),Z3707,Z5083⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),Z5858,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2430,Z4310⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5370,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7198,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2830,Z4775⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5478,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R u100 Z1793 100),Z7614,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z3315 u96 96),Z4895⟩,⟨⟨Z950,Z5757,Z950,Z950⟩,(R u74 Z2177 74),Z3762,Z5101⟩⟩,⟨⟨⟨Z162,Z5267,Z162,Z162⟩,⟨(R u71 Z1172 71),Z6761,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2509 57),Z4574⟩,⟨⟨(R u74 Z487 74),Z5388,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u126 Z1535 126),Z7258,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2872,Z4794⟩,⟨⟨Z758,Z5498,Z758,Z758⟩,⟨Z1903,Z7727,Z1903,Z1903⟩,Z3425,Z4946⟩,⟨⟨Z982,Z5784,Z982,Z982⟩,Z2248,Z3863,Z5150⟩⟩,⟨⟨⟨Z293,Z5295,Z293,Z293⟩,⟨Z1220,Z6835,Z1220,Z1220⟩,(R u123 Z2659 123),Z4702⟩,⟨⟨Z546,Z5408,Z546,Z546⟩,⟨(R (R Z1602 u79 79) u96 96),Z7420,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u123 (R u121 Z3048 121) 123),Z4812⟩,⟨⟨(R u1 Z817 1),Z5576,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),Z7829,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3525,Z5057⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5809,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2287,Z4022,Z5170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5190,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5841,Z1079,Z1079⟩,(R u126 Z2388 126),Z4246⟩,⟨⟨(R u71 Z361 71),Z5322,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z6988,Z1358,Z1358⟩,(R u62 (R u54 Z2774 54) 62),Z4759⟩,⟨⟨Z631,Z5461,Z631,Z631⟩,⟨Z1743,(R Z7537 u116 116),Z1743,Z1743⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4882⟩,⟨⟨Z910,Z5742,Z910,Z910⟩,(R u104 (R u100 Z2074 100) 104),Z3715,Z5087⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5220,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1135 7),Z5862,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2452 u79 79),Z4350⟩,⟨⟨(R u74 Z469 74),Z5375,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7218,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2852,Z4779⟩,⟨⟨(R u74 Z685 74),Z5485,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u100 Z1848 100),Z7629,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3337,Z4901⟩,⟨⟨Z968,Z5766,Z968,Z968⟩,Z2196,Z3824,Z5114⟩⟩,⟨⟨⟨Z184,Z5273,Z184,Z184⟩,⟨Z1182,Z6790,Z1182,Z1182⟩,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z4598⟩,⟨⟨(R u74 Z491 74),Z5394,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u126 Z1546 126),Z7264,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2877,Z4798⟩,⟨⟨(R u32 Z777 32),Z5503,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1914,Z7772,Z1914,Z1914⟩,Z3451,Z4960⟩,⟨⟨(R u28 Z988 28),Z5793,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2255,Z3880,Z5154⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5299,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1229 u96 96),Z6852,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2670,Z4722⟩,⟨⟨(R u28 Z554 28),Z5413,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7441,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u123 (R u121 Z3058 121) 123),Z4856⟩,⟨⟨(R u65 Z849 65),Z5586,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7849 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3585,Z5064⟩,⟨⟨Z1046,Z5815,Z1046,Z1046⟩,(R (R Z2316 u46 46) u61 61),Z4062,Z5174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5197,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5848,Z1103,Z1103⟩,Z2396,Z4278⟩,⟨⟨(R u71 Z365 71),Z5326,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1397 28),Z7173,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u62 (R u54 Z2783 54) 62),Z4765⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5466,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1750 100),Z7584,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u123 Z3255 123),Z4886⟩,⟨⟨Z915,Z5748,Z915,Z915⟩,(R u57 Z2089 57),Z3733,Z5093⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5259,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),Z5868,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2479 u40 40) u64 64),Z4414⟩,⟨⟨(R u74 Z478 74),Z5380,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7225 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2858,Z4784⟩,⟨⟨(R u7 Z707 7),Z5489,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z7656,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z3355,Z4910⟩,⟨⟨Z973,Z5771,Z973,Z973⟩,(R Z2212 u59 59),Z3837,Z5141⟩⟩,⟨⟨⟨Z188,Z5279,Z188,Z188⟩,⟨(R u32 Z1197 32),Z6807,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2613,Z4618⟩,⟨⟨Z514,Z5399,Z514,Z514⟩,⟨(R u32 Z1560 32),(R Z7288 u116 116),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u104 Z2914 104),Z4804⟩,⟨⟨Z799,Z5508,Z799,Z799⟩,⟨(R u104 Z1951 104),Z7781,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3489,Z5017⟩,⟨⟨Z999,Z5797,Z999,Z999⟩,(R u100 Z2276 100),Z3885,Z5158⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5304,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1234 u96 96),Z6878,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2677,Z4735⟩,⟨⟨Z564,Z5421,Z564,Z564⟩,⟨Z1659,Z7458,Z1659,Z1659⟩,Z3071,Z4862⟩,⟨⟨Z892,Z5718,Z892,Z892⟩,(R u71 Z2022 71),Z3613,Z5071⟩,⟨⟨Z1058,Z5820,Z1058,Z1058⟩,Z2325,Z4118,Z5178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5183,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u69 69),Z5827,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R (R Z2346 u105 105) u125 125),Z4162⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5312,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),Z6920,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,Z2735,Z4748⟩,⟨⟨(R u74 Z576 74),Z5428,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u65 Z1698 65),Z7485,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3202 126),Z4868⟩,⟨⟨Z901,Z5730,Z901,Z901⟩,(R u104 (R u100 Z2062 100) 104),Z3645,Z5079⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5205,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u118 118),Z5855,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2413,Z4299⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5366,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u28 Z1403 28),Z7193,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u62 (R u54 Z2792 54) 62),Z4770⟩,⟨⟨Z654,Z5474,Z654,Z654⟩,⟨(R Z1788 u36 36),Z7602,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 Z3301 126),Z4891⟩,⟨⟨Z945,Z5754,Z945,Z945⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3758,Z5098⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5264,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z6749,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u104 Z2495 104),Z4562⟩,⟨⟨(R u74 Z483 74),Z5385,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7244,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2864,Z4791⟩,⟨⟨(R u7 Z720 7),Z5495,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,Z7702,Z1871,Z1871⟩,Z3388,Z4919⟩,⟨⟨(R u28 Z979 28),Z5777,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2243,Z3859,Z5146⟩⟩,⟨⟨⟨Z247,Z5288,Z247,Z247⟩,⟨Z1209,(R Z6816 u116 116),Z1209,Z1209⟩,(R u123 Z2656 123),Z4670⟩,⟨⟨Z543,Z5405,Z543,Z543⟩,⟨Z1594,Z7392,Z1594,Z1594⟩,(R u123 (R u121 Z3045 121) 123),Z4809⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5571,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1975 u118 118),(R Z7796 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3505,Z5045⟩,⟨⟨(R Z1019 u116 116),Z5804,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2284,Z3990,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5187,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u69 69),Z5837,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u126 Z2382 126),Z4214⟩,⟨⟨(R u7 Z339 7),Z5319,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),(R Z6944 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2769 u118 118) u125 125),Z4753⟩,⟨⟨(R Z597 u92 92),Z5456,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1739 100),Z7508,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z3211,Z4874⟩,⟨⟨Z907,Z5739,Z907,Z907⟩,(R u104 Z2070 104),Z3708,Z5084⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5216,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1128 u118 118),Z5859,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2449 u79 79),Z4330⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5371,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u28 Z1409 28),Z7199,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2836,Z4776⟩,⟨⟨(R u74 Z679 74),Z5479,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u100 Z1794 100),Z7615,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z3318,Z4896⟩,⟨⟨Z964,Z5758,Z964,Z964⟩,(R (R Z2183 u105 105) u122 122),Z3763,Z5105⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5268,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1174 71),(R Z6762 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2518 57),Z4582⟩,⟨⟨(R u74 Z488 74),Z5389,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u126 Z1536 126),Z7261,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2873,Z4795⟩,⟨⟨(R u32 Z768 32),Z5500,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1905,(R Z7728 u116 116),Z1905,Z1905⟩,Z3427,Z4948⟩,⟨⟨(R u28 Z984 28),Z5786,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2249,Z3866,Z5151⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5296,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1221,(R Z6837 u116 116),Z1221,Z1221⟩,(R (R Z2662 u113 113) u116 116),Z4706⟩,⟨⟨Z551,Z5409,Z551,Z551⟩,⟨(R (R Z1603 u79 79) u96 96),Z7425,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u123 (R u121 Z3055 121) 123),Z4820⟩,⟨⟨(R u1 Z823 1),Z5580,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7830 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3546,Z5058⟩,⟨⟨Z1023,Z5810,Z1023,Z1023⟩,(R u100 Z2288 100),Z4026,Z5171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5191,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z5842,Z1082,Z1082⟩,(R u126 Z2390 126),Z4250⟩,⟨⟨(R u71 Z362 71),Z5323,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u123 Z1387 123),Z7005,(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R u62 (R u54 Z2777 54) 62),Z4761⟩,⟨⟨Z632,Z5462,Z632,Z632⟩,⟨Z1744,(R Z7562 u116 116),Z1744,Z1744⟩,Z3245,Z4883⟩,⟨⟨Z911,Z5744,Z911,Z911⟩,(R u104 (R u100 Z2075 100) 104),Z3716,Z5088⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5221,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1141 7),Z5864,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z4354⟩,⟨⟨(R u74 Z470 74),Z5376,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u28 Z1414 28),Z7220,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2853,Z4781⟩,⟨⟨(R u74 Z689 74),Z5486,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7630 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3341,Z4903⟩,⟨⟨Z969,Z5768,Z969,Z969⟩,Z2198,Z3825,Z5138⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5274,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u32 Z1193 32),(R Z6791 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z4602⟩,⟨⟨(R u74 Z492 74),Z5395,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1553,(R Z7276 u116 116),Z1553,Z1553⟩,Z2878,Z4799⟩,⟨⟨(R u32 Z778 32),Z5504,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1919 u69 69),Z7778,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3452,Z4964⟩,⟨⟨Z989,Z5794,Z989,Z989⟩,Z2258,Z3881,Z5155⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5300,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1230 u96 96),(R Z6854 u116 116),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2671,Z4730⟩,⟨⟨Z555,Z5414,Z555,Z555⟩,⟨(R u32 Z1614 32),(R Z7442 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u123 (R u121 Z3059 121) 123),Z4857⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5711,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z2016 71),Z7850,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3591,Z5066⟩,⟨⟨Z1051,Z5816,Z1051,Z1051⟩,(R (R Z2318 u46 46) u61 61),Z4082,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5199,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5850,Z1105,Z1105⟩,Z2401,Z4286⟩,⟨⟨(R u71 Z366 71),Z5334,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1398 28),Z7179,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u62 (R u54 Z2786 54) 62),Z4766⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5467,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1752 100),(R Z7586 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z3261 u125 125),Z4887⟩,⟨⟨Z926,Z5749,Z926,Z926⟩,(R u57 Z2095 57),Z3735,Z5094⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5260,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z5869,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z4514⟩,⟨⟨(R u74 Z479 74),Z5381,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7226,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2859,Z4785⟩,⟨⟨(R u7 Z710 7),Z5491,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7658 u116 116),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z3357,Z4911⟩,⟨⟨(R u28 Z975 28),Z5772,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u123 Z2232 123),Z3840,Z5142⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5282,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1198,Z6809,Z1198,Z1198⟩,Z2619,Z4634⟩,⟨⟨Z515,Z5400,Z515,Z515⟩,⟨(R u32 Z1563 32),Z7289,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u104 Z2924 104),Z4805⟩,⟨⟨Z802,Z5539,Z802,Z802⟩,⟨(R u104 Z1952 104),Z7783,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3495,Z5036⟩,⟨⟨Z1002,Z5799,Z1002,Z1002⟩,(R u100 Z2277 100),Z3886,Z5159⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5307,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z6879 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2679,Z4740⟩,⟨⟨(R u28 Z565 28),Z5422,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1663 1),(R Z7459 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u28 Z3091 28),Z4863⟩,⟨⟨Z894,Z5722,Z894,Z894⟩,(R u71 Z2023 71),Z3615,Z5072⟩,⟨⟨Z1060,Z5821,Z1060,Z1060⟩,Z2336,Z4126,Z5179⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5184,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u69 69),Z5831,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R Z2347 u105 105) u125 125),Z4182⟩,⟨⟨(R u7 Z335 7),Z5316,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u74 Z1331 74),Z6937,(R u74 Z1331 74),(R u74 Z1331 74)⟩,Z2761,Z4749⟩,⟨⟨Z577,Z5429,Z577,Z577⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7486 u116 116),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u126 Z3203 126),Z4869⟩,⟨⟨Z903,Z5734,Z903,Z903⟩,(R u104 (R u100 Z2067 100) 104),Z3649,Z5081⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5206,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),Z5856,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2428,Z4302⟩,⟨⟨Z387,Z5367,Z387,Z387⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7194,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2825,Z4773⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5475,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1790 u36 36),(R Z7603 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 Z3302 126),Z4892⟩,⟨⟨Z947,Z5755,Z947,Z947⟩,(R (R (R Z2162 u10 10) u46 46) u58 58),Z3759,Z5099⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5265,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z6755,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u104 Z2500 104),Z4566⟩,⟨⟨(R u74 Z485 74),Z5386,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z7246 u116 116),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2865,Z4792⟩,⟨⟨(R u7 Z722 7),Z5496,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R Z7703 u116 116),Z1879,Z1879⟩,Z3390,Z4920⟩,⟨⟨Z980,Z5778,Z980,Z980⟩,Z2245,Z3860,Z5147⟩⟩,⟨⟨⟨Z267,Z5291,Z267,Z267⟩,⟨Z1212,Z6817,Z1212,Z1212⟩,(R u123 Z2657 123),Z4686⟩,⟨⟨(R Z544 u79 79),Z5406,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1597,Z7414,Z1597,Z1597⟩,(R u123 (R u121 Z3046 121) 123),Z4810⟩,⟨⟨Z811,Z5574,Z811,Z811⟩,⟨Z1977,Z7827,Z1977,Z1977⟩,Z3506,Z5049⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5805,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u100 Z2285 100),Z4014,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5838,Z1076,Z1076⟩,(R u126 Z2384 126),Z4218⟩,⟨⟨(R u7 Z340 7),Z5320,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),Z6955,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),Z4757⟩,⟨⟨Z599,Z5458,Z599,Z599⟩,⟨(R u100 Z1740 100),Z7518,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4875⟩,⟨⟨Z908,Z5740,Z908,Z908⟩,(R u104 Z2072 104),Z3710,Z5085⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5218,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,Z5860,Z1129,Z1129⟩,(R Z2450 u79 79),Z4334⟩,⟨⟨(R u65 Z424 65),Z5373,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z7200 u116 116),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2839,Z4777⟩,⟨⟨Z680,Z5480,Z680,Z680⟩,⟨Z1817,Z7627,Z1817,Z1817⟩,Z3326,Z4899⟩,⟨⟨Z966,Z5759,Z966,Z966⟩,Z2189,Z3764,Z5109⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5270,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1175 71),Z6784,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2560,Z4586⟩,⟨⟨(R u74 Z489 74),Z5391,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u126 Z1544 126),Z7262,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2875,Z4796⟩,⟨⟨(R u32 Z770 32),Z5501,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1909,Z7729,Z1909,Z1909⟩,Z3428,Z4949⟩,⟨⟨(R u28 Z985 28),Z5790,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2252,Z3868,Z5152⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5297,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1224,Z6838,Z1224,Z1224⟩,Z2667,Z4714⟩,⟨⟨(R u28 Z552 28),Z5410,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7435,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u123 (R u121 Z3056 121) 123),Z4825⟩,⟨⟨(R u65 Z840 65),Z5582,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7831,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3563,Z5062⟩,⟨⟨Z1025,Z5812,Z1025,Z1025⟩,Z2291,Z4042,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5192,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 Z1086 54),Z5845,(R u54 Z1086 54),(R u54 Z1086 54)⟩,(R u126 Z2391 126),Z4254⟩,⟨⟨(R u71 Z363 71),Z5324,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z7007 u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u62 (R u54 Z2780 54) 62),Z4762⟩,⟨⟨Z635,Z5463,Z635,Z635⟩,⟨Z1746,Z7563,Z1746,Z1746⟩,Z3246,Z4884⟩,⟨⟨Z913,Z5745,Z913,Z913⟩,(R u104 Z2080 104),Z3719,Z5091⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5234,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5866,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2477 u46 46) u64 64),Z4362⟩,⟨⟨(R u74 Z472 74),Z5378,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u28 Z1418 28),Z7223,(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2854,Z4782⟩,⟨⟨(R u74 Z691 74),Z5487,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7631,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3351,Z4904⟩,⟨⟨Z970,Z5769,Z970,Z970⟩,Z2207,Z3833,Z5139⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5275,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1194,Z6793,Z1194,Z1194⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z4606⟩,⟨⟨Z493,Z5396,Z493,Z493⟩,⟨(R u32 Z1554 32),Z7277,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u104 Z2912 104),Z4802⟩,⟨⟨Z795,Z5506,Z795,Z795⟩,⟨(R Z1920 u69 69),Z7779,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3454,Z5009⟩,⟨⟨(R u28 Z990 28),Z5795,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2261,Z3882,Z5156⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5301,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u96 96),Z6855,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2673,Z4733⟩,⟨⟨(R u28 Z556 28),Z5415,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7454,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u123 (R u121 Z3060 121) 123),Z4859⟩,⟨⟨Z885,Z5715,Z885,Z885⟩,⟨(R u71 Z2018 71),(R Z7852 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3595,Z5067⟩,⟨⟨Z1053,Z5817,Z1053,Z1053⟩,(R (R Z2319 u46 46) u61 61),Z4086,Z5176⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5202,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1108,Z5851,Z1108,Z1108⟩,Z2402,Z4290⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5336,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7187,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u62 (R u54 Z2787 54) 62),Z4767⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5470,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1754 100),Z7587,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z3291 126),Z4888⟩,⟨⟨Z938,Z5750,Z938,Z938⟩,Z2136,Z3737,Z5095⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5261,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z5871,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u104 Z2488 104),Z4546⟩,⟨⟨(R u74 Z480 74),Z5382,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1487,Z7229,Z1487,Z1487⟩,Z2860,Z4788⟩,⟨⟨(R u7 Z713 7),Z5492,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1859 100),Z7682,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3384,Z4912⟩,⟨⟨Z976,Z5774,Z976,Z976⟩,(R u123 Z2234 123),Z3841,Z5143⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5283,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u32 Z1200 32),Z6811,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2620,Z4650⟩,⟨⟨Z522,Z5401,Z522,Z522⟩,⟨Z1566,Z7298,Z1566,Z1566⟩,(R (R Z2926 u116 116) u118 118),Z4806⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5540,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u104 Z1954 104),Z7791,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3498,Z5038⟩,⟨⟨Z1008,Z5800,Z1008,Z1008⟩,(R u100 Z2279 100),Z3978,Z5160⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5308,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z6902,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2681,Z4742⟩,⟨⟨(R u28 Z566 28),Z5424,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1672 1),Z7460,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),Z4864⟩,⟨⟨Z895,Z5723,Z895,Z895⟩,(R u104 (R u100 Z2057 100) 104),Z3619,Z5073⟩,⟨⟨Z1062,Z5824,Z1062,Z1062⟩,(R (R Z2342 u105 105) u125 125),Z4130,Z5180⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19498 ok19498)
