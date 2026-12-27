import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s31138 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359091) (lf 7453376422963449479230) (lf 155653)) (node (lf 1008894837821505680) (lf 136347495432232) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630151028807) (lf 1103496267982045206) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 7305604288900155785236) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 109960827576454) (lf 116553870114827) (lf 109960827576454) (lf 109960827576454)) (node (lf 129204361732267) (lf 8412724198492798189612) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 5534653800828964536328) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994799) (lf 6493992586751244533782) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027071633) (lf 1008923973335646294) (lf 14027071633) (lf 14027071633)) (node (lf 35737416572945) (lf 1053952271081603136) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322158224) (lf 7453223270889304653832) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326221) (lf 936833390794637338) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 963856087936139292) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 981901274516242516) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 190221619118106) (lf 7453160222693544607756) (lf 190221619118106) (lf 190221619118106)) (node (lf 3309887) (lf 936838888352776228) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 963856087935844363) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 116555749425192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1103492970386636836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 6272631656766815633428) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112709673787525) (lf 1116994971498381370) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068262641749675245580) (lf 123151745286196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 6272559592575707807752) (lf 130306155323533) (lf 130306155323533)) (node (lf 679987) (lf 7674638250666331865110) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1053967664244621323) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 981902372551442496) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 765686709349597192) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 7231916398394055458848) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 9150539909450900865052) (lf 18143888236557) (lf 18143888236557)) (node (lf 11806208975238511067168) (lf 9150612004428334268512) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101304989) (lf 6789122472035066576908) (lf 15101304989) (lf 15101304989)) (node (lf 3244363) (lf 7453340380972290916390) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 112155286634507) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 94562295382060) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 1103492970789290026) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545429098570) (lf 7674638249566820237332) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 9060614208) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 1026943867054456884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 6789077433839769534472) (lf 14027448523) (lf 14027448523)) (node (lf 16712106168) (lf 1071939182068957206) (lf 16712106168) (lf 16712106168))) (node (node (lf 116558702747780) (lf 918820090991149084) (lf 116558702747780) (lf 116558702747780)) (node (lf 104465954128038) (lf 1117015860944044096) (lf 104465954128038) (lf 104465954128038)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326247) (lf 7674755349754201849888) (lf 3326247) (lf 3326247))) (node (node (lf 720662262378037388) (lf 954857684640038952) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150531) (lf 1103489669972656136) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510288977) (lf 7453277316283856453644) (lf 6510288977) (lf 6510288977)) (node (lf 3359063) (lf 882798991359115306) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 188423) (lf 188423)) (node (lf 31339370061861) (lf 1026915279751872556) (lf 31339370061861) (lf 31339370061861)) (node (lf 120410282221763) (lf 1103492972131467326) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 1071938082557329428) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 9150485882748046737466) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 6125039683181291503624) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227907) (lf 7453232287984164061210) (lf 3227907) (lf 3227907))) (node (node (lf 5972877321) (lf 900805692213329948) (lf 5972877321) (lf 5972877321)) (node (lf 34638576050203) (lf 981894677446475848) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401673) (lf 6051198665889813790732) (lf 5973401673) (lf 5973401673)) (node (lf 3244337) (lf 6789194542823244169252) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 102258876825640) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 1103464382010146836) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 6051207677487115059220) (lf 15369789603) (lf 15369789603)) (node (lf 3359079) (lf 891809489148756016) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155659) (lf 3375481) (lf 936853182003937342) (lf 155659)) (node (lf 2617548835) (lf 1026930672914726952) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1103483074513403936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 6051252713483388846100) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 352267) (lf 123151745187851) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 1026915280557473836) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510062301387) (lf 6272523563778688778248) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 738672808166719510) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1117010364392734806) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491159056) (lf 963882476215304256) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107603027) (lf 6494001586253917896712) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7010501426313609642016) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 1053928081825726492) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 1026937270790029396) (lf 12819325087) (lf 12819325087)) (node (lf 14832853195) (lf 6125012663782550487052) (lf 14832853195) (lf 14832853195)) (node (lf 3178821) (lf 6789194543922755797030) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 85769423388683) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 1117010363385823272) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 1103475378334548006) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071983720075411622) (lf 7674584206371291693076) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479093893) (lf 116553870213131) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 136347495432244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8117504253868195217548) (lf 7231790284410349322248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007219) (lf 7453340372176197894166) (lf 2007219) (lf 2007219))) (node (node (lf 5704491029) (lf 126452897808486) (lf 5704491029) (lf 5704491029)) (node (lf 11363446580124630417428) (lf 1053959967663112256) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531270608053633044) (lf 7453277314084833198088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375389) (lf 792721501253402656) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 981870488190664732) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 1117015860944175200) (lf 5033746499) (lf 5033746499)) (node (lf 8265136760400524181660) (lf 7674566187574735667212) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3490125) (lf 7674737338654227218470) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 123151745089547) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794660253702) (lf 1008900880973856812) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912455598217) (lf 1103490772168654896) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407546245347) (lf 7453340371076686266388) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433739) (lf 136347495432203) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1117018059967332404) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7453160220494521352200) (lf 13893198023) (lf 13893198023)) (node (lf 16376496348) (lf 6789122479731647971354) (lf 16376496348) (lf 16376496348))) (node (node (lf 10671546515) (lf 85769423487004) (lf 10671546515) (lf 10671546515)) (node (lf 104465551376534) (lf 1117019159478976576) (lf 104465551376534) (lf 104465551376534)) (node (lf 14430134423) (lf 7453376393276635529224) (lf 14430134423) (lf 14430134423)) (node (lf 3195179) (lf 1071944679627096096) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489035404) (lf 1026915279751708712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 134699301928968) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 7305793435686459179020) (lf 15101305041) (lf 15101305041)) (node (lf 3440987) (lf 909820589123387434) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 963864887586111532) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145828) (lf 7822320301741961707564) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 129207314768067) (lf 1103496271069052996) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676941) (lf 6051252714582900473878) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 1026932871938015243) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 963872582355566650) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 7231844327605877866504) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 7010528444612839030810) (lf 3482023) (lf 3482023))) (node (node (lf 5972959253) (lf 1035913683047710748) (lf 5972959253) (lf 5972959253)) (node (lf 105015911276715) (lf 1026930673720262728) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 6789068428839538032652) (lf 6510288981) (lf 6510288981)) (node (lf 3375413) (lf 7674638258362913259556) (lf 3375413) (lf 3375413))) (node (node (lf 1564831) (lf 1053944574500093992) (lf 1564831) (lf 1564831)) (node (lf 117111747289221) (lf 1103483073708097556) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 6789077440436839301140) (lf 15772442819) (lf 15772442819)) (node (lf 3441003) (lf 7453340390867895566392) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 936856480538820676) (lf 548899)) (node (lf 11476967587) (lf 1026932871938015272) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 134700912541728) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 6789122476433113088020) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1400971) (lf 136347495333899) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 1116987273641852972) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886871749) (lf 7453115184498247565320) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856716849) (lf 7674593214670058078230) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 119854284357643) (lf 12013707411) (lf 12013707411)) (node (lf 11879694480) (lf 963886874261880896) (lf 11879694480) (lf 11879694480)) (node (lf 14295916739) (lf 7453232278088559411208) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 6494001599448057430048) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 9150485866255372320796) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564847) (lf 9150593984532266614870) (lf 1564847) (lf 1564847)) (node (lf 14698504347) (lf 7305604284502109274124) (lf 14698504347) (lf 14698504347)) (node (lf 3211591) (lf 792724799788285990) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 9060122664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 123152819290152) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 1103490771497566246) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711983305) (lf 7453232284685629177876) (lf 16711983305) (lf 16711983305))) (node (node (lf 7526974222789667537028) (lf 119852807749643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 981896874993221684) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 666607517547266056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 134155586912434) (lf 7674728322658879438870) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 46732801187861) (lf 136347495825415) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416606375) (lf 1026940568519524416) (lf 12416606375) (lf 12416606375)) (node (lf 117112149942421) (lf 7231952413996934955016) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 7453340377673756033056) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682651) (lf 9150593952646429409308) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 1117021358502314090) (lf 15235326147) (lf 15235326147)) (node (lf 1843407) (lf 7674584201973245181964) (lf 1843407) (lf 1843407)) (node (lf 3293521) (lf 936839987864404006) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000375941) (lf 126453166161960) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 8412553061706957799468) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1103512762401538096) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 882786896731209748) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 963880280480464968) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 918836583665762362) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 5903651732698609958920) (lf 16040714439) (lf 16040714439)) (node (lf 991329) (lf 7453205266386399789082) (lf 991329) (lf 991329))) (node (node (lf 2214780949) (lf 7822194192156302082076) (lf 2214780949) (lf 2214780949)) (node (lf 3825639465) (lf 918844282663174216) (lf 3825639465) (lf 3825639465)) (node (lf 53332287348821) (lf 909801897425715208) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375405) (lf 7305658340891777351716) (lf 3375405) (lf 3375405))) (node (node (lf 2080595991) (lf 4295393320) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 1103472078054785036) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709823778976) (lf 7674737324360576057356) (lf 123709823778976) (lf 123709823778976)) (node (lf 3318163) (lf 7453313364872084783152) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751602697) (lf 94565516541963) (lf 2751602697) (lf 2751602697)) (node (lf 32438747504683) (lf 8486421102795223040044) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058123378647646346) (lf 134703462678598) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 7231844335302459260950) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 1116994970223247418) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 720650713075810312) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 8781415875692177211418) (lf 3211529) (lf 3211529))) (node (node (lf 3825475593) (lf 7527109337371195686940) (lf 3825475593) (lf 3825475593)) (node (lf 104466155454634) (lf 954875278705459276) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769417) (lf 7453151215494289850380) (lf 66526963769417) (lf 66526963769417)) (node (lf 3506485) (lf 8781478931584518651940) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 116553870213160) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 1103469879702585366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 195719848542276) (lf 7674521155976508391444) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162479) (lf 7453376419664914595896) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 9060024331) (lf 1071967769371279434) (lf 1204357)) (node (lf 12013854883) (lf 1008922871206674472) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 1103483074781839396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007335) (lf 7453205263087864905748) (lf 15504007335) (lf 15504007335))) (node (node (lf 80999653353768227677749252) (lf 918836587893719098) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 112155286831156) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 5682263782215928414216) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 765694405930991638) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1053965465221333003) (lf 14161207443) (lf 14161207443)) (node (lf 1532083) (lf 1035944469373550656) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 7231889363602151653384) (lf 14430134419) (lf 14430134419)) (node (lf 3408153) (lf 7674593220167616217120) (lf 3408153) (lf 3408153))) (node (node (lf 8043618171440365453450) (lf 8043735265026314502172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 1026940569324912730) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853197) (lf 8781343810401557757964) (lf 14832853197) (lf 14832853197)) (node (lf 3342663) (lf 7453313359374526644262) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 9328656424) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 126451354222632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 1103512761730449446) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16644882632) (lf 7453250299084138692628) (lf 16644882632) (lf 16644882632))) (node (node (lf 647215) (lf 125351036977163) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 116555749425204) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 6051207670890045292552) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 7674755344256643710998) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 774704900767809564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416508055) (lf 1026943867054456896) (lf 12416508055) (lf 12416508055)) (node (lf 1098995421161226388) (lf 828737104132898824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211559) (lf 882793493800976416) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 837764092583575592) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1103472077786349576) (lf 14161633475) (lf 14161633475)) (node (lf 1761487) (lf 7674593209172499939340) (lf 1761487) (lf 1761487)) (node (lf 3424597) (lf 828755795830571050) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 9329049640) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 954857684640202796) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 1103496270263746616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690250) (lf 909808494495481876) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7600842271574581133446) (lf 1053952271081603083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1008908577555349562) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434573) (lf 7305604282303086018568) (lf 62127843434573) (lf 62127843434573)) (node (lf 794689) (lf 7453223280784909303834) (lf 794689) (lf 794689))) (node (node (lf 2214780937) (lf 8486276978811053899804) (lf 2214780937) (lf 2214780937)) (node (lf 8120705081) (lf 9150539933640156676168) (lf 8120705081) (lf 8120705081)) (node (lf 53332287348809) (lf 1071931485487562760) (lf 53332287348809) (lf 53332287348809)) (node (lf 3506477) (lf 7231889378995314442276) (lf 3506477) (lf 3506477))) (node (node (lf 10805829783) (lf 123151745187880) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 1103486371706159116) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 8781559983183671934988) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 7453367408067613327408) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79174032212100) (lf 4295393291) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 954857686519414828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 134704133767248) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143666798638) (lf 720658409657204758) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805715081) (lf 1026937272333533268) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 981894675969933376) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322191048) (lf 6493992579054663139336) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3178765) (lf 7453340374375221149722) (lf 3178765) (lf 3178765))) (node (node (lf 10330573028833030733832) (lf 837755300114546716) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 855786745484361882) (lf 8634103159368411021388) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 103972048137830297584173128) (lf 6051207673089068548108) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3522875) (lf 882795692824231972) (lf 3522875) (lf 3522875))) (node (node (lf 123705863938193) (lf 125351036977192) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167501956) (lf 1103483073842315286) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 195719848296484) (lf 6051225691885624573972) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309935) (lf 909828285704781880) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 891817185730150462) (lf 286725)) (node (lf 123156108132496) (lf 918844280247222312) (lf 123156108132496) (lf 123156108132496)) (node (lf 56630687899719) (lf 1103492969715548186) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 7453178241490100633620) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 117656804573236) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 8634085127377715462188) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 5903588682303826657288) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 7231862349700968775702) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027202705) (lf 1008923970718318603) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446953) (lf 109958679560256) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229187940496) (lf 7674584199774221926408) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162383) (lf 6125057710773940551712) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 1008892084880932892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1432179870104141854) (lf 8412724220483030745172) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1558295504352788506) (lf 7674521151578461880332) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 6789167522324991524902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 963856091493089308) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1117009263874179112) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1103496268921569316) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 6493992585651732906004) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 109960223064128) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 125351036977204) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793800333) (lf 6493920521460625080328) (lf 121509793800333) (lf 121509793800333)) (node (lf 1666396739890462770) (lf 792716003695263766) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3556941843) (lf 125353386180708) (lf 3556941843) (lf 3556941843)) (node (lf 31339638464533) (lf 1008923970718318656) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 6789194527430081380360) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 7305703374689027883040) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 8043744272225569259548) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8634112177562782056544) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 7231844329804901122060) (lf 14832804045) (lf 14832804045)) (node (lf 3293515) (lf 7305793449980110340134) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 116557292929064) (lf 2483200005) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 918828887084269612) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912455614601) (lf 1103483075587145776) (lf 114912455614601) (lf 114912455614601)) (node (lf 1630363545429098538) (lf 792714904183635988) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 7516717067) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 123152819290164) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 7010438362724686807048) (lf 14027448519) (lf 14027448519)) (node (lf 2007277) (lf 6051252716781923729434) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 954848888546983964) (lf 1237015) (lf 1237015)) (node (lf 104465954128022) (lf 125351842578496) (lf 104465954128022) (lf 104465954128022)) (node (lf 47834326425623) (lf 7453367386077380771848) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408169) (lf 909815091565248544) (lf 3408169) (lf 3408169))) (node (node (lf 990879889489084564) (lf 963864884028997672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 1103490769484300296) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 792710506137124876) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178841) (lf 7453376411968333201450) (lf 3178841) (lf 3178841)))) (node (node (node (lf 319495) (lf 900814488306286603) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 1053936877918748716) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 1103496270666399806) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726117) (lf 5903651740395191353366) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 954875276826345483) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8412634134196832010298) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 6493974564656153624584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293443) (lf 747682206444732442) (lf 3293443) (lf 3293443))) (node (node (lf 5973155863) (lf 918820090991247388) (lf 5973155863) (lf 5973155863)) (node (lf 1414164371814629418) (lf 9150566955237920948296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901719) (lf 6124985642184786214924) (lf 8120901719) (lf 8120901719)) (node (lf 3260721) (lf 7231916400593078714404) (lf 3260721) (lf 3260721))) (node (node (lf 1302683) (lf 918836583665713192) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 1103469879568367636) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 6124994653782087483412) (lf 15772475619) (lf 15772475619)) (node (lf 3408231) (lf 7674755358550294872112) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286731) (lf 3408249) (lf 7674737355146901635140) (lf 286731)) (node (lf 2885984291) (lf 109958679560232) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1103489671583268896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 125351036878859) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 9150611975841031946284) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323595) (lf 6493884492663606050824) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 6494001593950499291158) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1812127763) (lf 1008926169741606923) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 981896874993221696) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 6789149491433807593480) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 7453223284083444187168) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 85769423683612) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564859) (lf 9150611997831264501844) (lf 1564859) (lf 1564859)) (node (lf 14832853147) (lf 6272586616372495335436) (lf 14832853147) (lf 14832853147)) (node (lf 3195205) (lf 7305703377987562766374) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 119854284357672) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1103478676869480486) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999717) (lf 738671708655091732) (lf 16711999717) (lf 16711999717))) (node (node (lf 112711552835717) (lf 116557561364544) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 918844280247222324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8707800064226900869260) (lf 7305577260705321746440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 855766398478565398) (lf 1859795) (lf 1859795))) (node (node (lf 3556941829) (lf 126451354222603) (lf 3556941829) (lf 3556941829)) (node (lf 1387137825643986964) (lf 117655261069376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 7674638242969750470664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3440925) (lf 7231952427191074488352) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 8412724189696705167388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 1117018059967430756) (lf 13356277955) (lf 13356277955)) (node (lf 15101288663) (lf 720652912099065868) (lf 15101288663) (lf 15101288663)) (node (lf 3178833) (lf 891803991590617126) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 125353386082344) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 94565516607532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 1103492971191943216) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245291) (lf 855765298966937620) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695883) (lf 136348770959424) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 128650377510964) (lf 3288719403) (lf 3288719403)) (node (lf 1695947) (lf 7674521149379438624776) (lf 1695947) (lf 1695947)) (node (lf 1958079) (lf 7010483408616565243930) (lf 1958079) (lf 1958079))) (node (node (lf 14429642899) (lf 774704901304713244) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 128650377510976) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7674737322161552801800) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244331) (lf 6494001601647080685604) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 1053936877918584872) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 1103512759717183496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101304993) (lf 7674728317161321299980) (lf 15101304993) (lf 15101304993)) (node (lf 3473755) (lf 8781559999676346351658) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 1008900880973791243) (lf 1368199) (lf 1368199)) (node (lf 10920724715757726105608) (lf 7896107278036934131756) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8043708269824413548682) (lf 134703328460868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 6125039690877872898070) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 1053954470104891403) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 981886980865081402) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 7305631303900850290696) (lf 114912858317001) (lf 114912858317001)) (node (lf 3514795) (lf 7305676349792728727578) (lf 3514795) (lf 3514795))) (node (node (lf 3825377289) (lf 85769423585308) (lf 3825377289) (lf 3825377289)) (node (lf 105015911276699) (lf 1035937872975020104) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 7010429357724455305228) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391797) (lf 792723700276658212) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 102262098051112) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1103492969312894996) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 7010438369321756573716) (lf 15772442787) (lf 15772442787)) (node (lf 3457387) (lf 7305793459875714990136) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 909835982286176326) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 112157702848552) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 1103473179177041956) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400242012121219110) (lf 7010483405318030360596) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1663115) (lf 136348770959412) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 1053944574500094004) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 7674476113383164837896) (lf 112713566560397) (lf 112713566560397)) (node (lf 7583965233) (lf 747680007421476886) (lf 7583965233) (lf 7583965233))) (node (node (lf 14161191059) (lf 119856096477274) (lf 14161191059) (lf 14161191059)) (node (lf 11879678096) (lf 981901273039798336) (lf 11879678096) (lf 11879678096)) (node (lf 14295916691) (lf 7674593206973476683784) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 6789149504627947126816) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 7822338307344378200092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564831) (lf 1035945569556414550) (lf 1564831) (lf 1564831)) (node (lf 990912328639266970) (lf 7453178237092054122508) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227975) (lf 7010591501604692099110) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3489988619) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 1117015860944044072) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1103492970520854566) (lf 44535120437257) (lf 44535120437257)) (node (lf 136354878750920) (lf 7674593213570546450452) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 7527046280383705464964) (lf 123154362794048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 112157702848564) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8781316786604770230280) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 882787996242837526) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 136348502524016) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606359) (lf 1035947767908483136) (lf 12416606359) (lf 12416606359)) (node (lf 121510330671253) (lf 7305739390291907379208) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195173) (lf 855771896036704288) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 8486529180390187106332) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 1103458883646619656) (lf 13624729795) (lf 13624729795)) (node (lf 1843359) (lf 738667310608580620) (lf 1843359) (lf 1843359)) (node (lf 3342673) (lf 7453277332776530870314) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 128652189450280) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 837764096207568940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 1103489673193881656) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962027) (lf 7674737328758622568468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 1008916276754251848) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 954865381221597242) (lf 3154468903) (lf 3154468903)) (node (lf 1958095) (lf 6051225685288554807304) (lf 1958095) (lf 1958095)) (node (lf 991297) (lf 7674566195271317061658) (lf 991297) (lf 991297))) (node (node (lf 1543675913) (lf 8043555121041219354652) (lf 1543675913) (lf 1543675913)) (node (lf 66524279119913) (lf 7896161336625625464904) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106603593) (lf 8781559980984648679432) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391789) (lf 7453232293481722200100) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 116553870114856) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1103473177566429196) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 891789697939456012) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 828759094365454384) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899282953) (lf 1116987273641295883) (lf 4899282953) (lf 4899282953)) (node (lf 32438613270563) (lf 918828889500385324) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058124478159274122) (lf 1103512763877933126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7305631311597431685142) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805715085) (lf 981901273039798283) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 918844280247222336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 8781370829800298774536) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227913) (lf 7453277323980437848090) (lf 3227913) (lf 3227913))) (node (node (lf 5972959241) (lf 8043618171436002656284) (lf 5972959241) (lf 5972959241)) (node (lf 104466155454618) (lf 981896876469731404) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510288969) (lf 7674512144379207122956) (lf 6510288969) (lf 6510288969)) (node (lf 3522869) (lf 7453340379872779288612) (lf 3522869) (lf 3522869))) (node (node (lf 6510092321) (lf 117653516058664) (lf 6510092321) (lf 6510092321)) (node (lf 8412634141899923931268) (lf 1103472078725873686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195719848542244) (lf 675621313871790100) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211631) (lf 7674737348549831868472) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335429) (lf 85765396856843) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1026937269984591912) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1103486373316771876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 7674566191972782178324) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 981886979388424203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 116553870213172) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 5903624711100845686792) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 7231916392896497319958) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 123154362925152) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 1053958868151468096) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 7305676339897124077576) (lf 14698569923) (lf 14698569923)) (node (lf 3490073) (lf 747685504979615776) (lf 3490073) (lf 3490073))) (node (node (lf 8043618172539877081226) (lf 8412670146501176623132) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592305) (lf 1035947768579670106) (lf 4362592305) (lf 4362592305)) (node (lf 14832853149) (lf 6051252709085342334988) (lf 14832853149) (lf 14832853149)) (node (lf 3408201) (lf 7674674288259443916838) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 109960223064104) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 128650377510952) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 1103478677137915946) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644866248) (lf 7674611227969055965204) (lf 16644866248) (lf 16644866248))) (node (node (lf 81605370723245044590002182) (lf 126452897726528) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 1117009263874179124) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 6124994647185017716744) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 909809594007109654) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558702747794) (lf 85765396955164) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819259559) (lf 1035951066443415616) (lf 12819259559) (lf 12819259559)) (node (lf 9003002017000365523092) (lf 7453340364479616499720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227943) (lf 7453376406470775062560) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 94562295316520) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235375299) (lf 1103473177297993736) (lf 15235375299) (lf 15235375299)) (node (lf 1761439) (lf 747674509863337996) (lf 1761439) (lf 1761439)) (node (lf 3473749) (lf 7453340383171314171946) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 136348502523944) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 963864884029161516) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 134702523154488) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690218) (lf 8781559987581718446100) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187857) (lf 109960223391816) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 102262098100282) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 7453178234893030866952) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 738675007189975066) (lf 3162371) (lf 3162371))) (node (node (lf 3825475607) (lf 8633850931400998748188) (lf 3825475607) (lf 3825475607)) (node (lf 8120639529) (lf 8265105225299742343240) (lf 8120639529) (lf 8120639529)) (node (lf 66526963769431) (lf 5534689831825006821388) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522861) (lf 7453250307880231714852) (lf 3522861) (lf 3522861))) (node (node (lf 12819112095) (lf 125351036878888) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 1103490769752735756) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 936825694213242892) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 7674728336952530599984) (lf 3457381) (lf 3457381)))) (node (node (node (lf 900799099506311300) (lf 109955995041803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 8412679162496524402732) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 1103512764549021776) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143398363182) (lf 8781370837496880168982) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456905) (lf 1053958868151468043) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 1008916274136809536) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 6789140484234552836104) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3195149) (lf 7453376403172240179226) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 900805692213428252) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1117004865827897420) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 6272568601973985820684) (lf 1794139) (lf 1794139)) (node (lf 3211583) (lf 7674737337554715590692) (lf 3211583) (lf 3211583))) (node (node (lf 88521290514576) (lf 126450682822696) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 1103489670912180246) (lf 1630279) (lf 1630279)) (node (lf 15906676963) (lf 6125012668180596998164) (lf 15906676963) (lf 15906676963)) (node (lf 3342703) (lf 936849883469054008) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 7674755366246876266558) (lf 548869)) (node (lf 123156108116112) (lf 954873077803057192) (lf 123156108116112) (lf 123156108116112)) (node (lf 47834057990211) (lf 1103472079396962336) (lf 47834057990211) (lf 47834057990211)) (node (lf 15906676901) (lf 7674539170375017906196) (lf 15906676901) (lf 15906676901))) (node (node (lf 106507) (lf 119852807651339) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 1008900882047959084) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920055308) (lf 6051162634893771505672) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943791) (lf 7453223278585886048278) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674638256168252833928) (lf 1026938371845161046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 1117002666804314176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 738665111585325064) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 1026906483658850332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179320012783646) (lf 1008922872280514644) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1558295504352788506) (lf 675616915825278988) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408193) (lf 7453250308979743342630) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 981870486713761803) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 1008923970718318632) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 134701180977188) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 7231862348601457147924) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 109960491499584) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 128649974513716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886822541) (lf 6789068426640514777096) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007267) (lf 7453313350578433622038) (lf 2007267) (lf 2007267))) (node (node (lf 5704425491) (lf 125351842578443) (lf 5704425491) (lf 5704425491)) (node (lf 1387139475112869924) (lf 1026938369496236096) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 7231916385199915925512) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293467) (lf 7453277327278972731424) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 963856089681149980) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 1035951067114553440) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 7305631306099873546252) (lf 14832803997) (lf 14832803997)) (node (lf 3375437) (lf 7674728331454972461094) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 117656804573224) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 954857684640104492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 1103486374122078256) (lf 13490512009) (lf 13490512009)) (node (lf 1630363545428901930) (lf 7453313349478921994260) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 9329049664) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 1117015860944044084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712335) (lf 7231799291609604079624) (lf 1712335) (lf 1712335)) (node (lf 2007261) (lf 6125039693076896153626) (lf 2007261) (lf 2007261))) (node (node (lf 5838725143) (lf 1008892084880736284) (lf 5838725143) (lf 5838725143)) (node (lf 101167016493206) (lf 1117018059967332416) (lf 101167016493206) (lf 101167016493206)) (node (lf 12618104419557713788950) (lf 7674728314962298044424) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3457321) (lf 8781559994178788212768) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489084556) (lf 981879282806915112) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 1103492968507588616) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510288929) (lf 7453313345080875483148) (lf 6510288929) (lf 6510288929)) (node (lf 3359067) (lf 891806190613872682) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 918828887084204043) (lf 581639) (lf 581639)) (node (lf 31338833158153) (lf 94565516705836) (lf 31338833158153) (lf 31338833158153)) (node (lf 129207314784459) (lf 1103490773510832196) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 7010456384819777716246) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 981896874993221643) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 918836586081779770) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 6789122469836043321352) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))) (node (node (lf 2214764553) (lf 1008892084880834588) (lf 2214764553) (lf 2214764553)) (node (lf 1414164371814629402) (lf 1008916275210747976) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287332425) (lf 6272559594774731063308) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 1008908577555300392) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 1103473178103300116) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 6272568606372032331796) (lf 15504007363) (lf 15504007363)) (node (lf 3359083) (lf 909823887658270768) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 891820484265033796) (lf 548875)) (node (lf 2886000675) (lf 954875276826345512) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821732469624815622) (lf 1103490771094913056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 56631493189671) (lf 6272613642368306118676) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 128649974415371) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1035922479812231212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 7231754255613330292744) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211025) (lf 6789149499130388987926) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 11879694508) (lf 112157702848576) (lf 11879694508) (lf 11879694508)) (node (lf 14430150867) (lf 7231871349203642138632) (lf 14430150867) (lf 14430150867)) (node (lf 3326223) (lf 7674584212968361459744) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 1116978477548437532) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 1117009263874408532) (lf 12819325103) (lf 12819325103)) (node (lf 14698569931) (lf 6789095450437302304780) (lf 14698569931) (lf 14698569931)) (node (lf 3227973) (lf 7453277330577507614758) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 94560953106443) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1026943867054456872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 1103483074916057126) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504023753) (lf 6494001592850987663380) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552966797) (lf 117656804573248) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 109958679560244) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 7453151213295266594824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 7305793441184017317910) (lf 1859763) (lf 1859763))) (node (node (lf 5704425477) (lf 128650377510923) (lf 5704425477) (lf 5704425477)) (node (lf 1387139475112755220) (lf 1117010363385823296) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510330785989) (lf 792708307113869320) (lf 121510330785989) (lf 121510330785989)) (node (lf 3490077) (lf 7453313356075991760928) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397525) (lf 8634085118581622439964) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 1053968764158951526) (lf 13624713411) (lf 13624713411)) (node (lf 1843419) (lf 7231862344203410636812) (lf 1843419) (lf 1843419)) (node (lf 3211601) (lf 7674755353052736733222) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 125351036780555) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 1116987273641361452) (lf 11745419427) (lf 11745419427)) (node (lf 14027399305) (lf 1103496269726875696) (lf 14027399305) (lf 14027399305)) (node (lf 130307900334283) (lf 7453367392674450538516) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1302663) (lf 918844280247222283) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 136347495825460) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 675614716802023432) (lf 16040714443) (lf 16040714443)) (node (lf 1949886) (lf 7231844337501482516506) (lf 1949886) (lf 1949886))) (node (node (lf 14429708439) (lf 774704902110019612) (lf 14429708439) (lf 14429708439)) (node (lf 35737953542185) (lf 1117021358502264896) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430036119) (lf 891787498916200456) (lf 14430036119) (lf 14430036119)) (node (lf 3260715) (lf 6789149506826970382372) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 94565516541992) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 1103463281961631756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 882782498684698636) (lf 15101206689) (lf 15101206689)) (node (lf 3490139) (lf 7231952435987167510576) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 1026915279751708683) (lf 1630343) (lf 1630343)) (node (lf 10920724719606218129416) (lf 900814490990870572) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634004080183119200394) (lf 1103512763743715396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 6493974572352735019030) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 112157702848523) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1008908578629353530) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 7453205256490795139080) (lf 123709085573325) (lf 123709085573325)) (node (lf 3383707) (lf 7453250302382673575962) (lf 3383707) (lf 3383707))) (node (node (lf 5972860937) (lf 1116978477548339228) (lf 5972860937) (lf 5972860937)) (node (lf 105015911211163) (lf 1053952271484534856) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 7231790286609372577804) (lf 5973385289) (lf 5973385289)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565))) (node (node (lf 4362346525) (lf 109955995140136) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 1103496267847827476) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 7305586274501646270484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506539) (lf 7453367412465659838520) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 936857580050448454) (lf 1106053)) (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1103475378200330276) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911075) (lf 7231844334202947633172) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155085) (lf 102263641604154) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 102262098051124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849485) (lf 630578720528236552) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792661942320) (lf 6494019608349008805910) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 1026943869403299936) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1008922871206674496) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 747672310840082440) (lf 14698602707) (lf 14698602707)) (node (lf 3293463) (lf 7231871362397781671968) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 8412634117704157593628) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356228145) (lf 1117010363386036310) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305051) (lf 7674539165976971395084) (lf 15101305051) (lf 15101305051)) (node (lf 3260743) (lf 7231952430489609371686) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 9060220968) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 125351842578472) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 1103496269055787046) (lf 48933166948361) (lf 48933166948361)) (node (lf 16644882660) (lf 747678907909849108) (lf 16644882660) (lf 16644882660))) (node (node (lf 7527046286980775231620) (lf 123151745286155) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125901) (lf 1008922871206674484) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 5682272789415183171592) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 7674737329858134196246) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 136347495825419) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819308711) (lf 119854284357696) (lf 12819308711) (lf 12819308711)) (node (lf 1098999269653364932) (lf 7453313342881852227592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227941) (lf 7305793446681575456800) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230805) (lf 1026906484464451612) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 1103463281693196296) (lf 14161600707) (lf 14161600707)) (node (lf 1794263) (lf 6789149493632830849036) (lf 1794263) (lf 1794263)) (node (lf 3375445) (lf 792726998811541546) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 9060614184) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 900814488306450476) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060803) (lf 1103490772705525816) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411765419) (lf 891794095985967124) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 1026930675263766600) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 963872580610555962) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 6125012661583527231496) (lf 1712209) (lf 1712209)) (node (lf 925793) (lf 720660608680460314) (lf 925793) (lf 925793))) (node (node (lf 3825393685) (lf 8264916049926136627228) (lf 3825393685) (lf 3825393685)) (node (lf 8120639541) (lf 8265096218100487585864) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 936823495189987336) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440941) (lf 7674593222366639472676) (lf 3440941) (lf 3440941))) (node (node (lf 4228112407) (lf 117653515960360) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1103478675124649996) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 7674755338759085572108) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 7453340386469849055280) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605864921497911300) (lf 1116987274916986924) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 7896161321232462676012) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1103496271471706186) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 7453205264187376533526) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 954873077803057216) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 6125057697579801018376) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293449) (lf 792718202718519322) (lf 3293449) (lf 3293449))) (node (node (lf 5973155873) (lf 8486340029205837201436) (lf 5973155873) (lf 5973155873)) (node (lf 104466155389082) (lf 8412724216084984234060) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120967257) (lf 666609716570521612) (lf 8120967257) (lf 8120967257)) (node (lf 3359035) (lf 7305793448880598712356) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 119852807749672) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670170696942895236) (lf 1103473178237517846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1603336999258325028) (lf 8781325800401094754324) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244399) (lf 891813887195267128) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 85766202163211) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1035944469373550632) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1103489671851704356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 720657310145576980) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 102262098051083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 117653516058676) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 6051198663690790535176) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 7305703369191469744150) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 123152819290123) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 116555749425216) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 7453250292487068925960) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 7453250305681208459296) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 8634031075386093895708) (lf 1286173) (lf 1286173)) (node (lf 4362592289) (lf 1117012562409291866) (lf 4362592289) (lf 4362592289)) (node (lf 15101305045) (lf 6125039685380314759180) (lf 15101305045) (lf 15101305045)) (node (lf 3162443) (lf 828753596807315494) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 109960491499560) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 136347495825448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 1103483075184492586) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 765693306419363860) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 126450682822667) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 1026938369496236084) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 6272568599774962565128) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 8781559988681230073878) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 837755296490520604) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819259543) (lf 1053965465221333056) (lf 12819259543) (lf 12819259543)) (node (lf 1098999269653250196) (lf 7674701293364533772296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260711) (lf 7674737335355692335136) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682637) (lf 900814488306286632) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 1103478674856214536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008926177661403294) (lf 7453250294686092181516) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3490133) (lf 7305793452179133595690) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 94561490010123) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 981879282807078956) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1103489673596534846) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071986469458493610) (lf 936830092259754004) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1140957193) (lf 109958679560203) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 1116994970222854202) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 693629115311538184) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 6272640667264605274138) (lf 3187075) (lf 3187075))) (node (node (lf 5972959255) (lf 774704905331245084) (lf 5972959255) (lf 5972959255)) (node (lf 2031801) (lf 963880278936961096) (lf 2031801) (lf 2031801)) (node (lf 6510288983) (lf 5682263784414951669772) (lf 6510288983) (lf 6510288983)) (node (lf 3178801) (lf 7674611236765148987428) (lf 3178801) (lf 3178801))) (node (node (lf 1319071) (lf 7516618792) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 1103496267310956556) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 1071933684510818316) (lf 15772459235) (lf 15772459235)) (node (lf 3506533) (lf 882802289893998640) (lf 3506533) (lf 3506533)))) (node (node (node (lf 900799099506311300) (lf 112155286732811) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 963864885774172204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 134706147213400) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 6125057705276382412822) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940553) (lf 116555749425163) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672361) (lf 1026930672914726976) (lf 62125695672361) (lf 62125695672361)) (node (lf 941365585509941392) (lf 7231862342004387381256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244301) (lf 7674755346455666966554) (lf 3244301) (lf 3244301))) (node (node (lf 50029725442067) (lf 918820090991345692) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244511) (lf 8265105231896812109908) (lf 35738356244511) (lf 35738356244511)) (node (lf 190221619183690) (lf 6493929530858903093260) (lf 190221619183690) (lf 190221619183690)) (node (lf 3244351) (lf 891802892078989348) (lf 3244351) (lf 3244351))) (node (node (lf 1008894837821505680) (lf 128649974513704) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 47833655337027) (lf 1103490770423824406) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789637) (lf 6789095454835348815892) (lf 15369789637) (lf 15369789637)) (node (lf 3457393) (lf 1071957873766629432) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 909831584239665214) (lf 548871)) (node (lf 1335331) (lf 963880277192015912) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 1103478676466827296) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369543845) (lf 693635712381304852) (lf 15369543845) (lf 15369543845))) (node (node (lf 221195) (lf 123154362794036) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 9150593961442522431532) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 6124949611188743929864) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 7674584207470803320854) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 117656804786262) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 954875276826345536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 6272640657369000624136) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 6789140497428692369440) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 1035913683047809052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325103) (lf 9150593983432754987092) (lf 12819325103) (lf 12819325103)) (node (lf 14832853203) (lf 6051225687487578062860) (lf 14832853203) (lf 14832853203)) (node (lf 3547567) (lf 765703202024013862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 1008892084880637963) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 117655261069352) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 1103512761596231716) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 7453223277486374420500) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 112155286831115) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 7516717108) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854109071898132676) (lf 7010429355525432049672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 828744800714293270) (lf 2007251) (lf 2007251))) (node (node (lf 3557007381) (lf 1117018061242564708) (lf 3557007381) (lf 3557007381)) (node (lf 1387139475112869908) (lf 1035945568885194816) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 7305703361494888349704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326235) (lf 7674638256163890004000) (lf 3326235) (lf 3326235))) (node (node (lf 1279039888305635348) (lf 8634058096983858167836) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 1053965465624068192) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 7453205258689818394636) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 882796792335859750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 963864884029063212) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 1103489672657010736) (lf 14027399365) (lf 14027399365)) (node (lf 1630361895557480490) (lf 828743701202665492) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 136348502523968) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 125351842578484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 7305586267904576503816) (lf 16040730831) (lf 16040730831)) (node (lf 1941725) (lf 6272613645666841002010) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 1026906483658653724) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465954029718) (lf 126451354222656) (lf 104465954029718) (lf 104465954029718)) (node (lf 14430134471) (lf 882780299661443080) (lf 14430134471) (lf 14430134471)) (node (lf 3162411) (lf 936836689329520672) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 1008900880973791272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 1103496267042521096) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 7453340366678639755276) (lf 6510223393) (lf 6510223393)) (node (lf 3391835) (lf 7674755355251759988778) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 963864887317676076) (lf 1122439) (lf 1122439)) (node (lf 31339370061833) (lf 1116987273641459756) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410416439491) (lf 1103492972534120516) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906726061) (lf 7453178242589612261398) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 1026932874287022156) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 954865383100809274) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 7010483398720960593928) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3350935) (lf 6789167515727921758234) (lf 3350935) (lf 3350935))) (node (node (lf 3825475605) (lf 1026906483658752028) (lf 3825475605) (lf 3825475605)) (node (lf 1414162721943142426) (lf 9150593976835685220424) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326257) (lf 7453277329477995986980) (lf 3326257) (lf 3326257))) (node (node (lf 1302679) (lf 1026922976333217832) (lf 1302679) (lf 1302679)) (node (lf 125908377247941) (lf 1103478675661520916) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 6493929535256949604372) (lf 15504007331) (lf 15504007331)) (node (lf 3391851) (lf 936845485422542896) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3539321) (lf 909834882774548548) (lf 286739)) (node (lf 11208532131) (lf 1008918473160097832) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1103492970118201376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 6493974571253223391252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 7516618763) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 1053936878321745964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793849541) (lf 7305541231908302716936) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210993) (lf 7453232285785140805654) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403094675) (lf 1053962166686400523) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1117004865827602496) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698586323) (lf 7305658325498614562824) (lf 14698586323) (lf 14698586323)) (node (lf 3211543) (lf 738678305724858400) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 900805694897848348) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 981902374027870294) (lf 12819325087) (lf 12819325087)) (node (lf 14698569883) (lf 7231817308207136849932) (lf 14698569883) (lf 14698569883)) (node (lf 3162439) (lf 7674638259462424887334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1053965465221333032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 1103489671985922086) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999689) (lf 6789149498030877360148) (lf 16711999689) (lf 16711999689))) (node (node (lf 6346382602072256233604) (lf 117653516058635) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 1117002666804314164) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 7674512142180183867400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 7453367393773962166294) (lf 1728691) (lf 1728691))) (node (node (lf 5704687637) (lf 1117021358502264843) (lf 5704687637) (lf 5704687637)) (node (lf 12819308723) (lf 1008926169741606976) (lf 12819308723) (lf 12819308723)) (node (lf 121510330785941) (lf 8781442887394336833544) (lf 121510330785941) (lf 121510330785941)) (node (lf 3178785) (lf 828750298272432160) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 1008892085954936860) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 1117019159479058534) (lf 14161584323) (lf 14161584323)) (node (lf 1843415) (lf 7453223273088327909388) (lf 1843415) (lf 1843415)) (node (lf 3244369) (lf 909818390100131878) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 126452897726504) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 837764092986343468) (lf 15503515811) (lf 15503515811)) (node (lf 936859236700815496) (lf 134701986283568) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900137643) (lf 7674728321559367811092) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433735) (lf 954873081225707592) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 900822184887844922) (lf 4228259887) (lf 4228259887)) (node (lf 1695943) (lf 8781325793804024987656) (lf 1695943) (lf 1695943)) (node (lf 991345) (lf 7305631313796454940698) (lf 991345) (lf 991345))) (node (node (lf 963857191810515078) (lf 7527046286976412385308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 136347495825472) (lf 4362543157) (lf 4362543157)) (node (lf 118211594469526) (lf 7674755336560062316552) (lf 118211594469526) (lf 118211594469526)) (node (lf 3309867) (lf 7231871364596804927524) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 1116987273641295912) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 1103464381473275916) (lf 112713432342723) (lf 112713432342723)) (node (lf 123709890896033) (lf 7453376395475658784780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539291) (lf 7305739412282139934768) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 1053936877918584843) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8412634126500250615852) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456714) (lf 1103496271203270726) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1067481769849749676) (lf 7010483406417541988374) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5436219409) (lf 1117004865827602443) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 1026922977138868282) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 7674566185375712411656) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 7674611231267590848538) (lf 3178761) (lf 3178761))) (node (node (lf 5973155861) (lf 837755296893321244) (lf 5973155861) (lf 5973155861)) (node (lf 102816351084699) (lf 1117002666804641864) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 7305577262904345001996) (lf 8120901717) (lf 8120901717)) (node (lf 3473717) (lf 828752497295687716) (lf 3473717) (lf 3473717))) (node (node (lf 6509830173) (lf 112155286831144) (lf 6509830173) (lf 6509830173)) (node (lf 8412670172896167502018) (lf 134700107235348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7453160227091591118868) (lf 1876069) (lf 1876069)) (node (lf 3539307) (lf 882806687940509752) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 936859779073704010) (lf 1138821)) (node (lf 11476983971) (lf 963886874261880872) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1103478676735262756) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007367) (lf 7305631310497920057364) (lf 15504007367) (lf 15504007367))) (node (node (lf 42334217805837) (lf 102258876825611) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 109955995140148) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 5534689829625983565832) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 7453250300183650320406) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1026943867054456843) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1026937269984591936) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 6494019600652427411464) (lf 14430134467) (lf 14430134467)) (node (lf 3326231) (lf 7453232291282698944544) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539944263818) (lf 7896161312436369653788) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356228129) (lf 1008926170815397978) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832853205) (lf 693631314334793740) (lf 14832853205) (lf 14832853205)) (node (lf 3293511) (lf 7305739406784581795878) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 4295294987) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 1117018059967332392) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 134701315194918) (lf 48933703852041) (lf 48933703852041)) (node (lf 15436906696) (lf 6494019607249497178132) (lf 15436906696) (lf 15436906696))) (node (node (lf 253969) (lf 125353386082368) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1026937269984591924) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 5903633718300100444168) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 891795195497594902) (lf 2007253) (lf 2007253))) (node (node (lf 85771907383428) (lf 136348770959472) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819308695) (lf 1117012562409111616) (lf 12819308695) (lf 12819308695)) (node (lf 1098999269653364884) (lf 7674674271766769500168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162407) (lf 7453367399271520305184) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230797) (lf 1116978477548830748) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 1103464381204840456) (lf 15235342531) (lf 15235342531)) (node (lf 1794207) (lf 7453232280287582666764) (lf 1794207) (lf 1794207)) (node (lf 3391829) (lf 7453313361573549899818) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 7516520459) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 918828887084367916) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 1103492971728814136) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 7674755343157132083220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 1053952273028038728) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 981886979388473402) (lf 7449468971) (lf 7449468971)) (node (lf 44535523156041) (lf 6493947543058389352456) (lf 44535523156041) (lf 44535523156041)) (node (lf 925761) (lf 6272631660065350516762) (lf 925761) (lf 925761))) (node (node (lf 5972877333) (lf 8412490002516081475612) (lf 5972877333) (lf 5972877333)) (node (lf 4362543145) (lf 954873079682203720) (lf 4362543145) (lf 4362543145)) (node (lf 5973401685) (lf 8781587002582412951560) (lf 5973401685) (lf 5973401685)) (node (lf 3457325) (lf 747687704002871332) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 119852807651368) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 1103483073171226636) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 909804096448970764) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 7305793455477668479024) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110510650499205) (lf 9060220980) (lf 110510650499205) (lf 110510650499205)) (node (lf 90067113590792198824411146) (lf 8412670155297269645356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1103512764146368586) (lf 44535388921925) (lf 44535388921925)) (node (lf 110620845065368920025317422) (lf 7674566193072293806102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 1008922871206674443) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622121) (lf 963880277192015936) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085524113) (lf 6272631650169745866760) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326217) (lf 7453313352777456877594) (lf 3326217) (lf 3326217))) (node (node (lf 5973155849) (lf 8633913981795782049820) (lf 5973155849) (lf 5973155849)) (node (lf 102816283967642) (lf 1008918474234003532) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120901705) (lf 8781316788803793485836) (lf 8120901705) (lf 8120901705)) (node (lf 3506491) (lf 7674728330355460833316) (lf 3506491) (lf 3506491))) (node (node (lf 123705863954589) (lf 123151745286184) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 1103478675795738646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 5903651739295679725588) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 7674755362948341383224) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 954848888546885643) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 1053958868151468072) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 1103490771363348516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15503777959) (lf 6125057704176870785044) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 102263910432826) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 119852807749684) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 6124985639985762959368) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 7453277321781414592534) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 1117009263874179136) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 7674611221371986198536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195163) (lf 765699903489130528) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 954848890426392604) (lf 18143888236565) (lf 18143888236565)) (node (lf 35737953509409) (lf 1026943867859796064) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101305037) (lf 6493974566855176880140) (lf 15101305037) (lf 15101305037)) (node (lf 3195211) (lf 8781478932684030279718) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 112159246352424) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642884) (lf 837764092583641132) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1103490771766001706) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076604459) (lf 7453277320681902964756) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 128649974513675) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 119854284357684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 6493929528659879837704) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264353848) (lf 936831191771381782) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 954848892909928580) (lf 85766202261532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819161239) (lf 123152819290176) (lf 12819161239) (lf 12819161239)) (node (lf 1761367) (lf 855758701897170952) (lf 1761367) (lf 1761367)) (node (lf 3309863) (lf 891800693055733792) (lf 3309863) (lf 3309863))) (node (node (lf 121506572181645) (lf 918828887084204072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1103483072902791176) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 765688908372852748) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 7453367404769078444074) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 94562295316491) (lf 73735) (lf 73735)) (node (lf 31338833174537) (lf 1008900880973955116) (lf 31338833174537) (lf 31338833174537)) (node (lf 129206509478091) (lf 1103490773108179006) (lf 129206509478091) (lf 129206509478091)) (node (lf 1062978719843958954) (lf 8781587009179482718228) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731789) (lf 109960491827272) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 900822187572265018) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 6051252706886319079432) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195139) (lf 6789149501329412243482) (lf 3195139) (lf 3195139))) (node (node (lf 3825393673) (lf 85766202359836) (lf 3825393673) (lf 3825393673)) (node (lf 1531963) (lf 9150548940839411433544) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 5903624713299868942348) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211569) (lf 765702102512386084) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 136347495333928) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 1103512759985618956) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 5903633724897170210836) (lf 15369789635) (lf 15369789635)) (node (lf 3539301) (lf 7674737344151785357360) (lf 3539301) (lf 3539301)))) (node (node (node (lf 109960357789828) (lf 116557292929076) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816082665643) (lf 981879284283686956) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 5460866824533992112136) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943847) (lf 6272631657866327261206) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879587985) (lf 1117009264881107028) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 1035937872303685696) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322190992) (lf 7305649318299359805448) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293453) (lf 909811793030365210) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 954848888547180572) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 9150548947436481200212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 190221619183642) (lf 7231799293808627335180) (lf 190221619183642) (lf 190221619183642)) (node (lf 3277119) (lf 7674755351953225105444) (lf 3277119) (lf 3277119))) (node (node (lf 123156108132508) (lf 7516717096) (lf 123156108132508) (lf 123156108132508)) (node (lf 47834058006599) (lf 1103492969447112726) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789605) (lf 7231817312605183361044) (lf 15369789605) (lf 15369789605)) (node (lf 3482023) (lf 7453367415764194721854) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p31138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c37186ff0e2a1d7405d8013013a051c18383a3080a136429f8fc308863f1a39dc20d0112018c16791711b260a6c13c874b100e1cec8538255209e013476c517183aa083404482cf06c245c28bfc66d094d41462e69050a2fb00bc016823d0db604fa881c08722054376044808d04fa09ec105829721ba3d4a8bdc781070945e61cc8380a2ef021c0ce81b9030604246f7517582da3aea8b9c1611f5d10860368420a2e309f48b7c74910261dec1c25103830e1c8e13e91030e4545b608084fc8f031f443c0516b84b645aa3bec2d903a60d8485383850e76201c3be516b84be34a28b4cfd104ba34d238ec8110e39459e04280e1053e00fc04c5165805a0fda8b1c20f22c30bbc8a3c06b228d457e0ec80d8a2bb10542a750ab81f642aa873d0e704f940b6048902c8e131c2405d515b8092413a85ac04900ce42d28acc04d209d41de0269076a2af012483b51558206454e26280d8a2a3008400d80788dcf1b9c04e514f888a01f284fc069029e006484f514d85ca0c428a5c69109c9452607b81c8a28f187412951458f1e1bba372c05f01161b948985143833a07ea401c61110061f8a85fd0bf0175450616990a68f3f204c3cf513f81220b7c06c446f812611ba381c05f01761c0c40886ef00ea000c8934473812611ca89ec06b05c2036289dc43309c544e61cd8304a26f00d404e5135818a0c42898c4b500be0ea4898513380be44c6216840a8e0f1c1c05d512f8f561392857d0af01751c1e38386f300e91c3638680baa25b0304895c0d3061d44a638180baa24f42a41224803902a200c351512580ae04da891c6f30ec144861cc8308a17f42fc124477f8fee1dfa88fc0c1223b034c188511b852e0c2a390c7110e4142de00980bb216e1b7a88cc7d10e9d445e06b8500a227074c04391128f1b201c3c6511584220b0a3ccc7830f31444e1bf818322231e043e88724a21f425c87646e78dce02ea158c053056244361088234a2171c1405d503d8176138c81e8702a21303d418551078de61bf213bc08904ed44160f08348a2071fdc3a6510180ce012c84f506d80ce41b287fc7b30f061c0287ec74f0fa21bfa87dc2e1062143e607a82b706152676093812f133943de3b787458ffe1d1287ac0c1019a43123e3c8150f8d43ce22084fca1e31c2c05d47b7902a1eda877c317064d0d9618b8364a0db03ec86247478e8e41b418250ed862e0c92852c0f3214943ae26380d8a1d303e40fd50e7817642dc3a450e590221d1a871c06701fa113404050e1841a183c12550df900e1cea379c8070de5430603080bb2182051a3bac8170ee9431e3a490c7060d1bee40986faa1631a8c85887d4a1bb014c05750cf8112018c10690cf04f21ce486dc8130e9142fe85f873aa1b3018c86750d78396068485ec0bb01361b9e38188110df11b963cc80bb0dce1c3236ec7370e7e1b7437286ef0f2e42f286ac707017542f685e8074a1a702ec20587070f27201c3c950d18e7e1f443cb50cf841a0912866c1b903f5432e0269048a193026418286fb218f204c3af50c5809601e203dc04b00f5430e04984c101b11c464038710a1831c4485fc8070e0d1d963728764a17b001420550a5811a06e485250bb8fee1c8a859d0b30e6d42e640887368e3f204c38f478f90221e3a85bc8130e0942be857870a832f023c0cb50b581e201e2389c7130fee1cf2859c8110ddd42c640b8800847f024411f505d81264172857c243215b1b9439f50ab809201e23f3c8150fcd42a639f80bb0dca1c2a11fc2e9052108de11b801b047d429e1068242a14b014405750a380ce01fa3fec06b05da083c12946e98dd21ff2850c01d005e08d2224c04f0891427e07c80788337023c0cd509d8d6e0f6c2d18534a12342443ba46c18d6e1b0210cc21904361ac284dc0a5096142660bf81a6a12f202c3b5c8150ed542568308030a1270c0c5445091902e1da2847c5090a4d1ee640687b88f8b1f1440b87288e371dc40bc86eb8dd61c6a376c6ed0f8a15f23bbc7cd0fa61dda846c8170f891f0640b87c0a1171cac3b6c80d0ed94226015802d0bd9421e10f82eb051d4216174828c8f130b9c14746db8b4619a41f384a68a070f2c009878910221b6a27cc4f9018a140a841c5532103141c292507f803200b41f8507d9b9a0a7c7ee507b842608441bb50798a9a151c08f507780ce03ec03c5075822204da81dc3b3207541ce04984c9076611ca838c10d026d41be09b802b047541b6408875c80f7019c07c807aa0d71e54834c7f70e25419e20d90658c2e1ac2831c0cb01a200c2830c213042a1ac282fc06d0992106282ec4cb08e5416e07c905983b207ea82bc4d301b14156089851ea0a7167c2565051898a07742de504f81f241360338078a097043409c42058b3e12c20ffc205018207fa824c067089a01f2823c66d0d91411635986c0a08717342628500a083019c225807ca07f03fc188503d90221eaa81dc093099211aa2e7c5cf0d9140e62e486c8a06f07740fe85cb0d9140d604983ad206910ee261806d08760eac20d444980ce03f4224807aa06b121c260846a8887130c2218418a06719b435390318b4e1b22817c64b205b0bac148502b842e0a32814c4570c891f5e40a87d6a04f1a9c812c66d2047167c364502188ae160a80fc4ef09ee036280ec11d0329406e28885130061) (ReplayFast.packedGroup 6 0x3472834cfb720b705dc7e44efb8c0a1b223aec03501c2074c04382cd00c63bec39c90ad0df61bd487880750966108c3ae8f5b20b6026c23a84d722da3f1a3aec0e121721d74166829f22713bee1668243040e08247ad905b073600d407082cd20ce0a5c77d87f71c71416e0ce81a3227638e239dc0f90e763d6c7e1c04d20991cee07082cd007e082414f82430e721bec04c819d20b510167dd8e97010e074c085840509b334741ffc1611f91004e03182430e7a42b483486f521e2051c259853f00ea004c21183ff074610647e14405859a45642028f5a817709ec166877b041a02ec26c8d93053609e43a590df0486095412e8ed922b2336a26cc20d059a44cc3a5874d21be1dfc121825504ba1cec26c8d3a8e77097412a820d230a0bec180873b19223404000819d219e44ee08691248e77416c827819d009a00046d740bb84f60834166877b01763be46c98e6705361cec13c8cdb0e96097489bd0df228102ee10682cd22661d2c3a690df0efe090c12e91371a7602ec7545137859a0d840e98384a26709f413c83610536371a3bdc27b0ef63f567ea8ef303a63ecc894c36105aa2a4e10690c88ef742d43bd8d1d1526449e78e81731f912a4e5498c4103b241bc890cefb1c7141be028918095273a5c0a98e3903722a4c18e83488ef709ec85a906f0ef634ec889cf3102e6401a3bdc20d059a444c12e8ced19b60e641b0918504fa436c3bd5113841a0b348a087390e7a436c3bf827d06c243867688399039e0e0a837c20d059a41bc69d825d22821ce486d8279052e429486ed1431c9141be10682cd20de076486e825522d609746809169178a336c02983330e920de40dc899d021232b286ec20d059a450439c90db04fa09e41b0829719b6429486bce0321a305b477f506f841a0b34837825d19b60d840e990c9a2de09f2837c20d059a450439c90db04fa09e41b0829719b6399c85281531c051c96084840686ff4344205427b9dc23e847c28f8d06c20b540e9837f1b6e0a6c8b7827a86ff3b847d081d31f0a0b541b08f8d011a42d468891731d1e01a43928f1707320dfc0b2877b1c62436c028810d04fa09ec103800f04160a5c01891131ea6067486e80b501ee41ba392d1731d1e07648628725037238c2392d1731d1e076439290c581e607ea85fc74d0efe0dfa392cee10212074c16a8361033a060c8bd87248e8f0b2c3a3400185aa0002837c01d22f9419e04290c88dcf0214373481780c6449a40ac063217d204e06f90d6902301b483346e589761b9236ec0650db9101e16a84068efb018c3be480d81d244ea403c2cf2241201603290e09003015c83747ff80da453a3fdc4b722651fe604291368fef015c11a407580be01d20c1c0870305090e0318242813b021404e4279811209e20c2c0870309061e0438186881b0194206440b80ca102a04cc0850131116e045845a88130194204441180ca1042207c065081d091e03182468497018c125424580c60912124c0630491051e030814688b3022c22c445d8116117204dc085013509f6044827c84f7022413d47f180d243123ecc80d0fb11d4e40a87528e6b201c39a47d3902244a23cec8110fe11e1e408879c8ef31e1c3bc47738f0e1dca3adc7870eb51f363e987cc8f7b1f4c3de47a98fa61ea2396c7d30e591fae3ff87ea8f4f1ffc3d347db8ffe1f6a371c8170dc51f9640b87e48fc3205c3f047838f061fea3d9c7830f651f463e887f88e631fdc39846df90261b7a3c5c8130f151cce40987328d47201435146e390021a8a009c6e300251b7e36f8012a30b0d840e982d506fd45060319140a1d3076c87450878122421a3c4c0910f1142160489084a307015c83a50438202410a235c09308d502d604680b481670234059446d812611b2238c09308e1094e0358252852b024414a428d81220a32147c091051d0a460488290a0570244815429381220a4a29bc6b70a6d40be048902e883701b420d408180ce0202058c08d016102be04680ae829f01a40a746098d6a182229ec6b70a7914e635b85388a6b1adc29a453b8d6e14ea03ec06700f94076047901c832b023c0ca4193811e064a0ccc08f03311076036841c883f01b420f441980da106282fc3b320bd432e07e90caa30306e43a4517189421b223a3c74704f1450e0b690068e470b3c67687231921433e65681a31921429e2f48030a00319943644efb82da3f225f5c76f0eaf1ffc3ab4a9380a204da4cec0f3011a0d84203819d016202bc0fe866d0b3e1b2435b86a517d6197c4ce8a928e9f19a4364474981e6023405880af204a07f203fc033009a3d6c12a829f219101e66de8f1d01d63bb404380631c7200f403c807f01fa11142258fc71f863efc25b847d21ad1cfe33682c08e6f03f42228efd096e3bea391c0e10536068400047158e2a06840cf8d708e2b369c0d18e18800302241b0827d0e9e1f4437f840700020262385c2cf01d60e64182470584f21d3c3e886ff22860262370c29b053236ba203c08903a60d8439181828177083408581d1010e0b34031915b1b8e038414d82790e92204c38280bb080e13668ac8f72880f0b34043820d053609e43a787d10dfe1d2c40386e101c2018c12a803f219e026400981a3080e3924800844500f5110e0ae8fc8880b038403180670412095414f803f04861cfc39b87d11022)) (q (ReplayFast.packedGroup 6 0x3a5a15ed0b5000244bc3af80f722d2095412e8d01178a336c02986e11efe0af424fc0f7037e127c058475fa25e42d40008e8f01e61d7c12a825d1a022f1467680531e6e32b440080a3037e3bec11b475f9d1e03cc85a80010086466c74780f30ebe010a8cec02f07e5010e0218ed09d1f44bc10680630596022485a808d000245a412a825d1a02336c6a780530dc2072c0778e8f0fa643c4397911904f20a5c17d80af033a07d42e18d50a333418411c5169a16a00048b491992337336c19b81591ccd46668b4875f80021d7c19b817302b23aea8cac6b30d9145a685a80010086300c66d8ed103b641bc701833702a6399a897c7351dc1354e3e9912e8ebf1b8439a80010ebe03c407b8d4f01d6072c10680630596022485784b90d96354a3afc0010e6a1b843af833722d2463e664815d1aa13a3e25984b7097235246a981e900da3a3a8b4c05120991d7e3af80f11eff32b479bc15123611d7e0f5820d05961d7c13c8297053242d46808053015e02cc2d381c28ebf083416591a88dc31cd410682cb0002010c12a825d0ebe1b846078da719da3c2c14d80e1009a09e488c86ff232a2004851819d089602640208f368dc3097412d8255041a018c16580891efe44045e28d0122d2324402b86e1066e20040708279199206743a590db223207440858d510e22437c37f910b028e092c04c84b30a7e150430580411a92350c8bac3ab08413dfe16586e104f2446437f917501de03847bf8c91219636ba8bad199209e45648748033237636ba370c29b0dc245646484f7f9a9e45647bf475f84ba463c12e81db01e61d7c85a81fb037246bc656475f84b6456c8b440438e6a0834044804301ce45d48ce917500861cd400091c10202039c10682cb23361d7c8e1829b006a09e4863874b22321bcc37f807509ba1fe28cdc0e7041a0b2c04483372336018c0448dd51b0207448a090ad21e246f625c91bca38b0cdc6c051c1a2ea010c39a800103b6083438291c1238737140bb8dd6a3830cdc6c091bf82c2375a8dec6cb1bb11c1607382cb01120a6c01a8704a377067404c51b79ae205ac6e25175808645d48dc91b71e5946e60bb8f42a36f45d40008043066e39d40b08f42a35b3d0425c86cb1e8945d6021800103b603cc8ba90cd235a05ac8dac16d1ff146b672281771cb1469e2198075232f42cc8a0517581e6076c0fd81b9066e45c68b8815322e9464e3798074a2e337bc89bc1611cb1010e39a820d0112010c89b8da7053603848c95137a26e0384648820d0596456437091aaa26f08340449197233632423afc20d0596375414d91aa8087010c8c74749896e3cea273d1370e95010e00081db01e6139c07790b5178a353c8378cad235e34d40218d0100a61d240de82bd857a1b22273c0f30002076c0468735216a2f148378cad0ebe34040298749037a46b414b80b3235e34d40aa8cc922e201a423a81db1a9e45043a087b32366354c34884b9234e139a8d9c2f120ad46be8d791b1866e33228d7c1571aa146b610682cb235709e48d4c74b2323437c121475f841a0a648c8875ea34f16fc10151a5874a102a8d1c5cf04050af615e91a1894202ca8cfc667058146766d3919b8536464a8cacda70e2a465470c51999922433c8ca8caca32f03e47e1820d0dc2431c10686d701121d7c3a3829b1b5d465601e8098a3271d1c8c8c6d7218d463e85a8ceca18f0b2c8638278a31b08d410a865ea3171eac27151898cca28ea747c2f101b11cd600087351d1e3c5a8c3c60707e9460621e8810900320048c181370bfe45f608986b09d1f3a3c7cc81751f5d45ee3038236a2e703dc24e80b29d1f0cdc747815d1f5d45be01f820b21fb026487e82789fab199c161475f81120a6410587468e6b0b2c00087351b6e0a6c070875f1faa34441338f9922db0cdc8b5d1731d1d453e0fd9143840616840e34fd581f2440471881a3007a026437c90e504f2082c7e18f528ebf36dc3af8f531faa38c48ac8d1102d6054c7cc83371d1d3f567ea8f992202419c6885133860e438636b8304a0cf05dc7d74fd59b6e1d7c7a9833722b23a3c8b98d108ebf038414d82cb0112082c13c874721b61d7c36b8306952706f436447358e6a00023bdc3b1075e1ac239ac7351f32076c3bd8e31216a05ac688477b986641ba39ac1db18660cdc8378e8f1c62456c0a98d1086471294364427b857a1b22021c2cb0532010c116c20b064609e411687350e95000613d80011fa9101616a836103a62a4a05dc04b209901e60d1872480031dec13d80bb000201e47dd407f9e3a05d47e440799b7a3c741cc8eed034210147ad80791a3a05640b28e971c72043402b906680f336f478e83991dda06840708087059a019c03f84431d2e438403c4405859a095420250e1821a419e09b875d827a1c8e2d281c4880b038401f829f20cd000605d827b059a1dec10684050e9a1dfc00090e11df1000613d820d059a1dec202874b21be090c12e825b04aa446437f874d0efe02ec39180011e5a1d747f447238e4634ea000d13301c20a6c0008f311ee606840268099214601042258ffe8003038414d918500020e640ce87151e16012c400835d227318c485151339b4e371c3aec3992309101613c91330536364a05dc27b0176101412a825d1eb6456468e440584f602ec776877b1b7a10147dd873b0eba) (ReplayFast.packedGroup 6 0x34d469d8337231d34d60e5820d00c6439c25b8d491a6a332408681e720cf15340a74d35841a0b4c1b0827d0e9a1dfc085840703da46120b3cced195a479c0b381511a6a1c9238ace3105a6000438a906d22851c5607d80bb05a6083483b80fb00ce42ac38a90671d1e43a28b5c2d323d9450e83b8ed11c063b648ab8d93034a1cda69ad1b11a69010e00080ff1c620b4c0219101178a07740fd819d037206ec64887371fda340285fcd3505a6083469d91e906c2074c1ab90be9fdb03fc36482b90625010e0008e3122d6010c03fccad1a6a05bc6a84043800238c48b582d320ee01fc7018ef71db2095c02190b51b2501fe00090771c6245ac07f8fed216a01fc0ed91429fdb41dc07f90b51fda01fe16991ef23d645b46e3807f1ee545b610691c904ae473a8b5c2d322d6336c83b915b20923b646c9819d0e6d45ae07f82d3041a45ac65681dd03f606748d78724a2d703fc83b915b1d1e41240ce906721d3371c39b8f72a0cf101c8e781090e6e35c2824c0ff21d13a7e1068d4f1dfa395c07f915b1d1e375403c90049c633a7c6888e311e2e05cc7d74fe386663eb61db83b50d6138c674f8d111866000471880e901ba3eb46db92011fc538c674f8d111c62419c7cc4fa18f321022718c0011d3e34449008e311dc2480c6db803522d60674824916d1f41412607f90490df2474404c516b81fe41648b5520381fe30cc81bd0a503720aec81b520182da3eba873c08905aa0d848734e9f800203ec05d800120ee3d4c7188ee1041603ec85a8db700f23a7a8ffc2e323bd47f63bd83f0a3f708342738e48a3f3130c20d51f79b26038c77e91f5889a02028f9c50d0a6943360ed90cca3430aec8d051f1a3e2037c0768dd4a3e3369c0718f40a3df47b47248dc71fd2010c7b951ed841a139a392cd3b0e4a32b28f5ce2704ae39128f4c20d1a76139e1b084e704f9479e656819f19d94796171830aa27744ec02b810d027a16940ec814f0a1a1b2483082b90fed453e0ec914ea3c706740d08f1d01fe41628f0c1a3034238e48808f1ca3bf040c18851dd899e10828edc43d083546f68de8dd4a3b30b8c8ebc0f5062147562e68202a3a700ac09b51d1852e0c4a8e4d1c91b89473e6d780791c4d47366c080791bdd472e332865ea39301e472251bba376442a8e3c0192099471600b904c8e931d247a04e758396074473a51c1a2b636028ddc30b21b60a5c13c51b385ca0c3a8afc06922bd46a60e981d11d51466e0e981cb1e61464606981faa17f42fc13e516f81fe3a3a897c0ff09f943a60fd905b81a640fa39ac735061541261b082d50e3a43947f8800f04f93fc61b081d303053fb60ed81fa9fc738c47e8d0a500a2127c39a4f2586320dda74fcfa11d1f0b8c1884e3f85c607a48aa480183d246ca39ac2bb0d910af6286909c845b170c271407b874a1022021c03d0459000600082bd00863bcc7e8807b1a5205dc7f2407b9fa23e3403d82571ece01348268fe501f205d4792407b9fa23e3439a80db00f63c940b380ed1c7e3f8c025904880f7036c7d982d3100201ea39acfb31fa23a7c6e08e8f1f1a0b4c39a4fb78f061d0274fc8011d1f3c940ba8fe49003200474f81e5189641bc71f816f1fc92006625815b02aa3c944008e3e8ebf053c016841880f737040718fe308923f64020844d00f601f471f804d1ece08b614e822c8e6b413c025804d1c7e3d9c03fc1a30e6d010e15e873500863edc03f905b1a391cee3bd83f480ff3edc03f90b51b7a3edc12d875f0e763a5a3afc1631f911d1e85a8dbc8dc3177432f40438e6a0b3415e820d00860a6c13c874b21be1b8477b825b22811b8639a820d059a010c14d8279223203840448063057a1b840e581a10ebe43c4382803300823a3c12d839f0e8d3a3e69a8fed08923fdc25b8ff1087e428a021c735057a00047478d931dee096c874804302ea3bfa874cc0303b641bc701816f1dfd3a3e15e86e11d1e37140ba8dd69d1f1b8415e90b5088605cc0b88ff88dff133c20c44439a6a05d46a842bd80020af422186ff1e4a0cdc74f815d1fc91cde14e916e8dff1bfc69483371d3e05847f24705806a037487e46ff83b603e487482030b4244040e34443857a000439a8063059a1bfc07584431dda364c044820d053609e486d83371cce0734885870502b2336a382c2cd1dda364c10687051c06012c826873721451c1607581a5007a1c12221c443225e05647474363862e0d8a897c2cd041a44bc01a875ea25f0cdc0ac8d80888744bc2218e8ea2d311f404d512fa25e00cc8b491b1238a0104851833708963aba8b4d12f02ba35440ae80331bae0104851844b201d44be10682cd0ebe4714166820d0ebe05746eb50c78b4614da7bfc0fd20991d7e07581a10e0b0a6c87e46ff8e6a0b3415e80010ebe3bb46c98ed1041a0a6c07081db04f21d2c88c86f30dfe3dfc66d825d006a01d43fc90c709ba1c140808efc9eff45648748ed9033a45ba3afc735057a00043708dbd1e3a1d7c68e83ff1d1f0cdc74b475f81c20b348ac90e91eb60674104829f04aa00fc04c91910df91cd677087351f090af600090b5057a34a43af8e8f1e493cde017823a9df7130c20c4e8f82b20cdc74f475f98960cdc4008e9f02a638fa15ed0b500020af46208d1d0ebe38e419b8e971002056478e480183b641ba3afc33702a6))) (q (q (ReplayFast.packedGroup 6 0x386604580851c31376604580891bb1386626f84809bdf021c04281f1035137662eb86469bab14242c14dcf811612f43e94dc5811a03cc06c4d3b803208d269ac05501610e161b083849a3b015c11d4c618df61e42620c40b228a01d2607c1dd0202454a3a4c1a501311d1e16791788e6f1ad411d47358bc61962392c0e108f6010404e47058b420722370c4e71fc210d47eb44e7885210bc7ee44d99bb2183c6e744d7809202c224fc1df022a064a221c66d095d101e2c7901c87ff03ec15dc04f20810ade30383f70b2e14da0dec10f03ae06b40c9407f8756153437f407985a6083487e404381c6010423e809c8027198c37040018002010c7c280791a3a449c03c8d1d20d201e468e8c41037a01fc00982591eb644ec1ff8e9680ff310407480dd1f8e3f446de4013837a03fc03c8d1d1dda31040098dbd006a0adc74b833720b2478c7dd81bb05b23fb47ad8209048601fc39c90ad09661bec37a809b00ea11d421184d7225e3f1a15bc07909b1004e07f8087214a06e486682b720b23eec7ad8e9723520b6410480390216004a0dec0792242347203cc0791e3a41b471c81691f9101e60b38fc700f2038c3a3416781f647d203cceed00f23f1a03fc08700c60b640e990ae80f303ec033808700c6456c8278dbd1d1e005c019804f23c23eec7df82d903a611f404d86f90fa612cc25c8fcb03ba1c12021c0011c62010c06d807900e2039407480dd00fe3d046d38c0f02ce014469a41678e6e386203fc07f02ce06f46c98ef7057605ac70141bd82ce06f415d91c2880b076410141bd82ce110c8db81bd011a01a471f41bd85a63dcc8fd8c612369059e0b38d93037a435a0b3c2d3041a059c0de91bf1b020cdc2738dc6837b0b4c10690a5052e46aa0b3d17105a60cdc8f690dc80ff375403f82bb0e6901fe03f8eb902c2405a03fcefd05a60cdc8f6900480f3010c000807900fe336c768806701be42ac6c9407f80f2010c718800100fe059c06d906d19da037c6488051093e41b45e291a10d91059e106816701b647d203fc079008638c4202807f080e06f4676440781b61fc20dec0ed1a9d01fe8f8820d216a059a03cc07f00f2440466d407980fe01e402180db1c623914000407f80f2010c06d81bd03b207ec10185a1038e42d403f4079808602dc71882d3041a00043928079080e0cdc83687488e4b036c66d915b23ed101e02180db1c62083403c81d920b2080c0ce85a1066e1c948ad81c680f3101402180b701b638c4106800100f244048ff8d3a80f3101c6f78dc51d1e01e47544407821639d42038e8f1c9139d60ce90489c9339240ab9006880b010c000840503d603b48f891571a9d39167478e749a770b4c1068749a19234ea202c0431c6200043a48e45080939d688090be9c8b036c8368bc51a9e038c81b8c908e93101474f80e30e9237140ab8d5122b6375a6e2d1c119911d26656915b1ae11016676915723e106f60de8e591d7605547fc41bd837a05bc0b18dee837b39140ab8ea48087010c0de84051da205cc77f4405837a010c71880010e9247fc2024bff82060c3a3a5c03900e910160de919b000238c40218749080a2ffc0f3874a980717ac8534bffa33608340318bff021a053c2a68c0302e6401c80990e7097e406417291de9807466c081820d00c63cc479d90e7097e45347a2474ba2521d2a3a4c7491cea300c19b8dc49ceb05c48dc4dc59e5a05cc7fc4c038e9239d4601820d05a6022403190f1223209e414b82e30619300e8d681590d963af23a4c405223e1d22310c6210d611d26106806317fe04340a7919b0a9a1d2487391128e931d240b99017096e404a5ffc74b233644a23a5cf3102b23aa2202c40502ca1cde0b68f428e0b0b9406c44059c3205cc72c41bd808638c41698001037a4344701840503b2399c0b08efe880b300c07f81fb033a06e40dd8fed1b261cdc76c41bd80021d2c0008e31008606f407f82d3041a10140ed81fb040606e43828bff1b8a04342d7814e9d0b17b43584dc59d4a05dc75d4bff81fe076c0fd819d05c6057c7428dc48e0b06f407f81db03f606ec0dc819d05c60b4c106806301120cdc5ff81d12376076c17180ff03f606f40dc819d05a6083418591bd052e1c12742d11b0e09318612f916a880b03fc88e80ff05a607ec0ce81b9037610146308fed21d12ffe6c08bff0e6e3fb47424ebd9d7212e475e4f739fd205dc80342bb81fe42940dc8051057602c40a08e5b8b46389e35b86c8837b06f43a5c1dd0e95267604681c68e9703fc8ea41bd81fe06f40ed81fb040616848ec81c68e6b395c0b58ff68887110c752816b1bdd110e0af81531c8906f607f820d037a110c7248153229e3aa2221c0ff0886453c8e6444382a644da0dec0ff037a00cc0298055088640147b98fff04b2469a38ad0b92281110e169820d06c2074c38a827d01a61d340fd90bb033a060c08491ed04b2389a0dec0ff05a60834031844321f21c547248c6102a63aa482c81bd0e691c56169820d00c60d840e990e704fa12cc3a5874d21be42ec38a81dd011a07ec06c806922ed1c560a98e2704b24502221c0d305ca0dd486e81d321ce26740848e570972396a021ce31041a0004021871519b633b40b38cdb088645b48ff8d3aa2db0b4c0e5820d21930d8486451438b4a1b2269ad1a1093e1b22221c4431a9e) (ReplayFast.packedGroup 6 0x496e03680671ab2183c6a65123a2460c1a467c8d124be233a923c0cd017e080c0348067248e498c936926f02ba496c665526fa4da019c92d8ceea4db01a40b0817324b639da931d26324da496c7a3526d80d2056492d8ebea4c7019c92d8d54a48f033405f8203019e019c00a8021047624049319267248e3554678925904aa477c696524784b2491a933c06900ce3a2468281591e1d498e06680bf0406240400a80210476033c0348067003e49749319267027a0c44934926b993a055c65c526984ba05b4711526781a2033c06680bf00ce497c2de88d10a1e427418884ff1ed20974681525d908e49742ae925f1089498e06780bf00d2019c00f801504b20954931813d0622499665f81571945498e06880cf019a02fc033925f0b7a2344287909d062213fc6954901802a008411d801f24c22414469813d24be24042ae8847110e08a448a526180d601a40338d151d26056478d525b81a202fc92d490580d601a40338905197605b46f1490580d6019c0b08157193d234e035806900ce234a480c015004208ec035806900ce211444189050452234e67a81611cf9234646989010ae62342469c55d0ac2234a92fc06d00d214342a748cf919e15b42b488d2919f23d42b988cea4bb211c2b48842a4b718c4280471384961c4c0a35259908e07cc41a5257802a0084334866d0479495646981f31145494e24c86c8a4a3166c364524f825e43bc3b887bd238149368db90eea49701ac034838b06320d22924c25d04b23d82418d249106a0d3c418524986ae0d4443b5247908e1b6441a524581a202fc2804747839e1d1a36ec6dd0489490e35586af0441482e9058294a4830e942138408a47f082491ec2db048948ee09e81372473169429a40b9881602e4122519389c6464c3d752178092485a91bc01d004600a4017901b0a7148d625a847708b20f2c919c78d0f41418e831841aa463134420d522f8bc61982916c0d5018a080a915c3ad08d548a62c7819aa44f16d40cd5225852e0a6c1478d1ea44702bc81880b2a44307440858146a43f03cc0d780aea43b145c90dc3bb0d614866169824aa42f03c403e521586ae0d3c4ef521387da015c3044705838a1c14908c10f0335483e3f587caa41b053c1a452098d721b4436786d32411482e18c8372a4132cfc2d78b2a956f1dcc40786be93372adc093812f13352ade4b38129156d481e034814f004a0362902c06b04a6009c06c52038afe48063e281a8a377143435845f78096428a295c3c70a561eec3df87db0ee617dc34f83288d37175c2f846998d321a6c8dd51fb878a17c28fbc1db20d147c63d487dca3df1774140865a9f0b1db43ec8f85064d3af62eb8ebd0c8147b633985d90c8147ae33680ad0585459600c9164a3d3015405a4fbf8bae17cc758cfbf0fbd228609083288f83227c45045458f6a1f042a24d838bc619fc3304d7f9d62360c23b8d7e9d6311e423d8eb0a3cf0b4c3e951e389e217428f0c1210a51476e3de85249c23169c2564dfd9c2237f40d08d68a3b317cc8e8c7db0edd42de2ce8f3a88ab38240d08d6088a7114c22a90b6a38b02f48e251cf88ae19028e6c4570af947262b4908ea3031acc2868f432302153a8dac093011e165c8da51c38882106a8e0c5070aae149a8dfc4570c8d46f62848569025e46ee29391b9864e46de3b987be8ebb02340128017011e1d740e051b58a1e164a8d8c6c7038946be30a86b0a35b1cdc16251ab8fb617c28d4c2271ffd469e2eb85f2a343032405e830e9b2b06940cf8d94913f1b3c44f519b834636aa8c7c2e7042e094a8bcc0550165286e50d8a0d078a28128bbc4cf102145b610e821f0d6145ae358821f06ed455e04482cb21e1454e1078252a29f030427f513b8756476a89bc60f081d44be2a583b5084144a607f81db01b1449e2cf84910d91448607f911d83ba036288cc4d1083d444e26184fca1fb0b7c15690f984220a321dbc517076e1ac2874c5d70bed437602d873a9cc311e423b8d6c97631b5c5d84df58dae2e726f2d1711bca054c0b68ec10c7e3a626f2ce6102c2379431f8df49cc338f431f8e60a1af35d40b08d5aa1a31984332846a997b055c65e50cd997e328c0ab8d2ca19304040798d72a17f00d4855c4790135117602b813c830707440858182800f12f431f82d701c611e404d86f921ca1e1c22d845d000e00446e7818104f9429e8838098a0d3024417480d8a0b3199432d50418236066a81bc6df0de1406602d8030a02f179435850078596082c14c8278a00b035c0628253003601f27e8c4cf083d0c4e2648fd0861b0c4c061830c9fff17542f947e18fc21f527fcc7d70be53fde2ce86c89fdb167429a4141821e064a09dc141003204ea7f4c50f21393f5e28785349fa30ecc20d4ebd8be21f643f443f99d7a120a1f7c3ef003a0fe27e5c0f701653f1e02a8493075a0fc27dfc77306493eee2cb850f0a6d3e1634f85f09ee71edc3eb85f10d3a14927a2c50f0a753d0e28685389e830f8429e4f3b8a1a14da798c3e70c113c7684890ee9dff0a1c1bb4efd8bba196275ec7e50f493aee043808b1baa14243e487b90a4d3aa63c587ac925717842ef8030917b24ac36b88bc9d4b07e40fb80d89d3f04c40d54e978eb60aa273ac08701161602724c7750e513916143865a9c731e9c3e54367862e0d9a718c211051d)) (q (ReplayFast.packedGroup 6 0x327c3078cb29d5b05646af432389460c8a6e6c4230c75369610482429a631efc3b9832c98f342dc2804c41a4121afa480c9011a6610d47f54901885e109c69848d184120954121483f80ce2f243644813884623422acc42d1ff5139e21b8ff28803108c06788130ab2100441f842d085210bc62084e7120240fc2e84901884610b4214842f1882240406880cf017e476c27e4c41a4b2172480844e7880220fc40984e70ab1246e77181a11b752426115832d10cf47442fc44e7884610a4217890109ce219a480cecf18d5139e21784290846034406780bf00d601a402e80210d9237b47598fa709ce173462080e7059a3ce427e900f039a11d43368665094212ec1478dcd1b4a3f02433c42f085210b4211806b00d20174011801500423ec463c90111d7e3f9c364890901ce097430188431f020fcc92f803908ea19b42528ddb053e219c92b483f90261564200806d00d220fc480843702c23ad2480c91b00da108c067806900ba008c00a80211d6e4054638843301d2403492c89090ba23df401c89010d92180c81f83f324be3f8423a91270cda129416690131ba612d4912490785a6436241fc40100d201b44838eb70ab2173441f4ded81a202fc6f64907880210d42ac85cd00da241c7568f34a3b7411c1874ead80da01a40ac8eac9b4b00d46d24907817e108c06891db09f910062ac8813084601b403389070802353448d8d4b08623504033806d0042242467f925900d2331c5e18d4b019e017401180150ba224043648603207e0fcc92f8d2708ea449c252866d01de0b346a48c8f096a00fc912c29f10ce1b9a200c0670846033c035806900ba008c00a8021244a2f246668d151aaa10946a392591212341410485d112021b24301903f07e6497c6968475094a19b407782cd04aa325401f829f0802219e0a28866a44b019c21180690856109c6658d450a8249640338bc7019e008c00a80210ba224043648603207e0fcc92f8d2b094a19b43328867244a324a92cc023002a14cc683c59f07e1241e4838d06a48f109c6934d07817e108c06884fc920f15649238d07120d495e1668209053e1006373809d08021bf486f82449a0f01b40338bc91786109c5e04907a4ae11d42e685c90846033c05f806d00d2019c02e802124b235346668cf11a0a351c0e680470d923104336866509423544187828f192a12ec6968d0701be241c37352598b9a01b4034806724b2331c0ae8ceaa4b301a40338427198a05746745257802a008492b87372071495665c92711a09341e0358067059a0b2c68352478846476e767849b20721562483c29b053e33da456c907115a0bfc43351878cfe1b3281acd2d19c6057465f4ecf8046005435b86b507e937b624d84fc9b4b0a6c3734cad819e02fc1884ca99a9e11ec6494c4181a202fc24584fc8ab31564443c543110e247a48dc06d00d63eac9378fa8910f1b3c48d481380ce01b44098cab00d237b40b08e549027204c2118887248a10bc47cc42d1cb9221e409842f085a397403485cd1be6056470e481380ce3b3c4438543196210ac2138da5195e204c65448879d9e156403391870856109c6578ca91b4a204c2bb891e9027019c5da842300ba008c00a85ab216e310481a88f910860fc464d8cad193a11d424e8887011612ec63f88131931461e0338cb09d9f019c2118ecf11a232c2767c06700d2325c6208c9b02ba32c26d2c06700d6327c06780bf059a0c446514c418b9a32c42158cae8ab316fc2ac426b8ede1d141354813807e204a427c6ab0a9d156621180d1017e1564280884e9203007c00a813c909f213c03385731aa9216e31d86390bb618222acc6d10ab210bc2148901109e108c2a180d1017e01ac01085011f6240444848f8104b2216a484c6071a3915662a18c410ae215942ac88ff24be2422620c84f0846034405f806d0a024052491c76b06592406427842301a202fc03689010a02394a48ac5a31e7524064278423085e491472e48f9804600548c348e791ce3b3c0d18da491cf06940cf8d90919f180c364484f89c2150c42748b387521162443c0cd003e40c40ca4883845243b243fc22b0bf1213e3688932909700440018c40908f17542f8484598c2026a421c023002a180c1fa483b8cd61b222a1c845108621fc9238543019a02fc10180cf002a0084930825904ba499c11d863124aa0c447944543819a02fc101806d00d2007c00a92591cf23cfc0a9883b0a852116421887f019e033405f806b00ce00540108d15040633c492a8631062234b411d8d0504aa4962421c87f248e033405f82031086033405f820300ce33c40679259108a22cc188891b060634b2422c4e103e62302421c06d00d210b475b883f82b23cfa41dce1d24be04f22a1c4d500da019c42388451076150c22786310c5e0efc42a884b109e137c2ea883f0be20f6c3ee91db108521fe92e9247019a02fc00a80210406233c43f88e70c6208ec939890090ff221c2ae85691106497c43f48e789aa01b4033844f0c62245449184df11ce0f6c2b488f8a4e708a405f80cf062201a4033927319f205847405273819a02fc034806704ba32e4101927182ba337a73ec5411cf93e2e43b8229116d3d467a882631f1549be036806b00ce10ac21b8d0ea4db01ac0338d131eaa098c7c74eb184523ac2931c25504b234b2758ceb11ffd) (q (ReplayFast.packedGroup 6 0xa94042808b0112199c438822b05521d443ba868d113a423404385811222164476b907b0eb7014c11e469d88de11b428783ad0a75120e2418d908d1f183c36e468d810e02241b344818b0a24b415285850901191e26982eb01b119163228d0104ba3d9a322c25504b234a2241c60f0c5222f2240c3f9090611d4043808b10e219bc32287cb0b0212044884645810a02243ab82a9044a215a240c08b01121a3449a84810f4a1f9432385d90c5622f2240c68d126a022c04284810c8a136c31888dc8d1b1b44322c5ad1239120e36380870116021433589251bb21fb43d487cd090616041df83c912223f5c47e4585854a1b5c2c283f9010e022c45f86670cc61a343a88759211a1ea42c08e19116216b4322468d810a022442f88b904560aa2322c3f90d8e022c04280891232199c331886b122e08ac15487510eb242343d48483077e0f2447b8535010e022c282850f0b06242a2c2c3f90b0a021c045808501121a3c6ec864523da191c45e869d0eb61b543468917090216b43d2890d211a160a3adc66b0c5621f2347c3f9011602143f687a90902137436785850d1e022c3f687a90dae38643e687e90fb2021c3ad85ad0b0222c23adc9170bae2174424468f8cd6218c31888728b0b022c04280890b0a19143f787ed0eb61ea43d382a68b0b021404485850d1e0a9a2c2c08b010a1d643d4868d09010fe61fc866911da1b5c45343f987f2021404488e90cda199443689251242161415382fd10991616043808b01121d4484687e50c8e1b5434e89170b0616b448643f9810a02241fc858511da199449688711bb208ac74b87ee8b0b19b447643f987f21614333884087f30fe4042808904560aa43a887e51bb222242ea88bd0d9e219431788cd0cca2362444c089010a08ac1548e750ea92196497866511dd161643286650b0921f6367887290f70c641a0486f825e470242ec2290be50fe61fc885d0cce1994432485d87f21614420c66d11d637642eb87e90fb217cc11488408b0b21bc6ec85d70fd21f642f9822910590fe6043808b010a022411582a90eaa1d443b687d9211a1f942f985f91bb21a7434f83c70b060cac09083f90cca23ec7dd890e87f323947dd88e2854b0a94447885d0b0a21ec04580850cd6199c336888b111a21f41e283f91bb1217642e82fd106516162c28891111116162d685849ceb1f642f947a78d2612022c2c58510fa022c0428e750f961e9c24082a50d26223a73ace751109161644290291102021c04586690cca4274445888d0a0a37643f687cd0b0940a6043808b1baa1f2c3f59277010e022c6ea87cb0fd61e9c44782a5010a0224241848107921a4444590290cc6223293bc87d0cd219944458dd91119224636a888e854b223c41986cf11220a9444686670cc6199493d885d111621f43aa82270fb23ffc2fc927711790a9693c87ef0eb649f415288bca4fb49e43f687cd0fd21f64043808b010a02242ec86d5054e222442e866b0cda222c43e85f1077e0f244408fed0a0a143c2c18884854b49e43f487d90d9e2244152885d0cd619b4445887d0bae17c493bc3c50c5e21ea152c6cf112220cc0428089054a089c93b52798d9e49e4448527b810a0224333866310ba222c11382a4a4f3022c8f68dd9117a49de315888aa4eb00ac00c823aa1a3434432d527381ce1b72938c6af068949be1d2840c9097133417586550d151b7642586dca433083490c526780ae04fa8cdc3c921d1204e409919b1da9497e2ce8536a4bb05bc64b525981f60c42501c3c9078e280a914c11d2451494e10482d90485135e07884d6a48b012c825523d929e255c1e48950a44b1b1c14282c4a3b7179c018512787563bea22cc3a708ee11627f5c61b24611e2610b87889ea33d4412e8feaa1b319942f484630cb142f685e90d9129608a44ab50d9844a089c4b350bd9272251c115893aa06700741d6923a9fe71a943558f3584320b841294ea99962057c6f9478b886211f402080e3096e0e9475492410f221e4c3c587af079615a42714ea9886211f402080e30aae15741e58ea909c539e62ab855d0ac62e1a0a2c3a5096e11f402080430dce1bf40a28793081115c604090a3018a007420c44fb8c1e48f2200c0690846100479a84fb0ae210bc2168ebf248a01a427d8f35080215c4217842d1d7e17346f6c1651cf115c603480670242108c5db8ccd0856109c6658cc51bda3fcc2b8501382d232da807c5a70391365e2d1853a9a0f1424292491fa15a091248ac57b0b7922b62c881949087147c3584813834a067c6cb44fb8802054c27d45719026108c01180150ae2497c1f844fb8802055c27d4571922a150c2b885650ad6247a27dc0671e6a100406680bf02a233c427d8d47084a47546aa44fb80ce10040a88cf1019a02fc27d8202907f14dc2e7c6af069113ee2118d071e6a019c200812102a233c427d8d55096e01ac68a80cf019a02fc02e8023002a07ec0ce883f207e210c3018d2d0a6e3cec1f982cd01de40cc23a84a5115a32540a28085007a42f227dc067179237b42e78ded01a202fc92984fa9fe7341c3644f3588023cd40a9806d00d205b475b4feb84b23d9247fc1a501be026a47ac157198d15c647a857111fd3cd6200806700da01a466381571a99341e01180150b3a341a767c6ab0a753ad62d1850d0a753ace14f809c9967) (ReplayFast.packedGroup 6 0x4c4e51e834d169d2ace55984db15594c46143928aa61f1af46ec530d82f61602985c6672613168436452a9a61215b495453099622158457a52a98aae2bda53ac025255129ae2b785630da62c42534ca690ad615545354a6994ea157c534530789161b22433c86706494c1635e863a90c31004430492f8d9e24ba981c22b0452273a980c5d10b623a9297fc3ab08394bf640586bea5f70e2c3664a658da61b3c53252f98a12141c59052f78d9e1b4c58e52a9802e04f44ce452b825e14aa5d8cbb1255141f683e8f78976316bc9484b4d97622d321c7c8c70dae24ca0c4c38f03120dca6facdf5166d486e284921a9147100445152f5871a4a741b844ed89ea13b406c520f8b4a14da320c641241e16028edc6b10bcb17948ed52f3831e0dca978c3d50a754bbe350857ea5030e2c94052ed90ca2aa2975d0b11ffd4ba687f84e28c8709bc3388642a5234a446ec52c7a36e14a28cdd2c70ed138e61e483c716a11f763ee919a88ff38e423f52e78dda1f52972c6d50db22c72948c6b3252146b609791aca5030c64940887aa5c716948f952e182a63a8a154c22b05522fac196516ba2d649fa96fc22b1f7d4b7607c81c8a5b7006c015813c925b13ac49652d9a41e190296bc02f0a3d4b5622b847ea5a73eb42104b858fba17e258acb150dae2e1247dc8fb064d4b460e181c5259f014409e45458a0e15125a9c5730aba2d4a5adc56d0aae2d6a5acc57316b14b361818a54a5970bfc17e89f4a593145c35852c7a11a15fa4e2c30313894af602a81c691af100446b529b866a0dc2894c12f22514a4618c838b25364a2c366929109024af2962c2ff05fa27da961c4cb08d9420e1e19082a39304bc8e452c18386071c07980b2a57f006c01783f0a57b152435852bb8d6a176c35852b987ae182295bc5a70cd2007405483eb1dad4ad62b4856d16cd4ace17e82a2914f0c841b845538aa6229c2ba8e7916fd154e95a92b30aa54ad65be8b870abe2d52959c5550ad62d6a753cea71a72054c723455396ce154c5c84aab89be138455552b1899611ba0edd2a306e6076c0e152af86e60dd40488320a55b023c0488374919f1ad446752ab817a031c101875ca5534a340c5928d253606240a752a7818a16f2190c31f064200c24cec08f13394a962f08220a547070c0e392a181e6080a76bced7095d4a7e0c7928ca53b0bac366529b86320e2c9408348a53316f494bc4d30d994a561b884810d614a4e1128324846b418411a529186320dc41b987890312062c906528f812a0a9a946c31907160dca945c31907160dc2944c1ef034d439e11590e6a50f1a7c1955285805a007409b52838bce1ac2940c78906e149ee355927aa4ff0ddc1b982e9051d49f618c8862a4f7093c314513780b20fca874d13721d149e68ec832ca4ef0e1c1b852578b2e389a924c5970a1e48d602d80570a7548a635983190d61486e2858a74a42b08a460c51ef86320de28f6c22b045226ea84dc5a72135149e0978526a377016c1fa4f7387923dca8dcc121065946b62b6852aa3270f2434d51698ede1f6c7ff5137a3a20cb2894d1b910dd444e1dc921aa1cf08a44e350918da21b4c4c1508781ee02c283dc2291ffd40ae260846ca0530f2484050178632405a7f9c3b3099211b2724ce490d191f163e28dd49eb703142394efd8126406c29a8537075a04cc0184ed788e613042584eb383de261274bc02d08e539d607092569c33386436a86cf170d38665c286d1171937666ec86d70da61b645d44dd99bb21b443678b3e9bb32d3c36a8b409b23364436886d31541364656286d9155134a616f82949a0300b400e813c96bf007411d4b4b82420c9a497c6d3169524b627980d8924b008c068847292430eec23949198b3e46523eec7bd0fb9245e26682eb052a00bc239491183be04540ca490f901624363b587b7064e1a8429348ff8a321ac247ec0ef1aa523ee3b687c88f8b1f1474f48f781a6080a477c367212243b2476c8ed0dae1b6456148ed95421b5455348eb8c5218bc20c48e9819e00c2472c8e50db21b5c5d348e5967a1b545a548e389e60f7c25848dd8466182246cc9b702622e32466c21705ce0a5245fc6d50db22a9a45cc4410c5218d2453c5650ace15445af489d81d2464a382c5a10e090ade02d82b6911b074c873488b8d8646b2444c0f9010121f61d39234870b0b541c246e581d21b92439c6ad06e521b601f8eb290d7097c924486586b24852431c6b72375215e25f91369093038c8b448418206444a403c2e322511d2601e8748900b03ac40347f985ae201222cc4b508b11fbe0f188ac8fdb00f447f47cd85ca40fa3d4c66723dd1e9e0ec814e8f4b03743fc475b8cc63bf23a8c1e32451193e30c8ff28b0b078c20344818ca6421a1fcc2e720550a9615280870116021404485850902199c3318871124a08ac15487510eea1a3444e864f07f236f46c9864b0f490fe632784810b0a198c49282a507f2021404580890cce21c411582a90ea21dd4346889d211a11d4043875b1dda3d6c02980b50b02063c488475b8c9e12042c28663124a0a94042808b0112199c438822b05521d443ba868d113a021c325828b0eb63b643d2c36d0d99193e24085850cc62494152808501160224333887104560aa43a8908d010e193c3d28d8b0b22160448847a58902193c2c28663124a))))) (q (q (q (ReplayFast.packedGroup 6 0x7740fd521581f2020485a86b327e60d745eb844d088a2e0e62c878b18a92ad635a86b7170628641148ab497a303e40408bd1274526860b6816f0d660d745df496d82da05a40ab816f12da268490a53a3a09a45640278c1c97a342d48ac8bd1089a1114611878b183d4856359835d17f230249d18bbe93431ad435986b727e60d742918c09177e288c55d8b8b22b248524b6c96d13414fce359835d18a630245df81f9057542c685885f092db1acc2b7812f025225b248fc79704120b3448f53f1963e1b3c58e53ef84124fb616682448927124c1fb53eb893a34d2422c0e3270611e442249a18d661adc55d812713414fa64d0812f12d94dfe07b85d0808b01149bf464188ae19029f3c287051608e28a1c6b722854f96314833b0d614f8e1dc858d08e54cc68be803083cb1adc1a0834503ca4cc4431814ea7c3340c2178f7aa33b006c8ce53df80a202d29eec5a307ce14d247fc8ff00614d6e269935a998f017c66353d993820c0c53c4cc780c2019466353cd83a2072c65b5393841e34729a7ce3f0d994b9e2ca85a1032948ce36382c294a316949c94a3f874e116c91983cc809301249a749b994a228fc11489b8855f0abc18651cd8a12175c1e485f108ae4b9a899d0b70b3a1fbe02c853486eb142c8e6411b8cce0a1c1ba83710d5a046c3f7865e9d934f649e681a31d91038614f80e121be1d8489953db8b4a14ea9ecc1a527994f5e0d2819f1b111a3e25f868ea7ab037403a53d3839e03b438653d189a61a2a766c2eb0529368e2d1853c9b1f363c0d1819f1b45363e6c781a51d9938067008d6e9bf737ec6b14e079aea381c0d08e1c9bff37fc0d08e149c03385c0d08e009bf737ec0d08e0aa79f35b46b18d6f097e08241d2842726dd4f366d0819f1b194f2e51b89df0456273a564c225044e2b22493c04d0469224e49388750456224a9e4c25d1d251d8e0fa87310ec54f1e9e3817302b23a8a9e3d3c9197d3a269e381731d114f260ae8d2ca78f34140ae8cb8a78b086412953c39d4632fc2178e9ca78300a41f953bf888e17429ded17d026d425e8308d1c8d7345b414643538abe1ae41a986bf212e4a4a9ddc4cb24554ee60ae8c96a76f085c8a353b58af606529d9d16d210939960e78e649c4f167471353b1875212ec20553af8182035427e53a780324e9a9d6ca4b21de294a9d5c1e303254ea604480871b15374625c84bf1ba14e9e01683f282b705440ad8d6886130b2c1844449889217429d2c66726414e8e07c84049093045442453a1809604f29cfc0f904054e7626483b3084108b6215822ca7370eb496153758cc64dd2891c0e7224601d29ccc6ab0b260eec96153978b6a4e56265846aa727406c29a53918a32153a9c7c05b1be549ce166927285130a2413f9290a71b19b4186514b81de452a9c5c54722d91c1e02f8706905f024404682bf105d4e2625b854124814e1e07c85d0a70b024417380d8a70712ec1d48408843f0a44146821f0cb14e0608a87eea6ff0e94213852307954dd62ee865a9d130564744488781ce01d22a1c543110e4dd436a8932a6fb178c722537b897e08249b753798caa11b29bbc0d1019e199c34553758da2221a9b9c3170dc540de81b80749c8b199c72253718c4e4ad298dc6c320dd0e160e98384a3c702b498d4f318b3e478a48bc655122d21b63348f309083038443647498882210206fc0df0e913f5e2cb8fd6a4d304343d35033877240ca0a2c061028939d60328e7488a7022c229431f863e0dc2255c25924d112a625586c709514dbe307837f09f54db60269094956f2adc877536b8fae17e29b4c1591d6d4d9e34486cca6cb142c0bf857ea6c704c4877536180b20fc29afd099211643ba9aec6cd05d64bd41ba811b03294d6e17291209d4f055475353598cb64d5e1fc8628a6ab023404984aea6a7052c725854ea6a3052c1a248ffa65a23fa98cc08f011a02f40639318a69f03c405948e9819223a29a6c5090a514d2e2878513033523de06188f6a5db075c0cd52af83920714087845c90cb00c40c592ae8a2f145c1de435ba5da21941ad534984ea0a8a9a3c45713f94d161ae8f60a6870f64288853aa683023c04883769be7024c6f94dbf9b7e3ed46e1829d1ed536fe9a08299053e36fa9a0cdb305363d7a28ad32d0a2a1ac299fc2df05ca196a754c04f214521260ef814e82d7010442441559d5205ac0aa8ccca67b07840cd4d3b805634ea7f2cfaf1aa209747f24df3875a00c26f6cded1c3a32c40ac8df29bdb4cec6f68ccca67705440a98cf0a6730ba414a53378c7e09e2992c3b908d544461a2834103ca053a7f8c2ed04a50d6e1aa835b13a104260848ff122220e12725c4cf083506362cd851d031a4b0c2c94d23a64a392a67dd32d0d6121ae6918cfb10d63d3299ac22504d14cce11290eca6630d14997c1190d613ee67e98f6f05323ee2996c31b265d45ce02a91729a474cb4691532f863a00c295ac2ef04a52e1e2b7857516a9070e0e192a296b34ad45ac8b86a65b098c12a8d0aa657146418e86b0a653169480d8031026614da993c0ad1c214c9675581531a7d2d4e2b48b529a473e244358d22a647016409e52eda5da21941a88a00a64316848ca517d822245f298fc6670d914c7618e8340838707740e1531b8b4e110a98cc20303814c5e106888ca62b3a9406c80a30e09) (ReplayFast.packedGroup 6 0x22346ae4ead80d2356c3e68eaca86f4f3c0078d5f284637446b884cb227a50846b182e50c1e35daa14c0fd01014f3e9e78d5f2852079c6ad53cf801e4f3a5ffc0e901da50c203dc42500f50ab61568bfea86b45b414a543381d6039ca18cd5f001e31faa17c00b1ab54f8e30f825293cb279436c89e082eb05d46ba53cfa79e31fa005c00f00154f3e6ba90d702e607646af4385870a3592920c2ad061d43462c690d127c545468268c7e89a313442105043896a0e9c22d47f5801e357c1fd844b1aea4f3c3fa815d1ab51fd60078d5f067213960ba8d68801f50bc6b784e51aee003c6b38067209e005c9ad400f9aea003c25b8d73089a410a007c0f9057635b48a88d6309ca35dc9db87f524821e5c856800ea85f111444447139f5a106a007c00f0412090c12a87cd1acd003e8ac8d60801750a46af400983aa018400490d52182437c007824a80130024005871291fb1a4447e542da1ae31fa997c117265d42ce8598074a85711046b9542982ba35d2a13c44501015096222861f200a106aa11c017012602f46b8807d089a35cc2228dd11add508603380fb01b1056e19a833f02b6356aa0fc42f1ae9506e0e782cf0fa5064e6ae835f03250b5604482d521a9092685982488c9f099c3278d66a0331dec80c4e6182ee35d26e8cdd101da019425a808b1cc2359c9db941b0f5e43540e78d6b283e50346ba541f8d221b2c6bb4e6187fe39846b680fb01da12d48268d75003208b43d7879327064e2429f8d5b283b079c0a7541b8f264e0c29f941b039a072c6ad88491ab9506e9db8065011612d407687d30f5603b425a8d75045a3984a0cc44b1d514ede16482cb059a0b446b28d63276e35da6e8c4251ada013c6e8541789a635da8abcd6704c603bc1688691231e0c1c14c8d64a2a313946bb80f905de18748a8825289cb455c2728d66a2af0ffc6b684bf0fea35d49208797215a41dc6b0915705c240fa8abcd6305b6183c104824a89cb03e482680f9057635b43fa84bf00ce00740268d6122ae358c0408d75084611349208d730f221e4c34880ef21b61ebc27284752822077426592c3270a18f48038d64a2af0954910860f0f2e42b491f509f80ce44f489f8d6306fe35923fac53f0fea356c0ec909e8feb15046ba478381d201d23b3c04f209d0c262158d74856f1ec46b180ef0f061d9c3fa87930fa212fc032800d0c16463c8a98d6505da455c6b581d51ab60adc19c8d68856f099c1ca8308801b10b43fd9131001a0adc6b8541589964f8a7dbc25504ba358463f87b1219635ca3d8c2db0c1e12fc07786911aa631fc8ac8d751abe503421587af0f621e4c3e8840b0cee0e8c1d4800d0c7a35c4265867908d9374621190a29aa703bc16d825d085a1a3a3cec63d08d91c363e887b08cf307ac0e681cb1ab635748079380856f12dc33c87f50f3a1e4c3d5840b22960e8c00883a508ea0adc6b6467985a21a4425b867a856f0b4434884b727764b0c2c8858d0c7a357415b81d303a235846b58d5b067e358c30782550cee3edc122400d801a0b4434880ef096e01943868d530f0619e423a83a91ae20e8c31e92c286ff162421183ff1ada11142268d6f1ba2183c1d2837f0ff1488630783a5097e1042808cf1d06c91d8e3858399039e1d8a390d2210e42060a764c43d1fd537f605181c8970f2e1c6a3842d20212e1e21284291aa92d665ac8577170d35e67648dfc997b151c10c4ca182c205b40b98dde948b32f4650429d948a0a7414c8d7c948b35e414d8e8092a32c7c4c681311551252e5228951025e252a522c12702522912a09ce611c9d5046a088e5708f635caa08c47d08ee35c2a07cbc109262f12313c4d10c4d4dc635a820f0475189e9b88627005e1082a06c4b70b8610ac274540b803a106aa03c6b3280d5026359835d06b62f5aa03c35d06b6314a249c0550d6a1adc2494ba18f5a1e7c22d4ac580b204fa249c3ad09252ad6359835d06b62fa2524c6b30d6e292455a85510ab62aea55aca490d662b1455a4a498d6a1acc5248ab50aaa2e841148a3294931ad435986b70aa2156c5244ac58aaa2b12a02d0ff09c9500e359835d06b62efaa00c1e30b16065a9ffd3ff03e607bc49f53ff93ee07b44a253fd93a247b44fc458981f60202256c6550959123e247858927754fee00d802f07e9473e2ec91ce9c0f19a49fd48139026381a9fdc5a307ce4d527a0c59d1e814fe600b80270475231636986cf11893f5604680911fa94b6622b92d90af94f4e14e829b1c4548be33690309c03024c048922e9bf302340488e010585115622a8df8a693366c76181a31c11380604680170122009c335823b057d2fae9998beb269132260d18d9c91cf239c7004c8599124f4c642829919154f4e14d829d19f13c96048808f1e4933de3cc93d29197232c36b89369913322467b829f1a2d09ae13583289d9f168c1f38ecf10d94fde04880930025237633583ed11b94fd616293f381ea02c29d1c5e1046221b241dc6b510750dbe1b786b0a42b1b3c55350e78d6a1acc31d4f3780b608ea5e8c19d10892b0607480e71899091e1048259048d29265c58229144527664ec8ac1044e2922540c05b1e6e0fd24d0d0e7150208945164485890a47c42fc496d8d3e0c920b7c6b302de05a44b6835d181125b64b6856f0aea05b40b4816f134203e45e88ab5242a)) (q (ReplayFast.packedGroup 6 0x59c63f8d750f9a50ea184c4fd0b3e140213ec06700d250b2125c10321d5056e85492188007000c12140b7816e002e6ad800b285902de01683091aee0dfc05b84d11add02de12583091aee0bbc6b180b705d6359400c80c305ca359c0ad9140830f080c6af415b84ba454205bc24b061235dc1778d6300c604546ae82f11ad60bac6b28361041a0b946b39433016e035c043815b020e00b439c90df21b61c7c86a827d030e12ec31e833e86ff0c246bb8119022e5132184c24b0612359c16f82e11aca358c1c0873906fe182c90c437f87021ce412583091ace0b846b18063022a357416f8d65041a02dc043815b0c9e442c2088d6f09f60dfc0388c7e8823092c1848d6705c2358c03180b7022a3574043815b0702193c8858bff1ae6035c01691c2870304546ae824b0612359c1718d6b05be35941b082e11ac6083405b80d702b6041c01690db0e3e09f40c3863d0c7e0cfe2bd84731ae10c2612580d70232045c0168bcd0612358c19f8d6f2862052c210433f822a357412583091ac60bb46b582e71aca0d8405b9433010e056c19f8c7f00be12fc384877f067235a41ca8380867f092c06191c68613092c0618019061209747db8c7f0ffe35ba184c02d067e12e425f8d73061235ba19fc063286602dc12581151aba021c08c811702b600b400c90f10eca42b419f8d6b082231fc0078d5f100a1a447bf8d72882302dc08a8d5d010e056c12580d7005a10446b7860f102910462a684210832182c2118702867f035c1748d65041a13ec19f8d6e816f092c06b80c3022a357408c811702b600b400f8025016e072c0e98d5f1ad62004007880705da35dc63f8d671ac6097419f8d6f070b507c347433f979a0cfa125c119022e00b45e68385049635bc19fc54d0c410c262a69440849713246bb824b004a007c9e7838501b2036c19f8d63022a35740ad860f097e0c246af81cb08210c2606d800f21920c243478c7e8c4341942104411810e2052125c025003e0e141258d6b067e358c08c8117005a2f342088d6f1022111463f8d7504ba359c403943a882300949e78385049635ac19f8d63099235dc7db8d6728421042264c24b09671b2c6b54411899231fa1c2c38517fe10421c2c4b3049635ac19f8d63022a35740ad83850396357c26984cf098a003c6bb8d6f1ae631fc30783090dba132612f9444870b12cc062833f1ac6018c08a8d5d010e056c00c90f121aa42b43c984d31aee188426484c11ade35cc3078385002213ec7db83111acd0e1625980c508161fec1c24621822a3574043815b09660cfc6b1806309a635dc86a8793018a00646b884cf098a35bc6b9860f075244c4205838598fe108c03e424b8496134c1258119022e2f348d7802d0496189408a8d5d067e358c08b81190e9a18843bf837b00561e041cb83848f03018c5e6863d0d62194c98b8d648e9b2f342688d6f0f0212ec6b844d18a9a1342310c24b0c4a04546ae81d3067e358c03180870232045c0ad8bcd0e121d3425b84b51ade35c42a6862127391d3601681170232092c08a8d5d03a6021c0ad833f1ac6018c3128709004a007c9e784b301b21cf41bd802b179a35cc8aa80fd1ace31fc12e874d1ade12ec6b887810c16241c6b28655072d1e0634586510d611d365e68621285648c2312c01f004a4f3c06d8bff01b2131c6b9424b803e00949e7824b01b62ffc06c8411898a35ca125cd77022a35740e9833f1ac6018c043815b0c4a193c86a8793049614fc2a68d6f0c1e488442b84111ada108c00888171d5201cc63f424b8c9e00b48ee8d6f067e358c3078063022a3574043815b03a643c4856837b0232045c00c802b179a486412588150d6235941048fb7241635846b385dd27ce43f2327c117022a12fc25e8d6f1ae241e49ce46259aee04546ae81d306f60cfc6b18063010e046408b815b020e00b40158bcd0d62178c1cb8d65041a0d84312827d0c7e35c432787092176061c2bd905c8c9f045c08a802d003e00949e784b3097212fc2368d731ade24b483c8efa8c4b021c0ad81070e9a436c85d910b030e12fc25e857b1ade41cc6b8439786e60a5219fc1151aba021c08c811702b62f3419f83390d6235ac6b481d30c4a35bc0329147289e178c6bb9451119a12fc6b283610c9e43c43c09185072a0e5c6b3903f1abd193e4668d650032007c01293cf01b62ffc06c904d1ae6130463f8d710c9e18fc4f44625822e04645e686b10056189412954318c4a1ac28a3c02b04a5056ea2391471aee0b746b5833f066a356c6b4815b02be50c2835c14720d64e0aa28c31d022a0cfc1b95147a88e0b240159146a89f188c358544d979a46baa23cd6305b235ac1668d67279e00941649447284231fc00f88072897357ca24c1731ae9511e6b182db282d511619b8d68a8874f3c0a75437a8862f3465e4ba1897213546b89411286e18fc1d38ba0a88700bc8ee544188823bea93dc31b24f64a0a82bc2e520ad50fe25c82dd21a950f66b581cf1abe03fc6b581d51ab6074c6ae8115039e357c9e78333029e080c1b885ab033550ee0b98d5e855b0b7c156543984ba221aa1bcbff09aa35c4a0884b509c543ae17290eaa3470ae48d1533785ae4cda756cead21f743ec6b14eada86e31fc30584b717fe01949e7860f1aee134c172868b0d9618f46b58ead227e03646b2808f041a) (ReplayFast.packedGroup 6 0xe0018d73001a03960b38d76801b003c63f80e5001a358c166825d28660e12001c3fb01ca00346b182cd001e31fc12e9433279e354c268842d096e35dc0c98d6501220bac06c80691ab609f440c805f21aa1c1c86f800284fb07542594193801a358c0078c7f01ca354c6bb81930965082e2c58194832700346b1820d011212dc0078c7f01ca0b3412e943300be42bc25b800f18fe10b4072800d1ac60b3412e80b7279e07546ad82430e8242e43779439000a053c29f8fa0801b003417782ed0d99061e044805f0072098c14c820b00ea1bbc37a90e50eca401c13b815b060a0df433a87d282e3016c303823a801b01ac0729433001e31fc02f93cf001a35cc8618d710116061c6b7817109760ea4131826702ce35846b48d7722a60cd419c82d10c1635ac6ad81d521aa1e4ca0f840a830f00346b9806b279e130c06c80290c3e11048fc4171801a35cc03580e5001e31fc9e784c5270a03646b281671aee18fc0c3842302e235848a98e0110a5061e0078c7f283e20f2006c0e5001e31fc0c38d6f096e064c305861d1aee0b44348800d04fa098c6b082b70cf509f6a19800f18fe0c4c0198005007600e43fd8d6d1ac21e5c303820f0eca08e414b8306801b003c63f86ef0f1e00320c9c1871ade039417a800f18fe4f3c8a98d610072098c18986f50eca455ca0b920482b70b2c0c940e59ace03940ad8d6305c2061e30f84c882b709f46b98d6701ca01b49e782d702b612e425a8d771ae20b9404980d882b70b541568d6505a602240078c7f04fa35cc5ff8d67030e017c0ad42d5855a003c63f82d504be35a46b38e8f28790b5e6b384cf01c90ab60078c7f05aa09641568d6085ab359c072806d279e0b54267913e85ab0b546b4827d1ae6359c072806d030e4f3c6b2890721be0c2416b84cf01b10b5e6b2809310a20b5c6b843099aca02245ff800f18fe017c17282e31aee35aca1e943e85af185c30d86611aee18fc42942d5801e0e02156c39f1acd09f66b380e5098611040b38d77279e01b489f8d6505ae0c243a48475030e0dac245849b1ae235b425e863f074e116c3d187d10cf9039687d82d50c9e35bc0078c7f088635c42438d6d085235bc32782d5088635c42438d6d074a059c6bb84bf030e003c63f805f08160ab43c991ff0d1e0c446b58d5f05be039413e4487888e121c27e468f85aa003c63f93cf179a096418691a31ac1110e6b782d502ce35dc25f8187075210ec205879121b60c4418682df052e35941069336855b12fc9b7937b041a35841568d648877003ca0f8c7e85ab0b5433c8d6485ab0b546b88d6f1ae643ec1378187001e31fc8988797215a1e4486d820d05a6241c372825f229a35a46bb943d266e0b8c88d42d59ade35cc25b800f18fe10b45ff864f030e017c9e78093227a358c33c8d6505a61b7412f8311229a35a41718d771ad650f416a90df0ff10e7e16f924086d72f343644313885a1e0a0c3c36b1ac6182c8a68d770c1e35bc0c38313073e35cc3a4843b09860c341848442873f0e7c33cc2df06210e7e8a68d7706d6358c3078d6f0c16061c1898d71001e31fc6b2839f1ada44ec327c0d706210e7e31f84d5097a00ec2199411147e17bc31b4187884645346bb8441087a35b426793cf00da44fc6b2800f18fe35d43058187073e4e720c3cd73279e2e842df85c3030d189617186cc86d70b841b591df1ae50dae305836b1d5a35ba1b5c2e10991091e12381cf807242ca0c9c299060d05d603e90052815003ea17800f21c635ca007c4e5001e357c05b93cf179a05d40e781cb1ad635742a68d6f1ba235c426586790b2211ac0cd836b243905d60078d5f279e05d46b380fb2846064c3128d770996427a0c9c00f1abe35c46e881931add189626682e52841139605b9442832705d46b380fb284d05d60078bcd032635bc2728d6902ea357a272c445010215c485180c50a960ccc00e88108327064ca0c8d6c83270e94212800f1abe12dc9db8bff1aea170c2728065001e357c05b93cf029e0cdc29f8d6b08120e643ca87930e621dfc86a81f50e8e021c0ce81928c43013485144fb896e10948d244d19ade03146b184d11ac2134c6bb8d5318fe1fd404044d18f62505a264d43727c5104601c80db02e601d46af826301fe359a1cfc54d21ad0e562ee860882e300e416894330d1e01d46b186ef00d643940b8427d9aca073c16a4171a79e0b44803868f1aca4e146b14167872a03f463f81671ace05c413e944a872b35d40b881671ace47d463f943b04fb131c9e7800f020231fc13e825d067e358a13ecd75020250cc2638395073e359437790e50e2a358c177827c873f003c63f8101098e02dc9e78bcd073e01d486b8033007600e40a78d6d1ac20ccc223860718f21cea1cfc435085e35b46b7861b22750e560078c7f0202131c04882eb22be435a0b8cd6902e211341c0ce6118fd09f69e7806b0c3a4e148a9868b1aca358431e900682e3059c26a827d219203f46b4817118fd09f66b48d67098e4f3c6ba839504fa03640488d650702358c30e868b208a13221c0cd6904b635d48a08411073e357c007838089934fdc319441184b60b34a198410872b50cc16482f105d60bbc6b58d651ac60e5412d91410823437c3b0830505323584865838182ee31fa1bfc3ab1d910cfe177861d240905c60b88d5e82cf))) (q (q (ReplayFast.packedGroup 6 0x19ea833c4bf081d19ee25c82d10d2219ea5c8c63f172141562a7884f0d5e23fa818c2fb06062a42815c4b508f2138c87f809c92730c0c17f8938a053167429e5019a03614ea80ac3a51ff9403619a8d7e91ff4b2447f500b82a2390a802c6cf13fd3ff603284bf21a53f2e7f88fbfa56a1b3275cc50b16252b963678ae49b033ff43488fd29aff1874366464f9afe193c6c0847d1d7128969898acc8acf15542b38a249f6f02240458fc89f4306c436449cf947a273c17f8a009eff00f40d190aa89d312e434884e89ebb043487a814e9e93477c06b85009e3707742e84f118a624152722c5d90ce64b62562d267158a1822321c38b2516190c3664cb58022133472242d3841a0b4c13c41cda79a33440e68cb49d9705847a44e6582c23c6a731ce6303a207340ea8eca9cc7398c0e581d31cdd398e7328e629dfb01d45be803700053bee266937882eb1114a12861f005e05d4061825298c301ec63080428c8f0244323489d8072096444e4ec9885a49ca6d8cf5d1b620a6c7b445f58baa08a42fa4eafa21e1afa756d41d06913a9e033804b266123f625c88fc9d2b4f4c0014e8f81120b2c86a45018206140273fd0f704d939e61149169110539d606280d503f53986342865a9c730e449b34e018cfa18a26f5d3dd0d5621b2441c34d11050f761ee86389bd305fc87787690ee21dd43968365073a42626e8d0ef0ee21cb40f790989b2f1b5c5764d7b8daa2cd26bbc6d7135d35d61d585b9083535ce33f87349ae34cb401885eb10c535be00b93c09adb049c4bd46e781c61b9a6b5c98b024e2a9a6b4c4cd08d5329e65381611bd5359e65081692771359604682be9ac7009409b4d61842a08ea09fc02d003a04fa6afce4b109d20660bf936321162062340c6810e690bb61148730856f0adc17692709abb11047f54d5ba0fe2b12373c4790dcd350e2868fec8dcf12d4373472b884601d20d3c1a70e561ca43b6908d25de0c9a578c6d715e13506926908e955348545544abba7d204a40938aba873f0c5c1cf4cc18666153a54acae712f204c454a49ad887a18224c4c989167a07b44d64ca5a36e0caa63fc6a90d5e50d219dc33b0d9931e69d58592902b178c40a49e98f4627a25ffc0ed28192f360ee91d4974312e48a548b3897622ca5c8c4772085131e08184c680f712dc03d4b87820646ca5bfc5a325e12df601a93d4891b06e42464b71810a4ea25adc50d22652d5607b93ea917322e431d4b53871a4d72565c06726d905162128144958f095473a431f842e0c7a084c1d302112ae62d28efc954b055c99d48e386364a0a050c0a111c528fe1d583b50a75286e11b823b042248ca508c057212928262cf85d080c301840ea90f08417078c08781b50415280e17586551c610ab61568b87085e10ac2138d44855b0ab450184350862352a501d00b086e3502156c2ad201926260f781f313110ec61d886c093d348bc948499f849e0882429c853159524b60a7810d0232497a433c66d2285214e36b8aa490a30e4436642ad855a405241ec2150bfe347240cc131034d1fee2f991d10ff5131e263850081c309540704817844a089c56348158cfe1cd4330866707f120162f185e7052920065a98b5b16aa15845be468f8b4614d214ec68f053a35ea3ffc0ff04051fee18b832a8ff308a43fad16906591ec630186368763143479d853500b20fcc1d883ab0a9e0ccc43147a38cca40c21cac66307291e5694385f28f0708ac3eb876b12da17ca3c0c55120511d8671c8b57078a2dc23a6c15902ba32523a4c127025e25fa3a3d2850bda422400d81368d47175435d86a28e630c5c4334715a6b61b321c0c4cb07011c0e6a284791a85193e6bf8eae89cb13943278a108dbb016468083f48d1f025414e8e7f053e3a5233ecfad083119d606191908c9f286c27283c3141115d614f829b1eb113965018a1a89a340ec22784c1898211aa264c0d5229d12f602b8053038d080605e80c7040112ce087819489370144843448d81e6122e02880b0890f3eb420e447f845249e222dc02f051a0a4c17590d8875308a41d4832c8887110c22d8ce304b23c4222dc26304aa3382221cf0519be0974781443b86da1d42208d2e70d910fee1f48d96875347442fa439f84523efa1c2c66d058d0e061d6847286d70dac094812f12d50dae4cf812715710c1673c83050ade15d45be43098126132c88e4307936e049c56643059cf22e4473c856916fd0b5e0f1819a85ab0c64820400d9d4e003416a8de902da330216ac16102ae329215bc6af06850ab65c384331a99091633684fc82cf115c23f837482c714349ee415587b6368a05bc66b0c11004633382870cbd003e3369326801b05540b1817724b9002e2468fcb003a40aa001c00b0006003407f8d5f001e512463f400d89ca00342a68d6e801b359c1568d63059a003c63f825d09ca14fc05b86ef0f1e42e421d8167001a0914008840c82cf139429f80b70dde1e3c21d8d67055a358c166800f18fe097485c8d73096e10240088242816f003c63f8d67055a358c12e84e50006036c05f80bd016e2f342a48d75085e104403a8d610076059c83090191ad90ab60078c7f067239846b4427d875610620c9c03b08661e0a0b3c00f18fe05dc1998d688007003c63f800321ad039630d91188007000c6b780b7279e419a006c60f01c9) (ReplayFast.packedGroup 6 0x1f6c3b98794819b228c31d80cd10ae20641958b03155a1b645b28317069e44a4430c5af16b90cae43086d70676295454b822b062e04bc19587710f7a21bc2d78af6903322ec359922f11ae2c0c556898f069e07b440c49059606236e36c8b6491af19b4359902306771b5419d48d38cda02b4162481588ae3af2066c0cd11a62bca066c8bb112a03348e688a2819b03345b686d716010cee36b8afa819b0cec35386ab0d5e18ec83c86370cfe35cc40a91871b06033433390851f5a4e2c26788ea91a71b5c5a8463382fe025c6c343bb80564b5a19dc3bb0d8e18cc31b85e31ae640ec19d48558dae2da2319c3bb0d8a1b1c31985e30cfe35cc366903b27c90eee42a903b0c76132c23583bb0c6e0cee35986b10cfe0cec314485590aa360c31b485590aa234c35986cd0c961b22469c855230e18ca45dcb61116f1b5c57c48a396ae1b5c57a489596d2218636b8afc90af2b7c36b8ace89fb03dc27e485585d2215436186670d7121568ca86c90d4a196433f863290630fb4909853a8e4302d48f4805307291c5e99f91088e071ac433cc0151805191633f937c8a870f2457a438d871a100634286cc87974bb40e4438f87aa1a3a180c48d037204dc09d811321390b4e1b68196847303fc33c40d1821a053a067d32f029d03362f1866726ae198205fc703191901ae1d283ca80d309545dd40679a26340c12a8d2a80bb38b465182591c45008e3228f531f1a098c6884021812e0aaa00fc5971e89005642a838f1062033c06680bf00d2019c00a8021003e150c02e82d301a237b40fd903f06020c0c011823900d61004317932112524ddc45b440180ba00841c78855003e0b4c068806700d237b441880cf207e0c04181889480d70174010838f10aa007c16980d1019e01a40338ded207e0c040358cb704ba054c71a430180d2019c69682f7a5c2390a169c05d10aa019c1698d05114632b469642d385a6215412e8cad11ad0b4e02e8855019e01ac9308f57207e228c7c8405d90aa033c43088bb207e017446b825d04c6234a02ec0cf10c2215445d903f00d601a4033805d197e01b665d825519710176067886110aa033445d88db207e02fc0fd81b9035a06742a1883100da01ac033805d05a634246878cd5190e234c18082f7010e07448b386f90fa612dc2e6926c85a7033c4308855019a22ec46d903f017e07ec0dc81ad033a01b4033890504aa349c66b854102160744033806d1a4e215420081470e4241ac387871706be191486d871f0f32061442b857b1a5e249448b863d190a0b4c68b4905819e218442a80cd1176236c81f80bf03f606b42a1883100da019c67f8cf919a6150418082f7010e074408590c1096e173468148db90aa033c0348067120a338c81f88db04aa49aa671c16d02c209646f04c8b82da05846f348db80d2019c93248bb8042007c00a823b0047008c1c74861803e0e3c0348067004221840688d6711752186656885500d601a4033830b88864f1c0b9815d1d12095465d40d19a3a008e318835c803f150c65680d110aa100441880cd017e01b403480670046005400f9403061621840fd85a111b60c0c65f8d2702ae328c0dc85cd191634ac364922f0f1619ac1f98d2490c32154033801f080220c403488db060640d2185c85500ce007c200883110c234b200fc0d110aa0e3c00f8021061632dc0a98ce311ae390c8928d1d10ee0d72671c855080221844184cb780d601a49e48ea28617034442a840110620c2c430c30311b50c2e0b0817302da0e3c034802111ae379c7368d1d196e0d72068c8551062033c05f806900ce0c2c43082fb278e0344463cce31cda058479440d1918e2154418886105f602fc067830b019a01b40348067004207ec0ce80d10fee06b40dc88d71a5a321465f8d2719ae0a342a0835f0e41235e42a806b11ae05847b582591f21235e03580691d02235612c8e8a918f2154418886105f602fc067830b080201a40338015004208e446a822719f23a040b08f6a81a3033405f80d103f511b66428dbf02c20a72068c8c7071e218405f80cf06160344034806700460054010835d0c564c843348663016611b4147868b11ae379464248c7906210043029321118d32de06680bf040621dc0fd496d86921abc2a74933a1721bbca1c48e18af611aa463c6d311c123063359142917701a40338ca1196e055c64d48b780d6019c92d8d14914701ac033826304aa345242ec7d70ed625b442e48958da624ca1c2c0ad070921de335932090ab20c436b8854871f20c43699045071d20c641888a2906b34949238d2c84b7096c67c4831912a231c43b80cf017e01ac0338015004220d41888631047620c443548958d9e230243bc8c111461b3c463883510ee18c445b4877a15a22ec2ea85ef069621dc7c5885d0fbe1dcc876924b112942b645186cf0c5e231a855c5e30cfe18a2854c2631a29427e02c92bca133143c80e50958cb2197c17586b898ff0ba463f4da98b4a14f24ecc6b722fa14c450849a19342276222ad09508a9067e0cf81a30342386a0cfc003033e36a284ad349034a067c6c3508b8b2a167428f4b6f812e000a582cb6f16061b3c5824b6f8da61b5c5b750738b2241ca6c9c0850116364a843c6b120f316342659324a0e70b541b8819a919723144654b45968a1b5c5d5470d8da22e7a274c4e90e1a)) (q (ReplayFast.packedGroup 6 0x89c52050d5a6123762734c5bb1cd140de33a88a292cb07b44b24eb386560a0c921498b931607cc4d749ab935607b47598b389eff0ed429a4f118bb6435275ec3891d7924962d389249aeb038c7bf43b99aea4bfa116c4cb077103b6076822c85a714c487841e183c20b4a6c9c3af1e212f360808bcc831b00b40c64c7f810e364a1b4c36918fd2dfe2888b7e81c30b34070503380be40da5a9c02d2065061e165818691fb0b4447e4ac781a62d4a0a2c0e3028900fe01f8ac6a1a303aca0d43b987724342004c2d90011091e12c82468ec703ac3b1422d896e08b28aac25d24e5229e95688a6a2a31b4c3678b430f0629924d5c98503e626aa4b2c1f312c90d663678358a29f1b4459e514b80b20fda8a4c6b10ef614c49b051478b5e37628a0c5d106093ae675c8b10a27f270417f89f0a24745149d84ec5859a448a6fdc5bb01b132266fd93d719123b1286cc6ab21b224aa274c0ef09d12d565aa82c6a27b19b472d51338d6a19a481151258da627fa890c84905aa0d2256dc6d315b5406e367901aa23b4dd4009868308d543ae8c790eaa23745f409c510f80a6015c0e450ff927e27840bf89f4a1fb079c1a450fb806224ac96450f792f61b341778348a12314649a94d799af2424286fc3d921bd43c60899322a1d7094c17082c08acf030c06b84fe8ab7159c2ad50df8bb60fb450c50db8d7a0d6a845d08b0ba1436609993daa1af463c95a865a9e5f0fb44954e479a72391c0b28f2ea1ab177c6af50d38bb24b62864d08922f9430e844932aa1830f44671421f843e1972857c6b70d6142b635b850f0d61427e3f7803094331adc1958cfa8ab7285c2ad8a18a0d70e4406c506980a20b1a1c3c3870712036257dc31915f60dca82bc2c11e1e0b0a3f7c7ef0a6d415636385d0a06b2124439501f821e06621acc6d3154d0d561ac8355154d406e369898a9bcb052c6f24af995f243ba80cc31907160d242d98849029e0de4015920a9f771b3c3698b429f1b27647c5c5b30b553dce18c928d07163d4e42483488d0f1a2434380d88e1b1b3c3864d819b023fea7a2c509258e43ba755c0ad0b4e07125a8cb51015a394246bceab1a7e0564799473591ae1cd2787c05304753c168b682929d7b0c640f183729d4b24441a44d6da402160a57cc17f233525ee9e886cc912b199472d40cd8676225406685af0c6e0c641c586cd0b6618744968348912b3a94567889512f62a5c6b68b05208a0d2c8778769211a0cec56785af0b5a2bdc9b28af89d4b0cec5829045069622542d686d715be263c5568b611d1707b4093935e9d131b1c1634e6d8c8e1b32734c5b901b139462d28fbb0a6e144c1e54e2d9d12495478781611cd132a618b92de817f02fc654847708fa32425b4c5b303350f2e1e581c696a316947dd85370a7a144c28883f31ca201541e54895912a0cea0c4c31907160624979929895fb0c4415f4895912a03348a185a50d6e16b42d78afd16d22d745b0892516a238b45d88b6c9c5b175c1ba8cad0f952bf606688952286169435b86d715fa249460185ad15f2169435b892515e616bc57b850b2286199c58085d7114a4b626fcc99d01b221fc8a489d8937b13b44ec48a58ce24bea44ac33b112a2c1406685ad0b5e41141a58e2d159e22945818a970b6216cc49686371c7226f44f68df910fe17dc1148a55046e0c3474482fd1e0938b606685af0b5a22542d885b3125a1b5c46f8aad0c6e38e45058df913b221fc06c822914da08dc18680fd1d120bec7824df999aa1d7481f8df8937b16946d48e2d077e1cc4176822b13790cee19d89049ca3427c1f94e3f8582475c1624e018d561abc7004e2d933a33526f9c29f137927662d08928802b00544ec4de7802a4062323c0150c8d379600a905491ff005447f4d71802a35c2508c01514211c5600a87148613005418445e5802a17926e2c01523b5361e00a90c29b0700549c7424b802a092a6b3c01520ad33ee00a8cfa925700544954d2f802a4d3a528c01514a1229e00a88a69a2f00549ad4865802a2192688c0151be5145600a851499c7005499444ed802a13b266bc0152659335600a9314864300541904ab9802a2ae2669c01523ed32de00a9120981f00548344807802a201a451c0151b8921fe00a8ea490ab00546074847802a38fa3b0c01522a9036600a80d88b57005480f4031802a00c2195c01520350336451876116060cec3b08afd160a033442a8a9712f604c457e86b30b56167c2d7904715ee2954437822b065516ae54b8afd019a2bcc1e485ab0f761f6c4238aff23262c04322887f14a921569908bb10d6616844928af3160247342d68af88b5725ec09491c10a522bdc28485ab15f11d8646d8855160a1acc36b8b69131e2ab409887610b3e411c2d78a6d16ba08ac430c86f069e34c23b0c8550dae2da41f7876110c2263c55681310276155c7284cad8fd6190a652c17b2519215642a88db8dae236a643c3350c5121560668b052642215436b8bb10d6616844928b5116da47342d68b60980719bc5d8c38b25162d9632586cc95f721241a14929802a4c02492d0470f462ec246bd05f0c5122ee2ea86bb25d5033606688bb160616b446d48bb819a16b419d48839ee64bf2351c7730d45215e44191d123512066284812f194a149a3dfc2951d9a0ba436647958bc64d62195c7bb0f7e) (q (ReplayFast.packedGroup 6 0x4a041498fb914c9176633183951fa619fc27c8b59061a0d747548ffb1b0234e426d8a0a856f436c15b930e831b0f641f691b519ae063449590ac87cb0cbc3664345a4b6191a15bcab70d7a16842d992830b5e0f941f08f411fda03441ae86af056e0d14129802712510f962d78a6b07ca16bc2d986b51882202481a85ad0d9e24bc369920915b63ae455385d9168d3d4e18c8f5306e5406e071902a956f436c55b92a70ac52ade35e8dd920364a9c35a85b3206a1b3c369920915b62a9c6b58ab6a06b0c641c590f7206a033a80dd299203544160289104a0374a9c86d901aa54f1af48a3501b94d61b3c80d86d3163a1afc553529b8d96184683c865887cb17741ca93f70d6a4a0c1f283d319ae4a6c35890790c214a6e35e928306ba4fdc1ca83e507a6335c2ee86b50b6616bc0678342a4f73d446878cfea2af1aac8ab93daa05b09543be50178a1a0f649a98f0587da0f6476b4ecd8b4a006409a83ca958b45f456248cda57e0fc41d783ab202e2334766862886a70c5c1a9499f8636267a149c23f0f120a4c148902d1e0a087406b927b0692152c7004a178a1a3cec3f7928526a604da1a3d31d283a0d1a502c6630d6a4c22487ca050abe285a35fc1310d32243c35f4fd38b6235cc2d6922a9edf03ec1634d399ede34e41318fd2a5331af46ec86630d6a3fda6e9c29f1ba5441634e848b01860a52752cea506e5050624f9105028115de36785770ade2d5a943d18f25354a0e35e86388c231b2c3ad44bd897a0f2c029861095db0e2c4bd49cf95da273a938c08d1eae49c293cc6d7141549ce02d8f42909f185c42752719b7e20ba7dfc20f0ffa3efa936d0b521c612a2935c54906911bb628486ec851b0a341494afd8122023405e80c915f9499e01380290bd9498e069839312f549861c9906a82930e4c0a4834885e70e44179525da16a41dc161525b81824a9a92ac56723bd40c636b89ba9b5f222487185d08893013c82784489a4f11f423b8dae9a1f3d4468782551a4d1cd62f1873495db40c45a7903115d9471e2f1867f20ca18a232ecbaf0cb9470e1eb91c29d0b418474244bd897a4b025d7c6850d0603623cac6630cfe1e525a4d16d0f7d2bb617e8a6693331b64518499784de114400945078a0e265c28589988f2b1d6c3ca862d20bd28ce5a48bae934716ac2e845078a12141c4d14a298d9e1b4457646dba38e1b6a49cd2010c690f761ee83948ab724e449f45518ab628cc51485511445130627884c0a10f199c2f190871ae5493636a8b2a95e32bc456e44638806118a8f2d24d16f52e7e8f286d70db22e7a8f2cb390daa2d0a842c65f0cb21a1487c5023a83a0d0a6ffd1e50d99363e6c78dff00052d2636b8b48925316ac4944ddd891a126c2e84401a05a08fc366428d851a42142004dc38cb619742f4846a9b77078c0cb4d539bba370c64a8ddb1ba6354c6dd431380720c4a710ce951c41210e3bd884291ff19e447f5003889614d24aac1f312a9184e2ea861295b71b3c56d45638d9e1b4c2b18b2a9cdf1994811495583da25524d8d0031cde07cc4d84e6fa0062632673cce702e605746614ce799ce058473752439c9a02fc0a9864e990b0a740a98c84a0a7490c64a4c799e3607ec2e847e19a22414a340c5e30d0243e432f4611879602cc060819a88c7175430887e10be50ef635783bc88b717a422d84628d3b4fd4160446796fe165c92a8c7908ce1a72804c4f10cca0812801c1ef03da2d0269fd0091a7e10b48015255805a165c2348c7888c7118c8e5524d87922e32925c2bf058e199ca1a5243a486376a726d411282639327f0c5e310c5327664e8255193d136e7f084db09c2284a7f0ca3109ba283a6c2cd2d1fce10b47f0474d9b0a1d346d55247866e047a2acc2210c8e18a2273c4e70ab1490e21b842d1ba5446682f91190eb542a68548d0a9d27016c1f941778b4612ba0afc15f1f3a0584746415f82ee057c7494d0d9a1e109c6864ff58cfe1e522accff50ab234e2854cf97085a3e6a7c8c2eb05193d5e7ab92631a0a09747b54f579f2242a47ab524180b2446a919cd051f0210b47be523180b20fd217bd22104ba0bda910ce3502a63a4a90ec3ef05593ea67d48d130856343a7d4c42f086e3ea27a5cf4b1a29486668a8fab085a3ec25d3c6cf0da22e9a895d08114f93d2e7d384291f55099e89581fc84bf099c132825f1e95347e01b8035000518fe6ab8d4f0c7e347a69bc435085e1b841318f749a67133c13e44e789ce34dc2158d3289cf10bc27352018cd2396a1dec6ad07793fbe9008fee83cb093c0f2521585ca1a2a900cd3908523fd286cc74304d93b5e4958cd710c53b3e1f68135003d379e70383e721b11b6e7678e0707ce168c33493431dae014c6f393a3015e031407b84730db5431678d90c4a3f311dc23e8dd68bb317649b951f78122023405e80c906220b0a8fac6ab0a7147b6048808d0589476e00e84728a870f142a151d59d9a0da43664eb9a5f23ae28e3c3e7003d470e334885aa38316740aa8fe9213a0f6c2788e5b0a223c6c2e8931b20ba12a28dbc6bd0d9e451c59551a583de297a8d1c1ed1315466e17d8a7ca3271ad43359308a3230bf452d5185870a08e44694d29858a34a41634883963a220c58651698102485c2fb92dca2bf006c8515157826a04cc4954ec584ba3b12878d1ed27fa) (ReplayFast.packedGroup 6 0x21c37d86df22ce35d410392331b0635420c1c1d1198e1c3c388871f0df63a3c0c1809922ce38f41af829721f248ca1e5c42b11ea32aa11cc0031fde3252110ccdd085633620fbc5a50a7a18bc315899d0d5e07dc82d830d0472201c1b88b5083ef18bc7b2862b133a14443b3832b07e60f2c5e685a50c561444289850d0a1e1abc35581f7245a08821e5c21123d608da110d1850442187410b905925220f2a110c8eb04420bac1488665095907de3178f650d5e1aac0fb81f910ce08dc12785589ecb144428686fe8ecf1434315862f0ece016c2d286ab0d6e3d945a882bf038e0db44248d7f0b9d3d9631780cd0c16077482280cf179a3d9481a8d8520a6404c80692189ecb033481a923296872d0c4fc82fd14c133e667c8f65085e3daa8c8ca7f05f628aa4cec0c7017a080c06380bd0b3a26740fd518b8b6216cc71c80d8a003167435b9001238108ce11982310061104635684108a2b14540a7432186420de28abc2ef0c3a4f12468c2cd11a1424e23e8a23884a1bf43c68793074a13ec1e6860b1445090e104825501c20b3412150138412038412a93ec9f5707240e2810f274136064d081f3154736049fe8aa3044a29824c5c6c7058a0b1c16f925890d7262c0f791a3167d095e12b886a9ea3016c02a8d2885234a441484e9d90223a6e2a3867c9d03151c40845018a020b1a73ec54920c137b68ce81709b3f03f407884a89a1f02248f34cbb8776418265cc489260d235646a8d9f197209546878541197532e667f85411971367e7a8826304ba39f2650c16d095605846f14aa59bda32846cf8aa52025367e65093b9193535f67d582551ef9339e673830305fa2962673ca7905f62c7265fccbf1d3a3a846be878b1d3532fe0ae8d9e91ab424c2a08e8111aa32fa46bcce711ad3c9e2278f21899e4b4a6cfcf271b3e3c843c58f2286170c2c7ab428185020b1215cc2b906193a664ae8303129938f671e8d2102a63a6281ac5611f8a40d48a9d091138627cc17f8a26a12342448c88b2a9f8b05b421b81611be13f066908fc508523f0239ac67f0e69349669b9093084e34928a6c62b0199416e06b91349a47032405e831099874fdc4bd4ca79a46329c0b6815719851ffe82d87fea223444c2355105a16a3dbc04050f181fa4e1a86bc32b0a71431e36b92a8a18310ac69550939a1e3d92848c303233540d6651815727853fbe0ab8c80928b1b644a2490192023fba03cc03d00f140ae3c580028d470c5c35190eea04f364c227411f823e1c0a769ced305f6424a769c9c905fe28d2512d019200a3fb21aac355144936566c788e7084a067e0cf8ed3033e365470250239b1e204c21388e6a03319ac2f082310c11401635588dd06553fee94292369fa741844874fc78d6648ba7dcc50f0d6e492411a4f2f9e5e455a74ac5fd22ad28c610790d687af0f5c1f58cd6944717bc31a49d78262288a40cca3106b50d5e18b8818869f0d3c1a88357153d0d3e4fa834f13ad38de36c89fc8ffb0c0c17d8a4a84bf214c114825e85271ff414989cc8ffb089c11589dc868744443fe91530686034c0a74d098d5e0c6c18e87ef0a6e294409b4a3186964112132c265146233d636b89f684cb1b6436a89fe84c31b644d0425f90a608ac4e5425b80063a5414f8e3684af095c12f825b19e9095e130825704ca342251fd285147d3d06015831b20453b3618e93509d93033c844814e88e3444c2384ebd82661c0a757ca51026a0f8c9ed4e97826e007a231c22b08c52a8636b8aa09c8f1f5c7ff43e9871e338c1f481350a7937e686383f30a712bb618c931125ea2bb2503c5e91abd243e8b6869c8ad7015c11e4555921e15542b58a069b0317bc8784d6581fa12c269cc0a71d9934d61e383c5160d21ee1c5887a99ef02446b24a51a182294265ac04f07e92d7e74b819a96b3284457dc02f16bd29ae5358864956f111c29a4a6b8516229a2b7c56f0d7d278e8138fec933f1e1c8c54929801a1a5c7dd4883a20a34a2439c5b3175e1b342d8906a8d2f436c34b4529879214a234bc6bd0d2e220c6ec8ebd07161adc18c85ad1252497c35884b310e524a61c5831921320dca441c6cf0da61af46ec9209110616bc53546978da6401435e8adb0d9e2a9c11490ed0ede1f6c2f986971d5e451c2b148cd8af640ea430c4d71a6a113a404c12f10c1087610e91d48f5300b4848457784ba15da0a4c31d02911e9e2f3899e845b1aac116438f8a220e3a323c5af203117662d08df8860301441804577896e3b220c3c0e7030d104679a834887e3049c57c4011802232d423543538452278a15bc6b70cce3fda149c229149507961e485f8816f33dc20440a38d9e0daa006d0db056e176c14980b715fa003446e83d919ae1af42ed835d03ca437a006c2b70bb60a4c05b866b0c5a1ad435e8353014619ac31685db016e4afc83f8fd30cfe35cc3d483ad1f8e34449b0804f001a16d41639135245500361ae85531c8e1e9c00640a3a57e34a402a88cd07e21a7416083ab01460c448a682510c510d4e15b85db052602dc335862d20fe1ad418c91fd00aa0b14163827f062203049468411261d0a4e15b82930c5a176c35e835d0aee1af436786d314ca46dc5828adb13fe0d4c5534577a4fa0e2c57d455f8d7a1b4c8db855f16090a4e35e835b056e18b42bb86bd06ba0adc18685d90d6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1be43c3830f225a0b2416f82e50fa63e0c7cf81d503a62e447468edf1f320454839413981fa3c4c8b78f930342342c02f847d01c6021400281390f5a1eac3cf830f05920b7c17287d31f063e7c0ea81d317223a3476f93811f3104e640685bf04cd01ee7c9808f0122024c9568edf1f0612a41b0889880d707d46858db51f1201ec3c681f51a163e246da806b00f711f437e87a10f5e1e944208ba1052e0a6c7a68f9f1f06084450182eb051e3e6431e904280d73e24685805f08fa01041df808501fa3c4c3c986f316fa095c13180b71c5e015c167806b1f2e057c934854b247501ae71780fd1e260e9425b840b00d601ec1e686bb0a4214fc2ea813924d23fe40d68e8d0fc63b7c0e888fd0c250b3e717810d02bd07d66da8005010211147ce878b1f2d069638c8178834312e468b8f9e81fb00145a18d0b01fa3a340a880bb1c5d0616002904c81fb03f471781691f3903f65a18d0b000a1fc2076cd0b016f05b47ce407fa20e010a022c47d25d205aa002cf9d00fe3c4c02280050d5a0304616815d019e3a3203fc0c101f2342c02280050d5a30b4067815e808b01fc07c8f13008a3e5c2a68beb1f3901160228f9501e236d402080fd1f3611f429f807b0f221e7c37d88b280ff01147ca80fd1f36342c03f8f971f3a1e2c642407f8a9a057a022c0fd1f36011425c84b716d63e7a022cf9d008a001403f8d0b067a057a03fc0050d5e01fc07e8f9b01f603e47c48f130b8602dc2a783ab087e392c30586cb09d23e7a05bc33d0009011600280c5018602f47c98b5d1b6a011478980f9196e342c7c482cf1f3a02dc0e98edf02da38bc18c81bc816f342c01a8085000a01fc06d870704ae084c0b840459f262d0c685804f1f3a2d0c68580fb1f120b3c5ae8db5010a14fc002807f01fa3e6c05e815d1d1a15347cb8cd700ca0e8c05b40059f3a001468580451b6a03cc5ab4045800a342c7ce80fd1f3603040228f9502be05b43c58e2f1f2e1534068404581da02f406280c3008a3c4c65b80051a163e7407e8f9b018230b40af816d1c5e0344086854d0a921dec50883131f2d03b607e8f9b08ea11e423e8f991f2a0eb49cd93bb000a342c7ce80bd185a057c0b68e2f00b203b4086867881db030405e8059021a1452022cca5000b3e7403f80fd1f36036c06080f101f236d478985c3008a3e5423e8005033a06940d08e2f1dbe22b42598f990af612d44cf8458800b03c46da80fd1f3601147ca847d000a3e5c7ce80f91e2603ec7c4807f02d61c043d98ba11f3e057422280e50a9a3a32022c0051f2e031461683ab087e3a72002c0f11b6a021407c8f1301f63e247ce80fd1f36036c05e8c2d008a3e54027800508ea11e47cc83ad20f24e6c9dd8a370af63b7c0d081cb01da0614083870281db12dc03285c30e4e42ec38e87b30e121cbc5ff82f903e9001607e8f9b096e03e478980f11b6a3e7403f80c101da1ebc3d687930f3e1bec3f68e2f11660014204853f0a822d82459c0f11b6a03e478987ed1c5e036c060809b116606740d0857b09663b7a022c0f91e2603c46da807f01fa3e6c06d847d008203b43d787ad0f261e3437d938900d6011404d8e8d0a4238bc0ce924486273e247a68313220e2102459c0db01821fb404d88b316d9331e2bd922a8627342c12b83131e9932965a18d0a990b36d45aec0f101e62d74685407f81fa3e6c7ce84371a1610ac7cb84311f2a108c07c8f1300fe2fae0ae8e8c96db38bc4568f9896d70dfc7cb48ad833a068476f810f11592d860688e8c81fb03f4685810116bb2d0c7894b5782e63c4a408c44110212d0e0b98f9c96071acc4f449d3a36637fa101c1dd0405250e4a1812713a52bde36b8b9495bf303c7364221844232c2564c8d915992ab666b83409517169c35a9046932f4d8c3b4908d0eea37544cb836694db48740664a4d9f623f9c12e8d5491ab23547ab4a378b224e52505cc8504b7096c710499d8036474a4c7c98f133a33bc2158cf0933b10b42178f46931f3cf467584371e7d24167d4921891f31ad431a48df91be4f2a47ac1350655237e46f8ac92606293246fca3715922a2a46dc6bd23860032432c6d7152d1fce36b83f187e22c1238fd13307164a34945929f03161d9c38f828b05064a423dac6b521f51d9e1f58395256d1c7e334892b25722192388c12706591b8e2d283b087e32ab41f88adf019a0e2c18c8b0311b616bc2d985ad0ab22d843718b57125a18ac1a4918f06e11b8e28585570a4e1ed48468ca50afd0fc648286e307e22d5a371caad025e20642d68b610b5e35042ab855887e316bc2ac88190b3a36bc55680cd0b5a16cc3158b61125a2dac7e8850b0d761b8c1f8898e8dc7033418b8a0b1606206446f883b061a29b417d929307964f1c3b7876916da1d143718873266a07e43068f228ab3156457b470f824e37421e5c2fb0795156636b8b5c895b0c649438f5287fb0bf41e5c22517d509867698b428473098455141f7a4664f8421b842b19fd051e315850d0a1e18bc7b281f703fe19d481f888920a240a42ce860b0a26143463c80cd283a16140a38fc50442054c75b842d1d7d088647c8e54828f08e40a38d550307332c0ab8cae828f331c06d8221010e0f2c6c28ccd1962353408581d1034600f425b8183028e0ff425687f3221619ec1678d590d9634fa256c03d0346) (ReplayFast.packedGroup 6 0x3b2c73d471383fe11dc43584428b7316e4389483584aa33f2408c955234a2532406c05b23311fc6a0c85f71e851fb64b1909d12c11f968d388528dc31acc31891950d620fdc33285ec83af1b8441a41af83ae06bc73a46db87ce1b6c6f5805700d701ac29e47e38daa2c523eac22926d51f4e4a18129025e24ea3ddcd551d7e054c72e400780b24a1409b8007226d190e2d7859d0b6624b42d88d090c861ebe061839110e643da3d6c6cf08ed1e8636b847793fe050c4cc43cb8d4e38020ebc1d708ed04e600c8138869b0d341e5479f80c6343a140c66705010f861f08a248f27178c50343e98b4a0fa23c3d41924d91cbe56d8af0834f143c0d3471d8b5a2da2388c35915991c261f090168d331aac94d4467821a50721bcc09124e10c3e357926a834f00b423341438b5a2064167894913fe28ac4ee81431d1627aa0a1c9dd059e252409381431442277440c82cf129227fc0f68708828727741678949145620644ff81310d4627ac18c838b0b5e1b3451381ed0aae069c34c830f02f6050c1bc46a38262142457c407b808201ea167c9ff0e3a0b3c822464390fe268a167c9dd059e28841a59125147a1acc2d086430b5e289c92789eb17621b22321ca3b0b5e289c437924f22521eec4f5869f19590b3e16787270c862a2c2d787108c870b3c39393a5147627741a585a110b228d44338a130c86143c51586a30a7a0efc40a867108091a8e2868a270a1e28ac35785050bae27741a58859024204d439791a723f6088c379862f14721e1c35189ea8f0f1abc9438eb28e5f1f543ef908d0fca1dcc81091bf21de05ec137837713d5190e9d28a3b146a175c2d0925f0a6a04841df8f850d361fa43ef877321de190c4f5472793fe1c763698a3c859f27341a585a113ba0d7438e8a3505260b3c5098727024214f41df873113d6300c8a1472792120cb41e2876f0de61f6c3178fff14710b3e35b834b10b224944f583170e624b7c1df8a3b23120b3c439471d8b5e1c4433493208e2318ac51c85a10c6236bc3798a270ac2100c3888bcd1fa20ab430193208e2317447e893af1a9a3cfc49693688e1316bc2d68a2b0b660c641c581a7125a1b340bd8379869218748c783788e0f049c94446f3a4f227b2373c0391266234234bcaa1158519e62868eae880f0e2c18c9295080e4a32309c45702fe43bc3b4908d0b01170e2ee8663003a0fb446e911d072a43e484280d708d50dbe2c2836e8b57017c373455fa42e02047548d648a970bf41128e7f25250ca611485f923a20ca22a2c229060609b442e87428a2b08a417d878321b113a63ef87730e21130e6cb8ad8897308a472340e38dae0daa022c0e3008912ce06e90a71df9123650589c088ef06bc81b44738e92257a22cc86d001910fe1ae887a881348a41c5831924d6173c08c8eac880b16cc36685ad0b620e441c58cd487e74cfc8eb433d871616bc18c8f2521ee16c436693d11092030c175833c86871abc28983428467181c1de823287bb0c6475243ad8bbe18221c3d18f23dd0d060bf8996867b0e1c8f74323871e427a189c35d068106ae0d5872d0eb10c3e2a2886e85f31af41ee800c859f13d484d429b80a2043c0d9813684cf009c0488017012608f4333865e84af188488241fd9cca33820fac0d1029e046429c41d9887a4bfa0d6c2ff05fa27420c2c9d5044e291a0b5c16b0d9e05ac7dd816b14ca05ac1ac835b02d61e0c4058c410abe0d742118dd902d61b44465835b224a0a4c11b830d1ec218d43058e390b66462c2d58f6d13b213a434b8f711412187407c825682d70c344e7823711be0d6c9a2415fa32e2df209cc02500563792089c57b08e501ee25b847d084a01ea07ec08b096a11dc81e40ed8986204205bc4c321e5026e31791dc800f17f48be4005800e3e6c07e8f130b9a001407e8f130136342c202815e813700140408007089a3e6a035c13b026e044c29a4007800e42d400380fd1e2603b471790a500a206e42468d0b0136001403581d92096278c0fe409b800e03f47898c2d01360c8c246406b82be342a003c00700d63e54002815f0576342a003c0fd1e26001c9348e2f01da03f478981d9029e00640c2409b816e38ba003c06b1f2a001c7178005057603b2003cecd0a7e03f4789809b00d63e546da800500b20aec0b58139011e02440498edf1f063e64003819d026d001e685803501c6135485f80070dfa3e7c3c9837f1f2e42a49c1416b9a1600d402c853f09aa0eb41d58f991f2e42a45e89070827301648b78aac813701ac7ca8db501fa3c4c00282bb1a1600d409c819d1f3a057c21b816d1c5e49a404d853f16a60eac7cc88451f2d026e07e8f13027200140358f950576342c7ce816d1c5e057c934853f00b2043421b819d1b6a00d4071809b087a3e5c4228f990126335c16980931f2e01646168a110e060c4c23a939a813701640ce8db51a1600d4616816b24620fcc298847501361bf43798b7d04ae06869fc8b5882d73e246da86070c063d3412b82c71be504e6002806b1f2a0aec6858f9d02be05b4717810d00b204da03dc0e3280a026a035c00500d6108c21980811a1501ae6da847d077e135407e8f1303ea01ac09c916f00f504e607e8f130342342c23e8139052e010c38087b3101a16fc3ff413981fa3c4c8b78f930342342c02f80e3010a001409c819d02d6)) (q (ReplayFast.packedGroup 6 0x153c227814d0495027640c8025063201f402c80570d5a04d40d3892916b6012c00e809d272a13e433386591fd60ab203ec66724ae099c012807d0d5a14341fd8667207619641bf8f4284cf01f4939807d04ce01547a143c18cb635a432f42678a1a01f41fd8025028224a40d38287216e199c14082c71e86005c18c88190a1a0f8c027809d0a9e0534199876109cd069e33392568283199c8a1407d8cce450c03e4107863a0c6416b407d804a0c6c18e8667020e47b4018814107560a1c3568d110cb2099c5bf90b70632206449481a703fe02744d8807c850f143466086c080fb199c143807d131d0a1e2638b5480fb485c7b7807c8283009418d8667020e47b486b4107804a1ab40a0810684cf0f447a14141a7ee099a083c0250636435c012831b063a3c1411d4025804a218c2f485dd0bd63f843338f43020e052c79b91ed00620f8c4214107804a14347a188630bd21adc2a78793082626d41f1918111961c0a020c031255604da012c8630bd617a40128107050e17747f086671032143414b86b7034243ac8f6870300660164025805116b604d43478281058a0504329865707821b048ef804108f70cdc36644118d2e25940f7895e83a73b0c7848d9b19be3c2c7818f0d03a60b642d540418a1a1a3c0ff85dd0a42153c3c9842306220a6c06d8e2d02fa07f442082db1b4a1ce485c86fb0dde01d464180bf008202621e0c92903fe0d744d880051e563c1c6728f2d1b42096423d8a14820f143435b8fd50e0604d44e6409d96c62abc5708b670e1e2642012c14b10c61e4c211850d0bd204cc28c8fd70d1e4e549c884cf1a86043c0838019004a17ac2ee8fe1052e1adc38981ff08220b8c9f988471bf61b2c63f80db01f63fc468e829b1c5a05f442281fd1082011c031820905b6369439c90b90df61ccc36f86ef045e0f041d38075013a324214dcd4303fe143434793ff02fa38b2143c6670a1a1adc9a08eff050e043c14d8a11058927363338fd5250a284483481368e27052c18e802b0a1a1adc93a89cd084626d46a191f3272245740ff86c7218643ac82b82c710c6194c85a84410e26275418593fe93ab38b442081fd118e1b9c3488cee939b052c18e802d0a1a1adc8bb9390937b0a4c5444407880e1b324dac14b136914660a58519136b10f49c84519805a26d491893a70d6e052c9c885a3142e146418e9064936b1ad400c814b1e224ef24d1c5b52679267e1de8cd69333016c026844e844f266c4a582270fa5265e5f486c8930b424c021496b841e3c3a4b0c4450ae125564d081ef2179253636a896a9293026c37f4921887a1bfa058c0b104b5157e2cf86310cd2157a48dc13b1549246631886e0913b1acc790487d8aae2c5243dc13b08ba48bc69d47ed8186445a281cf7d1ef210947c0417d8a1a148443d817d0fda07bc44e804082fb1a5c1148b74808331fc6748ce119a233bc6418ced0082018c104887d074e05f4281489d84b222742a681fc913b05cc48d487b817e096443d81731e2a367423d8f1690f73e9c8fc8fb08fdb1fb411489949087177431b473f8f86110a058cdbf02ae0a72057c0af0e7e02c22ffc5ff24e9201e2cf883a8fc3186c36647c39eae05a402e47158bc6186c81d8658830b12443508328823b04740c28abc823b08a408e4257a2d21b1c12b46e1858e013450d4529a4ea1172253cf4b1a1a10d42178fa2894b0bf4010449187922e142944381825e34c2135c22908fe1a7c1354345947e1062164c8070e2904968b890cf19b504761128a7a81fb4a341c5928b03c60d1436640efa1de130a050c11d0b3e13c45048635208a03bc06180f3065e0c6c18e897b0cca402405087e081df0474278859f0b5e16c45048635208a0cc478d86a90d5a033c0aa842308ea16b42df8adf094a0e0424884a9094e45fc22788a3046e4774164801d0746487c9c6832f01fa3d5c077812481fb03f403680ef81de11da07ec05d194e03f45228c990efa327a248c11d0b3e13c478d8a0902aa0f3c1ef8cd714ea07ea1c0d39d0612113c2488e610701129685a94190f0e413480491da891b0c9c429411d8c6a05542cf84f10b5e108c2d685bf0d6624647908e6f1e3616c4764811d0d62499c4908787089e1dec25283df0dc2086c8b6848d0f5e26f208ec9190cda1acc2cf84f10b5e3c6c7378ec91e42055421185ad0b7e1aac1dd94151f961e1c22784a5108604740e3927f0f7e12363c3866d046e11d49c68a0b1296017409289c30aae123217bd0cd19160bda3ddd0e302022a922bcc9b5060626122adc6530d15148e36b893e80473d5c93d88d50af21f0c3c79383004504b623b886d227e098443d83c91b1e156a07ec16122e237c46f080fd1bc504963dd8e351c56396465880fd896a2272077c5231c7a3edc3dd894901de44fc092812d129a34546668d471aa2337403180fc8a4705b40ab9265198a148c89f48dd9eae01b602e8ca111ba055c036494da442083481949499d46054c69640fd83a203f202ec05d193a098c12e8e1e928711b492189be92673f9c8fc8fdc91bb3284932462585fa0c0c53142e585ca1892459c6f307e20bf496648ad86060bec54248998db22d1a43fc6d713f121ee4df82ff13dd21be0ee939e90db32fc794900b1d45219e23b86d510b34b144e341fd83fa39aa422cf3919d20584738484199e6) (ReplayFast.packedGroup 6 0x16b40b4c6d9104d02b605685ad0d2e05a440c83b082d316b40938696815b1b64054c57b0016021c14d881d070621e2005c00b0107232436b893480170ecc00580ad252206dc041836d0152195436640a9836e002c041836d054a0b5c05686b3011602140548dc702d23e846d34169811602141cc830d1b8102a6268808382d2002c18c8819010e022c1b980831c0631fc77b8337216a399c0a98cda810705a4005831906e21acc04181c70382169c9169110810706cc359800b0632444c1b880ad252206dc1458083006202a410f41b3854a05a400581b705120c641b880ad25221acc0418019005a29ac1c4818b0106021c04581db0b4e06cc88880d91c0631fc07880f319b6059476841b383160064062922d244607020b4c0ad00164a440db828b06321acc041816911ea04d475e4169815a002c94881b70516206411687f705121acc152816918fe06d48ca41698242021c04581b3259e442485a8ef319b63b648be82630bba05a2116c6b300160c641b889e9043f1acc8899394836f4a2c0054169810a0224416883305522132005c1b702d202b40438089043e2dc4005822d1d8e03cc47b8308845b02240438ee9010e02241868ee50732217c46182fd106d002e0db80ad02d2087c5b884cb010607a415a800b0b6a4ac4052906a8017021c04481b7015a05a410f8b71056a002c77786cb1de207a426586b3010616f42cd822d2732029424b80d915260b8c7638ee50d22171c48e422d845a1acc04380890d6220641978ee6856b05a405681b7043e1b2c04480871de20ad416c82a50cb50b6604380890bc617ac45e939d1dd6183c7f88edc856b087c26586b30b6a0a943d18dc2843f132c3598087010a0fe420086570caa1b340f493b3181e41e42c680a50b7a36246cc8547090506de0b484cb0d6616440f1904116be1e8c8884169815a1acc0b481b7056a02b4043808b01123bb420082e905b20a9410f42d98d960ad216bc8c30daa22d215ac0ad02d21acc043808b01121b3415a8eed1df20fe42008f91205e1204770821115261c5c76c8ed11de609541cc8836856b02b42688168836f06dc23041698d66022c04280891b7a31fc20081690d9a1d448178481212905a6042808b011236f463f86b308764eca056c16906e202b4043808501120ad40f181e918fe362c48b86cc856b0dc40b480ad0d66021c04280891f8e0ad49ca802d22260b5c40c8d8b1b1a245c1f242b58d6631fc0cd90410ea200ac35882b50b7a009428b42b5810a022c0448dbd01ae134c267880505b222f20b4cb0306e205a498892b083632c54097869682d302b404282b5000631fc359808b010a0a9436481b11b4e022c04281691bad0ad615a80ad18fe06d426342d989b2094c6db42b586e2132c237846b264a17a491440ad8d660b6427384d1015a1acc043808b0112145c2d29143263e0ad49588eec8a2f021c04585171216130c58a86971baa1ddc34645178a32145c2d5c6d91161145e043808b0a2e375228cc6d91151145e44887cf0ef21a34280c6d9112d139e94684d1836e131e3598461854a1b2222fc5ad25610fee348847687670a9499043b19e3a1a321c1ce490e0d0dc635982d9854a494214dc8b10b5a22d2143c6ab0a26143c288814d002234e40184285802e358a077c0ef0d2d099e1d5913683a707dc482825504b23d5c860927a834f4454163414d805e199c2f5814c82fb02441e041778cce08ec10a814d850a0f02012c025228d027697d8b48804b0094335814d013a143443192bb0c0247b438440258b5e027428686b7029a00943f78f3b020e1dec360909715fa338c8b688d3226e10f42a7833706e2218c2e98121077e20640bb8697098643bc3b791ab173d05de1df88190db21b545cf8aa7075211da083c519026d00960a6809d004a143435b86c70b4616942cb85330d82218c3bd817711c618bc0838f511bf105de2f68e850036243a0a6c09d004a14348f992e30d1e3d0c7eb86c70d82218c4ce883d1ff6220c0a68747020f1864083884e829b4aec31890eb1abe041e19b83dc813b02740a6831d06360c64012850d02ee48ec7a1409d829a0c7418d8319004a02742d1866d26aa05f475a8031026e0ecc8f1409d829a027418e831b06321ab401285a30cda4d540be8eb5006204dc28b8eab08c2041a0a6c1a706360c740a6808d00620eac1439146829b14340d3831b063a053401883ab0a9e0ccc1e881d30d8218ea0a6c1d306360c740d3809d0eba04dc0a68f3a83a70c6c18c80250cd6181c69441a786360c64012817702fb143433680ab07f6015c69441778a1a1fbc36385a51ea23d0c8c18882813b0c7489e809d02ee350c2ce8d091e0a0ec48a341778636027489e81770cd607fc33c86e3228d05de8a181fe813b027403e414d8d8e08ec8f6409da16e167441d831d0a1a1adc0d08afc80fb4aac1004025813a009418e866700fa450c09b409d80fa199c02c805700a22d6c04e82bd0b4605dc258845f0a01027603e8025063204d402c80570cce1ab49098051034e407c163828116b6012c019801d052e0274360833306620cbc8ef896d20761c547258423053607fc731896d03a605f423b88d703fa0b64929873d0efe1b5c1c1409d80fa009402c80570cce1ab49098051034e0b1c025801d002e143404e84d10cb2053420a8634829b))) (q (q (ReplayFast.packedGroup 6 0xe3657a8b1f071a1f8c317833c871b22ac1c686d51f1a2c520a4c39302923ab216cc39321f908c68a88358810f0c641cc80871c624a2a0c6c18d05b23dcc0c6c563076619a42ed835910320e24405876b077643b41118609077e08c4545818d0f6e0f24367912b14f10f2635e82250d9e1c9a1ddc231076619a435a930914510ece1ac838910161dac40c83b3001a088c8768ae487670d6440c838910161dac006822321da063431687b70d9e2b9c574908307e108c60c683590712202c3b588190766003411182308767063431683590d7a0ecc1dd85530aaa08944038a6887770d640c683b307760f243678a21044a201c53c43c98d7a0eec0c68e18877719a42ed83b3044618241f583bf0c5a236c1ac838910161edc40c86bf0bb61ad429290810a0a208c67d43b3831a0d6440c838910161dac118d0ed065a1b3c54a418d86b2176c22c818d0712202c3b5822310320cb487686cf024e25e20c6c5a5031a176c22c823106b220641c4880b0ed6088c876889f200a176c35a881921be0ecc358418d831a18b42ed84590cc61a0482f8ff4831b0d6440c838910161dac2ed8459044606348dc83e71b4506361ac838910161dac2ed845904460eec2d28819215a06341d943bb8712202c3b583590bb6116440c82232372169469d84bc87671abc18a88a10a750ec63108ea90c110e6633f86630bb60c6430892ba87131af440c8dd918820e0e2d7856286e31adc830880d0ad614e21b7c6b515890db640c83391201002e0059014869f002c7fe4061801601821a3c00b21a10c2600588fc85b3187497d42d791d2094a15ad3c7118d0aa65558ab2854b4b9458a427f8b622b7a0c2c3c9045220640c2422da0320e5499c41ef844a12920f6c6b30b723f420edc6bb08c506dea1a83bb052906d636b81b6815306d4054822d036d071e1258d2e836b18ac0db81b5036e071c13f81b7208a108c7e881ef04fe01cc0db834f084615842018d4d1112485ca1480810bee188475490a30b12157c0618395003600640ed897b03da0cd432341ed84fe1efc38e82bf1b2a07044d3895307fa25ca0edc27f153e0c0c0ed8fde836f09fc5158073157e108c59a81b714fe0c348c8822503da2e3c2b0880917021b645cb859d1b5e34b20f6c5af054906de55f827f01522e645158073103206dc0128b810ada04bc0d586d90e322e5c0bc919303da26a20dbc27f01522e64515807310322afc5c78561036e2bac14dc62b15d906de18b924f170223044d481ed024e1c6c19340a981522afc40c827f036e2e042b682a10a5502a636b80a883b7137455840a9966a27d40db8a9f04fe02a41148819235906de0db81db053506de0db81c705350a2e71c85b10b66335420282898c3a3dca0dbc81904fe0a6c2f78423045201cc2a281b70b3a16bc6d78b210ac23414144828b161506de13f829b103201cc2a281b6854f01cc21c87d50f350a6e59a829b054b1b645cb429b957e0a6c150c22908ed0a6e2d78b8f04fe15842ce85ef084628ac6d780731a0a0a245b9828b9bda0f146a34289a27a08da13fc27f04a22e741f8828905162e0455f8631173228ac1149045069618bc5cd89130c8626a4274907a85170a2455f8631173228ac1148b35157e20242d78b8e85132e5c36c8b3485071f743c042518da62cd20f8c1f104a109fe0f886cf04a31b5c59b421f9e823f2c1a341f1916e076c822834b0c5e18c410f8251038e0c0c5998b311d620c5c0f84251a596271452e421fa08a0d2c3178631043e08dc18681c70dae2ccc5518a5d16621fd47b5878302421d0c99a84ab04d9087e0e3862f036a41141a5862f0c62087c116c6d71661087e75883170dae07c65768ad683df1b5c59041db8dae2a7a0e3c6d713e906de36a8b2e836b1b5c59941b3801a1d9c6f38458835704bc48641a988ba1adc5084191a5a204ea0b4c423216502b64eb89de81531b5c589408b844a4aca041c84102ba05cc667400b80161b4c041408985064012043d2bb0bb61ad406b868904a218a43168e9a810b04ec35b93bc8107002c36788c28017022c0058083024e21e2041c08b0016021c04288c30356022c41b808310be021404482fd054d022e04580830dae21c2045c6d70116223c11284768117002c04380850112022c15087590e5a06a2045c2fb08ed002e00581b31039020e005808302d2020c05481b7010602b40128087010a022c45a88af0a1607bc901408b810602b401280870116021436c8191120502b604180a90016021c0458085015a221443c881b0d2e220428481f11ad902b604180a90016021c04580ad03fe04ec0da88f3162a22a46f781f1024e1ca46fb908d261906d60da81b78b56242a0dac087011602143e240ad8106002c056416982d22072041c2a5036a020c3598ff6836b021c04581b50e5242343ba8581010602a4359800b110a1a3444d8ac7251a4a2c98886470b0a455c04e41b58152002c0438085036e06d441288851d3e23ca0dbc00b010e021440e88791d3e22a20dac00b010e02140da81a983da06a20dac81b103e04bc75d85570b5e20820d9c6d71051064628581ed1ad902a605480830d66002c2d681b309864a34945838b06324c440c8858f06de09fc04e85b51d5a188c4bd41b38152140415280830d661b242c5928c815b209c00586d9103902a600580a9015a) (ReplayFast.packedGroup 6 0x1bbc3c790b90496108c0518347017331246158c47074a096405c43478846098c9f78153185e0e9420584bf0d9630e2173c16501ba05bc1738335060a05cc40c8c088677028c0b98c0705e23012182c10119a50bc6131888685cf028c36182c10321092e2118c1f183a0e9420584bf0d96309a0c8c6b50d6605aa0c3c60b07e105be35986b502de182c31a416fa1ce11045e18447178205945dc8bc901462ef406e86b50d4a1acc0b78bbb11720bc40c38255123d061e211926f276229245e284f703d2361a0b7c0dd10320cd45df4153814631249f78c3081bb0fc430581650146077c873842301ba305c5dc8c1f184a111c06f8c1d074a05bc377878f081612fc613861d02a6304a0b7c0a3182e50e440c8c1302c2306419c8bf281bb0fc405180dd177a05bc12a8d7f177505be06e90e7088e2f041f881df1786028c5de82490846182c3528d7f0c522eec9f787410f324ec49378bc50a8229240498bb709ee092a06ed0e70846077c1f8860b01461ad4359803901ba312462f826301ce01d437786f521721d949f78c310c3a31cc0c38c3f01220b9c42a81911819037687384470072017c1f881df21ce0924211860b0146037462e8c4704c6039c03a86ef0f1e42e49f78c2f0c3a31b425f9067068e29242e68c0a81bb108c30580a3074a0c14622833b103209646218c2b0c3a31440b98c0707fe0374180816f17cd0ffe16e80a30016075419c8bf6867700e4211860b01460c4c377878f2172102c05c84bf1856187462843138846028c03a817301ba301c0b6830117cd0c161d280390846182c13180e700ea1bbc3c790b9276210342a08a4909ee02e46bf86a50c5230cc5fa80930497079c34342498846182c0518bc9189e31c4223803904c6039c6358075074a1bbc3c790b9081612fc63e861d186e02e610480b883bf1ad435984410c75037605180e701ba2f520c8c70b052e05aa06fc0df1782011c5dc41658d660d7440c816518a6016c05186b50d6e1b0c11b8afb0e6e0fdc24e81a682cb028c35a86a50d661adc57d881918862efc01d863b0c6a1104211860b18aa316c0b280050c520974a1c91550dde12ec3c790b918ae49bc483853f187a15442788efa82cb1b1436180cd02da265a0a9c25d059a0924a1c40a38146439a06fc03b00723072051c0a3002e0244013808d11164682066c05726e1028e05180cd1032037c359835d2806316c36286c302c205b45fc9269132d03361ff8445089a42d440c86b306ba501ca048b8318b5028e36286b70146033485a8faa819b1acc1ae881901be064419d40a3819a1adc09d86b302a6028c55d415381be1b1435986b7176a438c8a08bee819b077c35b813b10321b1436180cd17c6265c0ac833917c1033640c815302ca033460441df80de1adc09d80df0d66077c1828c1102ca2fba0efc6c50d6e04ec2e886b50d4a1acc55281e7049622e20c8cbbf18121b1435b86c3062605940ef8997021a064219dcc090d8a1b0c5df831302ca03444cb431386762fe2171c38311bd037e35486b301be0b8c170831281bf40fc1f886b50d6605ac8ef91d724b20a5c31d88190c1614fc35986b7084610541ae94032812302462c8c55096e31840ac840f18a62fe43c8814b0df64c8c06f8ab487e31acc47c433b977e056460442a18d660a8438840cd86722fc2045c08b019a1fcc57f40cda29a2c12045c3f10dae0cec54b88190c1603342d78559043e2b3c9278e270115087e1c584ad043d1176990929083e3032466140cd87e2219458287f3019a198c580866915e61b1c41d8a5507e21af419d845f0b5a07c422b86f3061a22cc11286051ecd10ee40c885c85530aa434b443987060094203c18d0c710fe61c585b3080d0f265c4838317161b5c0bf43bb9c6e28ba1c1c383261d0ece3228634871b1a5c1b184c287070e241c1880b071a4bdc3db908f025e0d621ccc3991c6a3e1c0848ee287330e643be8fb51a421b9c7af43999dea33743738eda871b16b4128c6cf04a100361c4880b0ed620640068223071908c61c4880b103208c21c6d0ed15b50ca618c944f1ea5072626d86f2838b071490881c8854f0284800813a85172684144c69721da130a135cb270dae2e4a120ce9508b1076e9f8817f81162c643178b1d13e205fc0458b1907161b341448b1d0b5e1f8a0bfc17f0fc5022e0ed8b170c162c7436786d5163e2c54318824113e2022c57a424193e218c40bf41dba7e22a6c40c81db0ce21b341c58ad3062e3ac44f841db95362c742ea860b0daa2c542d6824115ea16bc5888eb90806076c35d880314b20c5c5768ad282ff2a6c569831715ea01cc40c817f0b5e4aa41358a590a962c72135caf515363f1c43b8b07163a2c5c26e826a82ff16b45898ad315ea01cc40c8a9b12fe04ec3a48dbb26be05fc0f58c99242e3aa4a1485af0ae23652045cb1d15da29646738a9b044a2064039826d0e861d4c045826f251509ae2a182a6848318c458e85ad0b5e3ae45888b170d7a2a6c4f8822904822bd43178b1911760c5c1c68ad284832a6c58b89f10452090445585af162216842d684230ac201cc6d786371a0a0a2c11b424193e22c5c40c86d5162a2a6c3a4839915ea01cc23f863704d61a7c2eb85af04820ca458d8d350cca1cd21c6cb1f10322a6c57a838d0e920e6654d86310c5e2c5c58c87f913e1)) (q (ReplayFast.packedGroup 6 0x3f8a16ec0050cf90b460028cbc85870014a2742bd800a46ba158c00519f50a9e0028f348543001484b427b800a4f12128c0052765092e00289268493001435c4247800a1cea11ac00515950866002917c83bf001498441d9800a4b4a0eac00522d5073e00288e2836b001410c4193800a3eb20c8c005076d061e002827a82ef00143bd416f800a41ba0b2c00520c1056e002903882ab001435841538c5e0a9a0a2c005263d03a60a2913d02d618bc0a980e9213a144c3578155133a0a1427984eb057a3f2c9308eac82a7054c0a2c63106ba05120a9d13d01d213c4279909d02d62c0c10180050b461b2425087512361051631683db0b460af429a83431bd503a689e8fe9000a168c3a780e88273001411a40e982d622541ed8155213a1444074804b216a41347ad84a881d3427428883db057a026c22740df800a1b2206ec005027223fa066c01b003a17b205cc00519821ac2056c59900c10226002922e80c301840448d7b165d02a620e81d91efd028e1ec83ed19ad02562b9808a80c306d4030408980c216bc054407f800a249203acafb02ed01a626e808a80c309446fa405f800a4092021c229087500de0028319251602243584005800a1acc1ae4033a16a0b1a002c81921ce00cc62c8005088a112c62a8c5b18a61e2c85a8bd68067001422690e6801710c40454005801602e405186b50d660fc4305804300d200145de8c3b18562b0448390b90dde373405186b50d6e1d2c03a8c17006600dc93a813d17cd0016034804307e2002c05c806100fe028c560805f0d661b0c05186b5046e415c103801b24ea182c1ad80950dde42e49f6835d0009025635b8075006e04f455a407f80861b0c05186b500c208dc82b820705861acc034872707e2182c00580b9178e2eec34893ed17961d0431d861b0f32108c06e4069801601a403f94030d6a1adc12e852917ca05b461b407f8146002c0348bbd189e028c35a86b702da14a45f3404381460254108873700ae010c5de8be702da313a021c07f012a084439b805700b600cc35a8237052e0ac41f8800b01721acc056825d186a2f4c6178be5008611f4219870114461ecc618816d1742186c63e40ad8172025415882110e6e016c01986b5046e0a5c1f886b3178e2ecc5e0804308fa1c04511863b0f662f0c2118ba10c362f2a03fc095056202e4108873700b6015c01986b5046e0a5c1f8800b0d661c9c03f80ad178e2ecc5e08691008611f45e58a230c362f0a056c6c30d8a12c435a86b30d6e03345ee8c6917da139421184b3070602b2066c60b0d2203346178c6d0aee186c63240cd8c16064c37786f10f1e1bec27d804317be186c5ed407f814631345de8bd5188e01fc0c940958146018460b800b18562ef405c8ac10d660fc430586b50c76108c12340618d66002c034872707e2182c05c80a30d6a1b0c04a80cd178e2eec34893ef17961d0431d80610c361e6421182c701bb2f0c9d884fb281d03361f886b3001601a439380950c1602e405186b50d862b040668c350d2230e431d80610c36108c1638c310e961bbc3c7913109f630cc2498c2e819b0fc4359800b00d21c9c04a80390c164fbc85c86ef00be50e204ac60b001602e45dc8c13184615dc3488c1f0c36309a034c09500d22ee412e8c1280d3098c034409581462ef460b8259185501861f8860b0d6a1acc31d842300c2002c0518727012a305c36788de812b182c34881531772304c61385770c36307a030c00b0172028c5e38c35189a308c560825d039e4fba005c6b50d6618d430f800b0321017e35a86b31b99002e04a860b01721ad435986a700162f1c30e863b17961a4440c8bbf00be03745dc8bc905422eac19c915d0ac5017e5e38bc3178213ec3cb87d10cf5002e04a80b90d6a1acc02f800b18de187431d8c7308461a4423b881904c6315460f80dd12d60cd419c8c6517b6317c5fe847d03aa0c22005c61d052e025430580b90d6a1acc31d842301be03a40058c6d007613ec3c887990df61bdc02182f117be25ac613400b814602e456080950c161b1435a86b30d861a4438884771032098c0058c1918a625ac0668bd700c2265a005c2970d221ad419a833900162fcc5fd896b019a2f3c5f08061824e01ea005c2d10d6a002c60d8c5d12d605145ec400b8d220b4425b805f03aa0184184834f00161b943e884750746319c265879d0ced03a60518ac118f631a4168800b1032316419a833918c6075460040df81461b0c06e82c70926037c6118c750072448c17840df81be309c63b803905e2451489840df90320b44348847704c6308460c86e5066a0ce460d81d517e5025630580b9014631345de861f0c3a03a46248c51085a02545ea881918860cd419c8c4517ee0b740ea800b0dca037c62341538d6a1acc35b82e2812b028c6268153182e1ad435986b70d86025416382e282a7028c35a86b301ba4dc44b58237188e00cc5ea82971309037e2498c4a81bb016c9b840b9898a439c0b286b50d6602e46128441049218d205cc16f21ce108c06e81650146061c0ef844701be0b9c125830501721bbc0a98c172872304a0a9c42301460bc46158259062502e605186c305821e3c85c833b01721acc13180e705e24fbc0a986f5185e30a43b2926f0532056c29f86d50b9a158c543433b8146305c6098c1504ba241a125c4230676) (q (ReplayFast.packedGroup 6 0x325c0e8879e81ff027c2d7892d013a16740c3808b0b5a411403a823b0426105431781650a0a083c9fc834b04460a5c03085bf0f5e2bb42ec813f0d1603fc001811702de347c80d917082df32cc655413f82da055c6408cc9007b00f480d411792d21cc44d940ff92ea25c44bc8e4512ed03ee50485d10b3a0fda07ac2ad089e022a04fc09d0b5a456402690cb0ba216742d78461047618c4310409d813a027c07a810301fe03ec06280c1017a0b944ec8a090ba241542d7859d058a05bc318862f027e477422791652296045a09fc59d0b5e00b409f811682df415450481e11fa209f40b741e1811617442ce8a09055a41fc6ad8117829e2a9204fc09d05ca0c4204ec09f057e0274053c5b304fd027604f8e8921e2045c27b80a7013e33dc82280c50182030c2d782bf0b5a02745768cd5022e13dc04f82bf0b5e030c06080c5208a029c04e863715da04040f086cd27a2156c1ca80cf023d078631b8337045a047e04b8aa4813b047c1db81b70d960cd41e5809c836f1b3430a861d019e0d2208fc5ad06360cbc16a91872415045e06280c319ee027c74485af057e16b44ec8221022e19ac333811f0c5e022c156834505ba0c640db411f95da18dc10e8432822f027c74480de814f027c1c2866d09ea0884102409f814e1b1c1608cf70b66027c2d880d8813f33dc05385b30d8e167c2ce82c10b42135c12285ad0186027c2d7813b023e1b340f08911029e00ac08b8119072e194c0aa41e1814e167c2d0859d09ae03cc48d411f8b5e41142d681e1023e0cdc822411fa31e3dcc19781b70d32047a06cc0d9181e4a72122c62f0b6218ac1f784fd02df18bc04585b10b5a0ab430d87150c2e187c2d786cd07960da40aa40a799ee16cc2d883c50186462c85a8cf70b5e16c42d983c50186091456f88d3078e102c22f80a7232618dc0b78441035d07f636b89ef13f639144fe41af881a0f0a0b7c245232633dc2d785b10b660f1406185ad15be234c1e386370846102c0ce904500c21744219840d035e05bc684832f0662101433888dd08ee07f4653850b0732155c50f8a1d21a628321e3c449077e09142059193033a33dc2d785ad0b6616c41e280c315be234c030918b0c6e0f1c21193bf08ee06bc0b7840d080a49843d78ca70ce20bbc684839903fa155c1e48a1f102a28321e3c449048a33dc2d785b30b620f1420591930c6e4efc0b7840d080a0bbc46e43c591464dfc06c434f894e3d5c93d8d251a6e109c41a424599ee16c419d80f7069e108c12280de8787267c3d7434f8b660cec07b8bcd216a16bc04586310c5e13c44398ddd081a2a9219dd0c50ba108862d78e890ba219d4110808b0c62054c2d68e89277618bc5768dbb057e463ca0c85b300c20d3c0a28d93081a237423b85230dae04949a389ee844316cc2d685af04420e2c9468aed0d9a40741944221884616bc2d985b1057e2b7c061827d208a088440280cf067619fc30e86cb043a0d2219dcc870d990886a0c84230b5e16cc2d882bf15be041413e918f03a60f0c23b863707d617f41f3833b0fa6431c11043c3884616c42e585b315be030c1e18295107646721e1c5cb02890a6e36b8a4084db15840fec6d7008500fe46b8e2d056a11b43b181fd007e1d342178c8284d7235c15a846d0ec63cfc739816119d504c60bb9136812f0a1400384ed1411010e40c8b2b095604c4592826b153a025c58489f30452010c3a1805f22a608dc186826d00de022c7b58437086a33e47b491271ec509ae4f98a9d026212ac250862f0535025e54e84a10daa2c8c09880970c5e0f1a04bc6d5164604c4592808b09ba0f142d68061012e2ca434d91f125a9025e592808b078a1374250826b14b608ac398848515aa025c4c08bb1264109ae25093a50cce12944c04131965612ac13581db13e611745848a9d09422cac2548b2908be16b4098863100c22604045845710ee0f0c52d830d22a608947ec86071ecd09ae22e8b09153a12a459484a116564934591862b04d619cc2d68061239e434c3f485050d421db45a5925e88bb2a7459584a913e611744c0813103b6168c36d4131826212aa22ec669165212845958a8b08ba296c1fe8ad489571b5459144a9953a198c250924d164612a49908980895349345918663094b04c471381da89432cac3678b2c878f27cc14dcb2504d60a6c59683890972202a14dc26b164a08a440c829b03b616741e381210a7a0efc2fa90450fbe1dcc8768ad5071612b21e3cb25045220643fa826a853709ac2ea8819025e11fa098c1310a420e0c2d68b2d00c21a8c56a89f305360cb43b787710fb61ef49a683c7164a18ac10f43c7878e41ec045862f04d50a6e1148225164a0a6c52d449d8b5a0182002c00521a90ca6002832887f300141fc41b7800a06da24bc0052191124e002887a813b001404e4487800a4442241c0051fa5001e002800681db00140764481800a455a238c0051d0111ae0028cb888c7001473e4461800a32ea21dc0051e41047e002811e886700147934415800a11c2207c00521b910360028ec8834300140d0440b800a4c2a1ffc00516910fc600291c687b7001438143b7800a421a1d2c00522910e8e0028486869f00149254347800a419219dc00522350c4e0029240861300146e24305800a4cba067c005019d0bc6002909485cf001475342e3800a) (ReplayFast.packedGroup 6 0x1d6a0c917320a2172455281c5012d011604f81d2807b16bc8228075007a18bc2d8861b07ca0b7201ec075007a00d41869045008a02748ee843b005a00741da82e3066248ec46e4075807a00d418685b3008a027407a8075011618c431784f709de01e404f9207081a1a14428409f861a23548488bcd056901e67e5824d240901d68228423069e0db419a8331036e18dc1ca90f6807b11dc2d78045208a01e404f80f5007a01d4059802d003a0ed4197923b0d9a039430d80a0813f01e427884f5013e51047e880292315027e022803500f213d44e984f10116075c04e809f0c6e04648c5409f806a011403c84f513a613c404581d7013a18ac1ca821f0802027a03cc045013a00d403c862b0c620e540458fd1061a0cf420081d7013f027c81840b3832601d203cc045013a411401a85ad024a16840af830d0b6601242d8807901ea174481d807503f2007468082e301b202cc4a1407982be16c42d980790882510405b875f1a021eea03cc03520620c3402485b10b6601e4045862f09ee21cc930840d08be43dc1de815a82bf04942d08fed0a7a1444233815b806a011404e830d00ea03d45e6815a824b00d4022809d024a16747fd853d08ce0a142d9807501ea2f340e3815ba0620ad4716887f027f08ac0d64125806a16b436b8eb903b61f4c55189f9092227ba08cc091013e20ba053c625151d01e602281d7013a01e407b80a7013f027c08c812505323dd42178f78824b3ef42178fc08233027c21a84291f820a647be409f8232027c14c8d21084e346a08cccfd0532346203cc1d700f2046467e829f1919046604f829f192a109c647409f99fe109c682407980f210d42148dd31ef901e683e842f1eea0a7c6e4404988ee1b5c41c4045808a16bc4b04045813a00d42d680610092077407c915b1112440482790e3238a07ec21186310c5e0284814801910e60cf40ce85af13b20c340a7845f08021ebc18a8045154602c44dc807914e226fc5378e79148501e6551830d0c9e39340ab893304c24f648e6825e808b00d4186809d0b7e011403c8125053901e601a9045069601e436b80430aae076a03cca7914fa44a45254049a1c628242e885a10b3a16bc04f85ad005a4e5403c8035009204ec1fc940102e101e600c803500f244e485e4079803200ac01a8049208a16cc037809d069616fc09f808b0c6218bc186815f1f963d748268119081a0fe406180db0c7a09240ad8f631b5a38947a78f590aea01e20add23d02b636c204fc03520aa16bc2d885d10b3a16845048049208a16cc037809d069616b403085bf25ce053c9d0809f02e2141c1d690bd027e022c022862f02de057c91e8451090e15f418a87c90eda1f64192893b12d246a44b341718ba216742d0809d006a408c409819f1b1e1154473808b0c6205c204fd0450ba216749d085af0b66053c97385a1006a2824024806f013a0d2c2d685bf272a027c211863102be204c0cf8d8f08aa239c0b8c2272055057e18690bd008a05bc0ad8f691ef6057c743416f861a3d8c7ba8e8302bf15048a9415ba17a48f46938995128225f428a8962808b3de46d98f7d1f0212dc022409f8b5a17442ce85af0a3e28242d9814f25ce168401a804920aa027404585f72046027c85e813f8a0604fc7bb84271ef504fe21584311ee9027e2d685070bee00d4024809d00c218ac1ca8609061a1ab42f081d5051a02c404f412582ae096a04fc95b129e25747228958813b00d469d90a1046e181c04e803d01ea16bc8ac908b0495027601a82370c0a056a01ac09d006a027c2e48186813f00d42e48145013d03fe8d38fff1759027e04e9045024a49d407f86cd03d216b401a85af20a24fe404f833523fe16c42e48afb029e417409f816f02be3e2c17482f282bf49d457d817100ae40a428f92af02bd05c611d8165079618da0b7c4471d2504fe07f809d208a049457d80750b5a00d42d790510b921b3419a866d1e6212bc31b81710bce18a2092c0350b9220ea07fc0350b9220ec36580350b9216bc2d980ff013a458c04f85ad27f22bec93a814f024a18dc34384f51bda04fc2e7815f9fda246a09fc70501be443c15988a6824b16bc2d9809d006a2bec6ae93f90b5a18bc7c5844709821a140928057035d049604e85af0b6649d40a780ff013e2a9208bc337154903fe2e68035813a00d401e8afb00eb16bc4a4403d8c5618c42d78fd0806b027c04e80f500b6181c9fc8afb0476059410a821301f600d4211840f0b9600540c381470c6d00d604f80f5013a016c3038afb01f608ec0b28505041e0844109821524ea4fe42d982970b5a022c31780ff07ee01d42ce85af002a24b40c385b10592045c0ca8035007a060c09282f704ba05b4719412580c207f423b403d9aaa3ec47f38ddb1e0239745268d1f1d8a068c2914035813a027c07a860727f2016c11d821304222bec04580ff07ee085400a859d030e045c07d85b1059216b403a84150c5e083c14b80350079045e4ec92771ca100f62df803d1a3e19d43458d5320363f247f2815f1f5d00f664a8cb1007a354207fc09d0c0e02240a94035813e03d404e805b0c0e2bec11d820f0422084c10a927527f20efc2d982970b5a0fdc03a84150b3a16bc00a892d030e16c407f819d032a06742df8125027e31e425a800301b611e480d84e3006a1eac64c8a45193e))))) (q (q (q (ReplayFast.packedGroup 6 0x5fe36c817f070247220e3c9e5062e32a44e091bd138d07160e28d4f0976352a0e2c4b7096a35220dbc5b500c106ce34b9011098501fe03f8819035f493c39741ad83b61b5c022419f9bb216b4030871106aa067c7a2838b0e5d068e0a086d7028503c607886e0801b00345a241a1801a2bda0cfc00d159106660068a32832b003446c418d801a47920c5c00d139d061e0068306830700344a8417d801a224a0b8c00d11e105be006882a82cf003449b415f801a24c20adc00d1729054e0068adc829f00345a0414d801a2d3a0a1c00d161d05060068b7a824b00344db411f801a2a4208cc00d14cd03f6006887481f700345d440d9801a263205bc00d140102861c586cd0b6616b418c8373158e0f7480e82c312f5027e0068b4c812f4a3c0e040378a1e0182008c31902a9003600680370d7a0e0c04f801102d6198c2ee8459012e42848868fb90781004604f86bd02d6027c1c18011001a00dc04b8ecf0b85027e0068383028200da008c037262200dc00686bd02d6198c002400d8022027c00686bd0871004601b809f27ee003498783e1070500361ac87ad001a028405b822521b600444cd832d0ee6203c1c440b78142003486d801112ae15bc53b40a1801a08dc0508928801b02dc35e80d9070624e400640d9806e198c2ee80b705f228c435e843e80f301e452f40bd81d218ea05bc0b704620e0c05e82b7006d02f605b80110e1902de953818c814303a49824037806e027e0088fba806f0e0c01b809f04460d6486d838910161dac19686d30d9e35aa04fc6bd013e24a201bc6d107061af401b80a1036646d4120403786320e2c792837303163cbc01b835d2501028611183830b4a0e24405876b21b61af414485af031a464c1ae8343246a04e204bc3830b4a1af4703809f012e19a474a90a10a1a20c4158409f8cd203a41f3885a812f03a435e84068023206404b86bd013e0e0c00886ab0a22143c1c4880b0fae1dac0508929044617e42f983bf0d3e02f433380b7078202441958057064a40a46c840bd8712202c3eb809f014224a411185f30d3e1dac19287e48143036446280110d5e0e0c11180970a1e0e2440587e70f8e018428280a10bde1af405e85d7204246fc0bd826f06ee34e431a87a7065502f60088383012e027c05e892e81b300441c18097013e02f41c4880b0fae469c2fc87e5077e248c36981212052453a05ec50f0a221aac333817d050d02ce33382c107e60b12008c38910161dac3eb8383013e004449480d9017a048491c83bf0d3602cc2f840bd81b202f41c1809f002224a41c4880b0fae4f6c1df869b10a608a436989fc81b30e0c04f8011125216940a2809680230e2440587d70706027c04b85ef0d7a088c93a8afb0be617e42e983bf1fda02f406c80b70476014c924805703fe0d7400881991af1036693a81a127b502f61c4880b0fae17e41df83831fda469c5d340b7803600ac74b814c81671a7c24640a18d9e028200fc01f00c10286369809f161900ce8368032813f025c3368e5b070502769fc8afc812f17bc1184079950a22b442c407583be4a2c1c58f7316ca1e22039c497274101b61c5928d004a2bb436680fd0b1e0ca2022c383171900fe2989230807b18640aa403580e6022a016c22b0659008e01e85af00460eac4904023a08a00f42d785b300461b3401a80d1125a053c0678333003200b42fe8615048e02841fb4035806a008c186803d283216cc04e803f00da01d4022859f0b3a17248f4813b020a01e446e407580da00fc01186cd208a00f4a0c85b3013a17342e587cd03f60cec05e80750662187495a848102ee463c00d8585064211b401e803501be180c1df90450696025c14d86d71546293c3988a60812f2a2452582ed14a501d62d9806d03f602f401186cd0f9a172c2e6803f007a506404e834903a61ab40458d0906262372036c03f00461b3401e85af283216cc04e80350b4201142e687cd03f201e41a48f5703a6235418e808b00da429499180751a1101e63669297067d011601f80230d9a00f42d79419013a00d42d685d1170e0c2c5528d93090100fe01186cd007a16bca0c85b3077e027401a85ad00c216fc0228aa500b2364c24091210692398c356831d06360c640428d11051a06742d085d1277e13548b98b87011646c4236826b05e2270c4e58167007d011601e85cb119e008c36685cd006a00f4a0c809d008a022c0fb8aa30dae050a022d0450f9a00f4a0c809d069600d43178477009201140a983df079e276466b87ae808b19c41df85ad00c201144ec81f905d61a148bc846d1396272440a89be808b1b5c4fc89d1127e26ec09389088047411401e94190b6602741a580350b5a0cdc1c8832f071605dc2d880450c62111c1868023028601e4451903108da09bc04889d90dae2a8c4e889e121fe23ba03ccaa500b203ea011d045006a0114186803d088e18c41978177066a0cdca0c809d004603ec02c88dc804700d4822803d0b5e01141868337066a506404e88d52122010c2238631084616c41c8837b0b660efc1a585ad00c21af42df81eb11460e843c287b700ea27640a993bb0046237428491e080eb02442368868808b1b2c1c59045066a0e4401e85af066e027401a808b283216cc2d6830d008a050c03a826d2832022c0fb89050b6236141bc88d113b2047c45180e11aa5) (ReplayFast.packedGroup 6 0x4c0ad80fb093a0014388814106aa43bc3b4908d008a0dd404f4045808a004c0ad800d000a0d7c2ee86630f2a02849ce9119210a26b2050c0130e2200141aa90ef0ed203ec24e850b03321aec9b9800d0ede1d1408f82cf044a06641aa82cf061a062c109860d06ba3f3a022c01302b605ac006c01301f61274002871102820d54043840b013e00348778769211a0dd2006c01301f6021c205809f232600342eb832b093a142c0028711062e059c09080d9025e01148c581990d7642c41df9028810f004c1aa814d01f612740028711024a061c6f44013810e004c6ec8005013e028400686d71552089c05b40d983f237f2050c1a323261274002809f06b6077c36b80d9024e184a043c0130496027c00281d7042a0282009c8191bb2077c043801281431b5c05b40878cce0a5c0a28e270235004e0eb8dd9000a0c5c24e816b0bba198c0d186d702860464186818b016e083c112876f0eae1ba415582a30d2a09bc23e865b00261a0c1ae8cc71f9901d62df8dd88043114c2c14005800a1cbc0d1818b1032021c08f871108ee089403a812500421d543b68187065901d603a8dd8810f1b5c55486d702321b5c0c58087044a02da043c6d7016e37640508199093a0c340b592fb0cfe027c1448457010e3d9a050cdd9093a229430586d701421dbc3e5820f0d420e2c2bf817b070e10fa050c7db0eae1fac8d481ef239e003404f8a0501b100163978dd9000a0282083c29b1a0d03b6136803081bb4a5c48a408d85863cf2014ccf119de0b746754025a5860182008c011228e18c431581630fe200946a192e31ff613e472580f4804b451c00886310c561ea428683ed07b217f476b802720c602e48224011802216745cf8011011a1b04286816f01da153c19b833903ce009436382450b4605c4083802901ba05542e98fe10b3a16940ff8371061a18dc36683e3175e3d0c03b812102a6110c132415390322044115841081db143401280110d8e09142d1808d0d8205c47f085a502a6041c014859d119a03b431b8fe103fe0094222843d08260c347a18fcb27be0b640828adf0cb905c6356831901722334178416f8022167404685a503fe009428683710d8220640b786ad06320ccc19783310172133c3f0913b02e23fec20d4171888a0c34472830b038d05be0838011011a1b042d2850d02aa054c2f682bd08f6213a0a9c1771ff5041e008808d0b3a16940ff80250a1a0dc43608029048a206400d802b005e0c6c0da899d1ae205546fc8f430ba6112c1df843d061a153c0f38337276a0dcc07e85f111ca1f7c0e387731eae110c2e2828a81fb07fc4d5844303a10236008859d1bb100a600885a3048a1694012808f004e005c0468f25047a00a407e87c102e205f4319816e8053005c0128027047a032401480110b4a16742868201050a46848e28df90c5e094c39f8048802316bc5cf85af23e63cec08388ed02a61a7c79d81211032451c012850d0ba60044193876f0fb6175c8f983bf0d8206140c180b90122024c1bf8660830b097c2fc41538b5e054c4764183826601640128d7108b60f4437141539e7647cc0908153077e07ea0a9d1f3077e009440c8477121240c20a7c20508ed050e24e847506be050c04f845708020c1c186818b0dae3ecc13a8118828711d424e867106be1d6c33188cd1fea066423a867106be19cc04f875b26ea1b3483c82508237050c0a9800d06561b5c092804501f60d5408f818d04821a8c397819f0235050e0a9800d0656050c0ca814f0b3a060c0ed8185016d065636a814c82a737642ce833b032a1b1c2ee832b06de03640c1814302a64c443908b6f0231065619d819526221cba0cac1df0d8e1774195859d06de1c8436b8141024a06545b7811e8677077c1ad82410b3a0cac19d833d0dae036219ec2410b3a0d040d6433b824a0d04022432b8b423762194c54701e90c8e04980608643133447041a18342010a189c0bb01e9092e36b8118831f092c1368060800b0224946818f02f60e2c002800d0626175c36686710c82068a189c0050766027a144c4cd051100163358004845708ac8ec802c860f132c14442f9a52e25ec069891485ef0f441ea84f885e725544d5841121d22622176c037048a14da041c08310823b040ac8d5885d3131448a42e388460f32045c42501150b76215808a85ab10b404542c3885e022a160c43501150ade2b6808a8567138404542ad884e022a14fc43701150a76201808a8537159404542998af616a2146c57b0a3d0a262bd846e832f15ec0cb419b8af6066a030c59300c10a1e232806084ff1634030426d88d20182135c5b700c109a62c38060831f063c030424b8a360182123c51d00c109162cb8060848316540304191832211c203ac5af00e9028698880a0846318bc37f410780b2041a0fec50f03f908b640c847e844f20641cf422185d6156a10fc02310dd087640c85448407008c101421590320ff20c4c0230311084e40c8268807f0ebc01f420f90324a4a102c819266507f6286902683f70d441d441f786a2152a0f5c5a3064507a6792871e83c3206475841df8e22075e36b8aa883ab03340aa41d39fa203d20e8c94713b628b438789e6838f071c36c89bb13a232a44f041c78d2e130c65489c682ff071c12f83bb02fe130c59e8ba310ae2a0a0e3c1c7045205fc26183571629)) (q (ReplayFast.packedGroup 6 0x13401d80550c5e3f2c0738f5500721cac37886fb02764c8c0ce810d22ce3a446dc815903723c6201dc00500aa050c0a780e7009a18bc7e58fa51eaa00ec39586f10df63ec409d8173033a3c648b383011b71053e043814d84c63d547c0833902c23a1a0a1d2db0099015602a804c81d718c40024055800a18c4294404d800a053c0a6814300aa18bc31893f915f649d47df8e3302a632bc11a81571cae03ac37c90e50099055ea0a90790cce051424a86e081d700140a78e41029a01543178fbf1c66054c657844b1c9e050c14b8725216a000a026c005029e390402a862f029a3efc71982cd0c62054c657804d0476081c0a18297042238ec13b835f04f218f48ac8e1b01d611147298afb24ea4fe411a8751282a381472b81cb09761e7a0a9c14f1c82039c0a182971cba015412e847702a60014011872b0246347c0ee92a082a70b3437a876521c1053e0a6814f20ee32ba0a7c005029a0ae472e81230ffe4c84824414d829a050c57e8e4120b6397416482e524b2048c657414d800a01540a784771c52050c14b862f010e053465780e700721cac37786f521ca1d940a88e33231e3f2c71d8335049a401c31e897a82a3039c16690e0829b001417a8055028638a4317814d1c66038646890b501c2000a0a7c00505ea38a40a180550c5e098c12a8caf1c6605368c790b5057d050e00280550c620c347208261046e38a414986d7154504ae13082290ffa2a8a02ace5d0256015472982c3283232ba0a0c6071501015609583b9000a04ac1d58055002208c202ac0050c3e38cc315860b02560504657837f1cbe0eac1fa91bb07de0154714847500060964809923f1c821ce418686fb052e1e920a0c00507560aec062913b04fa18ac0088cb48257397472782c1195e428c0958e411cba393c1608caf242e000c1568e5302ea38cc00e804d1c52404c3058e4a8257393c72e82c10b1232ba08fc11f1d7d049673b8f4702ae057470d412382e605b470d411f82a2397208dc41f0836004468041198bfa086204ac2b7012a2c5207dc0111a65036601a821c8153013c00880a881ab001401188ec81a7013c03540bd8c5e001205bc2dd24f502b600292e500462c52050c6d512f101a61598069141d027e4fb8b39167617541164097825e06ac0d2408f8c560012045c0ad00c101b640882fd27fd017e2ae887c80af200479c8f4701163cfa027c005208a0044047804f03ce07d2027c005009e015c047862f00be034c06090f5209a14e400d86af04a60b6202fc005009e015c2d185a509ae18c4363805f131641dc370405f800a169402f90990a5e013c02b8445089a168c26b808f0b3a07fc318824500221b1c186886d01ba4a3434c8237047e08e4058886708aa3a6202fc057011e167412280110a7201b405d4057800a023c2d2859d03fe013c318862f0b46004402f852f0542015c186809701ea13242b380d104f60c2c43382b4812f001402785a5011e18bc0088ffb23b9017e002808f009e18bc00885390d5e227404785a50b3a07fc2d1801101ea132402f408f8b4a16740ff8245002214cca0c807f154a0cdc19c814901b901fe0ff8096809f00142d2859d0b461b1c0ff804f0c5601fc043808f0a5a14cc75485fd215e025e1998aa4811f00447fd841d01ea17dc8fa83b0809f013c2d2859d03fe00447fd8097011e106406a896100bd025e00280110b4a168c0278ffb0b3a13e431b85f7046203d2047c04f0022167412285a309f203d404080c100db031448a404f8b4a16742998087009e0ccc0ff8ea91549013e299852d02ee37e402785a50b3a07fc55280110b464e9ca0e405f83ea2a9202bc6c700be47dc02b85fd014642ba02bc6c700ae017c8fb8533048a16742d1848300da08ec34e87bf011e123c6b9408f8f7e3f2c31b83d119ae00c415882d90ca6065c92386cc80bf14d43638fed0d1e14e491c805f093601fc92a81a71a3a0b1a043d045000901fe002863109f1017e002805f0a7214d43479239002201fc07a8087054218ac7e84087800a14e431882a080ff001436384d720da24642fb405f80be14e400885f701ea01fc1a383a280ff14e402b923920e9017e002868f247214e4008862f00fe122c26b80c500bd01fe00285350c5e1b1c347923900ae1a7429c80111d120b7c92c905b00bf03d4942842080af0014008801d0fde1b1c02f862f07c614e4025805700a23a2416282df23be416c21080f480bf1fbc2ce86c70036005c00c81eb003a004403f85390096015c028805f1d120b1420c82df226901fe3f7805b00aa3a24122859d0022447c82d891480eb35dc4c1405f80b213e407a404588ee08a4577402180460012006c08f06450016010800d24020012010c005017a003200fc0370352007a006c00d03bd004e0c78061048e00c2006cdd9001a16bc0d0400d9bb20014006802107f2004a010c05f0009004e40c81af0359003603f81ac800b01d400980fb0b5e021c009815b001a047c3888005008a0484091812b0142027c04b80050026003408f827304e2053407d849d0a160504388815f02ce21cc06d80b70ed242343ba802106ca0604229857c80430df41b08020812f004c0a6800d023e03ec388800502ce21cc0fc80b70ede1da43ab877506ce0d8c0bd839b012d02de009800d023e1c440a78004814305341a68476808b) (ReplayFast.packedGroup 6 0x1044042c5691c39011e071804680d3021c09d8333154a00840ff406789be2a9a028d05b2429013652b8a7301b2290a024c5ef1b01011e239812903b500e640b89bc80630bfc23b401f80420992007d15f018a00bc01c841b001e030c015801b003e021c09e803101ea05043d892bf01be128c082830d244a045c4bd40318056006c01380390c6e24ac00f8087027a0084061810301ee13e401880df08d6069c24c8609042246344bd83370f75007e0108039005e00ac01380470c6e0f9c6f5801f018a00440608914808f004400d8027005603140178039083613e407a919d1256335c00780c1074a011a01ecf5704c900e6013802b003617941278039010e00f43658628807300e4127801b005e009c66b802b0bca0d242a481548073093c00d802f004e335c060802b241a093c01780c5004e00ac00d85e50d9600e2023c0cf154900a6014829f05aa3cfa01fc47709ca01a46e58fdb1f4a404c7bb400f81e6040407c8087001e023c01e80f527f6073c01f80e6807b00bc06b400f9032021c01080f3020203e406280c3005e00ac013801b083618dc07a892b0c0e180c15881ff0a0a450c0074015808e02dc7ab400f803600bc0138cd7077e008495f8a8b03d238442288015254a0cd44bd82870afa1f243b687b9001e06c4077401588a20084137829110960a1c366837b0afa1f243e787b90ef20e34007c6d9020e076a004c02104ca0054043804d0bee046405f808f00a214c4008806b039e00f404680e5057a044419980590c2a0214688800f1ade0cbc3058047223e359c06d80351aaa352c6898ccb1a7a07142a08008808f293493d82c300cd003e00881eb001e348c0238048811b021c0268015017e046401080510a6200f40e78059011e046c1c780cb011a04740ff403d866200f2065c0110c2e09f40658a18811b0464043804d002a17dc05f8021011e014408d838f0a62073c02c83bf0696023431485e3023a44f4179411d8266010208dc13104ce1ab4198862880a317dc02880f4823302fc0438015009a17dc04786dd01ea340406bc61b028e1b3420b832f032102fe00a804d017e17dc07a84cf023502fe026801500fa02a604c8636811b33bc0468f468133013c467407d8dba04649914047949a235493d811d008d0146008804f00a214d2035c607054101460548511028d012e36a8cf4808f0b0c68140318cd218da011c899174900560118015009a00c4023804b004201f4665805100d633ba03ec01108cd01ae0ae8d5480c7013c008842122ea144429a40519a26013c00880eb00fa48b43ff8d091a5602f412a81d91a0607f4150404b806201340238011009e42d4880804b21ea01447b9900326961c8a028c04f089601aa023c031009a00540288d1301d614a409d8d011a0609546aa8d2b1a46416c1868089229600841648cef008e08a434b805f83e615a40ed40479a063514023819d061a0a5c17291d719260c4406d80990dfa1e3437c905b1a460b2405e80f50842017c90a86671c7e212c6a780bf074e0b8a02fc08900c6021c6ab86cd272e054c16d83370416353c0e68dce80a301340758529216a41b4880813b2742043408791b100420144163906d0a52440406b805f1f0236040958f2881af454c08e8f688177268434b84c30ff62e7a028c445272100c602680310176030c02892db017a094a028c04d006202ec06280c321ea4404008804f0ba202f413d8915006d00c6026801501d64e4c0188051017a021c198918f002a34ac6aa80e90022013419c8ccb02a2032406180d7049a07646a580f50a8201648a98a5110c20afa0a8c011009a094c13d802f029a07f2028cd55010e0b8419c8ccb207e0142018c031017a05420a9c089028a037c7f982af017e18fc5bc415185c24b6c129400582fe00120a7c1ed000905364a48004828f08c40024143843e001209fc4090009039e0a38004813b080c002409b8312001201cc8eb000900c600280eb2726340c695862f025600c401c405182ba33ba01cc0050c5e463c15f805125b6340416b4031a726463c10c919f211100560028039009a021c317801500620ce404d806f20b60b84153825305a600bc96d80f50022108204dc09b1fcd00c600280870c5e18c47c78fb11a46416c186809d054205340b9816100223c647488d0125b60c0481f810d066600c414081d4813b3ec403782d301ea44bc2e7916f02e63c6204dc1611d41005601c804d0046096400286310136027400a814281370c3411b8f68802b0014317863100de0044027809b1a122bec41e80150865008e23b802300ab1b5c4e84023800a11dc3178631004600ee36b86d5013d00e600280e70076097402a803904121cac37886f50e661d943188477029e04fc12e8150829f08bc14b826080ab01540268143800a01bc31885291f02026c0b08e87021a153499180f480ab00ec02680550022050c04dcf81013605849348e8682870974073803902d2234204dcf8102e63c3202ac0050c620044037804d27f22bec93a81a9013607f201dc005009a00ec008863100aa4e4c0a64055829e00ec02680050c5e013c008806f029a015429a80f50a22477202ac04f00b20f44298827b0286030c0998c7900a905367d8817302c23c649348e90828706d416b4055a7fe41c40ff8f4702c239da01dc04d25b60154043814d000a))) (q (q (ReplayFast.packedGroup 6 0x4eac36681ff000e0c8426488610cbe266415f86c700fe3424a0c8031025a252c408802b1c1100b6043801b00020014756831b283a173c01193ab000e008401680dd0182413403f402d805a024c076402d8cbe1b1c030400580360c74182834880031b3494b802103fe008c003801b0d561ab416c8349093e000407181d91d5a0bb400c85ff0062001420686850c9219440458e3f061a252c40880b51c1e382c70482430005001601080eb0bfa1774851897b0fda03d2000c01b0d5a0d2494b8021002206dc2a680010c6e17f42fd85dd0bbe037c4bd811305321fb43c380f480032064011801b0d5a0d2424f8011004a00c401081b70ba61b3400380eb000225ec0668051018641346b080af01fa009c15f800500ba27042b480ba800303ac3668651036e004401080230c92037c14c878700361ab41a4849f0c7a0004012854d0ba607fc0038027005a4ffc11689aa805b385c6fb8e0b1c1a384c64d806509761df410680711119009e1b586d70e91009601081ff000e1a5c05684110ad23c7c70e8ed51e6604a4084402380360c641c5813f252e1b3435582bd04424a2a003c819004a03ac013800708ee00e405e812100422e7c06a832d0ede1f6c83d8022804f009407580bd024200ba003c0070276022401381451a0200940758529037e3a2433380bd229600cc14091df01ea47740dd80210a9a38b4016802b009500b601280eb08ee00ae0108b9f045223b2013c007004a03ac29480bd1a0204ec96d801b0bda01cc24b813f26464b3c3df8027057e0b1417291df008a25ec07a89a30299009e0138819004a03ac00f8039003602f400392db1a0217b409f802102422e7c47280ff0bae1f7c05d8773117e00b49d64027804a03ac05e8021024200ac01280eb000e02f4039830d003614a400f8f570ad24b92012c0071a02008400d807d0bee003407a8f4909f2124c009c0950079003604380d71c95001e00d80210022001c357851105a6009a003c04f01be00440068021002600dc05e82f90722001c04d813324c6066c02780e30a6a506401280e900d60ffc337804500820992022c0210ffe475c8d8404180360afc180830a806f0094006804f0a6a01ac0038133026a00440108637006e073c1ea8040806f021ca0c81210036008427c8009039204c4133832f002a447c0424025809e026429a400d809e14d40359419000e04cc09a80110136048400d802100da00340128ead283a0c6c6848cd707d22ae417b8061001206f40e482a91c5a08a45cf4025810e2064027800d00da14d40359419000e04cc09a80110136004c090802106f60cbc19b8177061218dc0748ab7004a00240bd81bd036638b401b88192022011426f835315c500de36c80671531001e9428021009e004400d8007026e01643f786af004f00dc16c8082800f4a144ce802103fe004c00c8219021a17fc06985fd0bda506405e8e2d047244f40034013809e006c01380370a6a1fbc006806d01460f4468482b107b617ac08780130c9a037a051c63701f642aa036c037009e14d400680eb27ba17f405183a4804f0044013802100da14441698083922a0ba40a680c5062501b604380270022021419780d1009e048400d802102aa14d41f885fd107a506431b8ab7001201b448a905b245a0c2c15a83fb010501b6043804f004e0044042832f02aa192406f402f80421b54015c03b0d2d009e02780110036031c0f3839302921b342e78d090cfe02a429a401b810e008419a92970d9a4584177861d22c606d44bd801b017e009c96d82d3006e0e540428637018243d40fe80e909fd009e04383350d9a45840da801b004e026c3a8802f00560084036828d04d609a4951406d810e0cd43669161036a006c013809b0ea2008402781c2804f021c013804f066a1b348b0899d0a7a506401081ff06722a92013c087066a0ce43669161036a161401081ff1cc6267400d861d05de25ec31e821b042e081c017802b051a00c413f865f0cce0c34408894b1bee38347078ddf1c26042c1b082cb2205006e04383350d9a1874177897b22c2086c10b802b004e458c01080110b7606dc18f8e6925b6066c00780eb003607fc01880b31022252c6fb8e0d1c12384c1b089b88037021c19a86cd22c2009c1778e69036e16ec015831f0336004496d82d100da029407a83bf0035029608080f70381006e0438819003e004419a85bb0d9a458418f81b70056066c96d80db004e0bbc734800f01d600840da85050c3a25ec10d8217005e006c8b1833907ee472c04480a508a215f43e4876d0fb20a2c05886d515122a342fa8a4a81c7021c19b81e70109036e01087ff05ca475c0e0405b810e016c0b2823b011e18041e9815505620cbc0f840d9825e4b92036c143216a471403686ab0ea2070496d8d0105cd032e1729258817f021c19a86270d9902de17291de811b008407b805309fe022409c408580420372036c087066a12043664047853a35f2018c13b052e011c036830d00621e8404282371c461b5c01c4085852e03ac01a8ca31d52485c85180810c420e5412d801b01860a3a018c2fb006101b640c81db008e0a5c09d808d00420214112832d0ee21bac3de806d006a02540bc85270d4207dc435406d83fe03ac11b830d1c12388c036886a810b00840ff813b008e076c9ff808513ed023601081ff0d2e) (ReplayFast.packedGroup 5 0x2a9400e8337000a036c221802b0a9a0c3c07a805b005100ae0f3941d0bfe033a013c087000e006c87180b7154a110c19b81e7000a4a5c0e0808d0d5600962a480ce803b3d1c0918cee800b078c0118849022a489a000c0d5010e00940008337004207fc0038aa50196438c85a9419000a049c0018009002e00744354025810e000419b802103fe001c552832f088a053a00ec12700121a4c43640179c3a38543c58e16800b021c0008337004207fc0038aa50196438c85a9419065e008c00d8005087621b400b8317003a00944c1893f130e010c2ae81e10af203ac3108046804b00841818944803b07fc43589af134a04942ae8f3f1e7201ec6d54017927a25bc1818978800b00840118011036e02b400280a10985001640c8317237a01d2000c02103fe008c003801b252e1b34000809105d60884425897b000a192c9d58017283a3ab42e78249003a09ac0308adf154a42d44b080cb01e208cc4c5401da52e1b340008221000a005ca0e802500464eac01081ff000e006c06e80c1223e2a94a0c90b512c2438c7e1886d003a02b422a812901c2322200ec02100ea253440c8021252e1b340008221000a009400b941d03fe001c552807510961e1c87190b52832006c7568315004e46f47268992802f021c94b86cd00020884002802505d625ec325884b012200840ff8007003606dc1878e6901be055405c8299066644ec6cf8aa48003021c366802103fe001c00d8001002e03ac015830f02aa02e41998feb003a428c552402b8002001400b80eb004207fc003941d005a1b1c015402d80360004002941d0b9e3ab400b80eb00464eac010802d12f60be406480c30fda018404081d307ae4e6a016c001000a507400b80eb004207fc003866300570ec45524025800e006c008804f283a20fa00bc0070042005c012801105f20bb2012c01712f6030c366805124c618dc0118001000a4eac01081ff000e00ac012840d154a42d47e182be804b021c01081ff000e006c187815501720ccc2228aa4802f20640118001000a4eac0108017002206dc012802b0cce0514059865f0532123c244822324ba11441948155062a00ca015c031004207fc003801b061a08dc4a588111c1e37dc7058e0d1c2640b470440178c6e0004002929700363ab400b844500c601a200bc001000a507431b86cd004207fc003802d002e00ac1358baf00ee2a92015c819005a006c00080051d5a0c5431b80232756008406e911f005603a48e5802508a200bc05582bf044600ce19287690dda02b2017c8190062486c4a588fb0af900ae043802101ba447c060802d003a005c00d8001000a3ab4a0e86370046)) (q (ReplayFast.packedGroup 4 0x188400880c1001e006404a8295057e36fc004900f038200140cd886d036e01e41308057009200fc67380a721220a0c02640098196000405e80210286004404a8621216a006c00190ab1c72008c040800f052a36fc15f80071296204470e4003810e000405e80d70c360f940c940018002008c0038021000623dc91681dd1146394400480d4801b015423b400980420994010800901b206c2004c0010006050c01087ff013a04040058089000e006c004805d044600340758017003a170458a401d9032008c010856901de1dbc3ed803b173e07945bb40179962390c12e8e34801b00d404a8cb08017001c00d80ad025e007c02e8237214245ec075800d01e9000e0008007004203540138011003a506485a90e30382001409282a5103201bc0978097000638540058445002d0076010801d04c900460038011009e0bb429e80e328322a92013c0d50002001c01390b50382403c0bd8005000e0004a0c8da921c6008c01080290056017c2e3811e805720640d88b3f073a06ca014c001003e001ca0c8da921c601bc011802100560c5c0fb86d70daa06c404f802914bd00ae26181f300be2b4426f811e805303ac12b4027800e008498c801b154a001406d81c1004e1f0c1324027810e0ccc029802b0296118c3da823a803b021c01380070036) (q (ReplayFast.packedGroup 2 0x1b3415e861500490026010800903fe00240ee8021245a000471c88a3000e002c073920e80170c3400080bd000a023c11b801b0006002404e8101002a002c00640098002023c00d8237061a001405e80210022004a002c01b0002000c85580bd011e38e43058023000e0084a0c90b521c6050c06580812146) (ReplayFast.packedGroup 1 0x1080070046000404780bd00060014004800b154a07fc04e810116a20224536400b810e000419b833303ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31138 : (runProg 6 (evenMask 217) (s31138,get4 s31138 0) p31138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h96 h108 h111 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31138 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,Z7776,(R u1 Z5 1)⟩,⟨(R Z808 u96 96),(R (R Z5125 u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1771,Z6214,Z1771,Z1771⟩,⟨Z2596,Z7061,Z2596,Z2596⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4275 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1053,Z5292,Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),Z6714,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2864,Z7204,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z369 71),Z4594,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1199,(R Z5594 u96 96),Z1199,Z1199⟩,⟨(R Z2081 u120 120),Z6800,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3380,(R Z7388 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z615,(R Z4982 u96 96),Z615,Z615⟩,⟨(R Z1577 u63 63),(R Z5765 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6911,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3611,(R Z7557 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R (R Z5154 u84 84) u120 120),Z859,Z859⟩,⟨Z1817,Z6378,Z1817,Z1817⟩,⟨Z2651,Z7083,Z2651,Z2651⟩⟩,⟨⟨Z286,Z4416,Z286,Z286⟩,⟨(R Z1097 u30 30),(R (R Z5345 u90 90) u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1966,Z6736,Z1966,Z1966⟩,⟨(R u57 Z2947 57),Z7243,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4679,Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5617 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,(R Z6825 u108 108),Z2136,Z2136⟩,⟨Z3445,Z7436,Z3445,Z3445⟩⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨(R Z1627 u30 30),Z5841,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u126 Z2390 126),Z6936,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3665,Z7599,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4147 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5195 u90 90) u96 96),Z917,Z917⟩,⟨(R u116 Z1850 116),Z6470,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7123,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4458 u96 96) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),(R Z5397 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z6754,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z7289 u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4910 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5636 u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2198,Z6856,Z2198,Z2198⟩,⟨Z3506,Z7474,Z3506,Z3506⟩⟩,⟨⟨(R Z699 u94 94),(R Z5063 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1718,Z5998,Z1718,Z1718⟩,⟨(R u64 Z2471 64),Z6986,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3716,(R Z7663 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,(R Z5241 u96 96),Z981,Z981⟩,⟨Z1902,Z6578,Z1902,Z1902⟩,⟨(R Z2771 u125 125),(R Z7169 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5530,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z6780,Z2047,Z2047⟩,⟨Z3321,Z7326,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z555 12),(R Z4940 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1461,(R Z5684 u120 120),Z1461,Z1461⟩,⟨(R u12 Z2251 12),Z6887,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3547,Z7512,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5102 u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,Z6102,Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z7039,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3784,(R Z7714 u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3858,(R Z7787 u108 108),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5132 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z6310,Z1787,Z1787⟩,⟨Z2611,Z7068,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4287 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R Z5300 u120 120),Z1064,Z1064⟩,⟨Z1952,Z6719,Z1952,Z1952⟩,⟨(R u127 Z2869 127),(R Z7211 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4614,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1207,(R Z5599 u96 96),Z1207,Z1207⟩,⟨(R u57 Z2089 57),Z6807,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7402,Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z4987 u96 96),Z628,Z628⟩,⟨(R u91 Z1591 91),(R Z5776 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u111 Z2323 111),Z6919,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3632,Z7578,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4111 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z879,(R Z5163 u84 84),Z879,Z879⟩,⟨Z1822,Z6402,Z1822,Z1822⟩,⟨(R Z2665 u123 123),Z7090,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z291,(R Z4431 u96 96),Z291,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5350 u90 90) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1972,Z6740,Z1972,Z1972⟩,⟨(R u121 Z2953 121),Z7259,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4698 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1312 u58 58),(R Z5621 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6833,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3451,(R Z7440 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5033 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5850 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2396,Z6941,Z2396,Z2396⟩,⟨Z3677,Z7613,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4163 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u27 27),(R Z5201 u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1857,Z6506,Z1857,Z1857⟩,⟨Z2746,Z7139,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z325 71),(R Z4463 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z5406 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z6758,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7297,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4918 u84 84) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5645 u96 96),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u111 Z2228 111),Z6863,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3519,(R Z7485 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z704 u94 94),(R Z5067 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,(R Z6014 u108 108),Z1729,Z1729⟩,⟨(R u111 Z2482 111),Z7009,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3737,(R Z7674 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4220,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u52 52),Z5248,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1914,Z6610,Z1914,Z1914⟩,⟨(R u126 Z2815 126),Z7188,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4531,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5556 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,Z6785,Z2055,Z2055⟩,⟨Z3335,Z7334,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z559 12),(R Z4947 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1484,(R Z5695 u120 120),Z1484,Z1484⟩,⟨(R u12 Z2255 12),Z6891,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3563,Z7517,Z3563,Z3563⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5111 u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1756,Z6130,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z7043,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3805,Z7735,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R Z7808 u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5142 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z6334 u108 108),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z7072,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z5310 u120 120),Z1073,Z1073⟩,⟨Z1956,Z6725,Z1956,Z1956⟩,⟨Z2888,Z7222,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z4639 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5608 u96 96),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2117 121),Z6812,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,Z7412,Z3425,Z3425⟩⟩,⟨⟨Z644,Z5000,Z644,Z644⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5800,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u111 Z2336 111),Z6925,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3644,(R Z7584 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4126 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R (R Z5175 u84 84) u120 120),Z897,Z897⟩,⟨Z1829,Z6422,Z1829,Z1829⟩,⟨(R u116 Z2706 116),Z7101,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z295,(R Z4439 u96 96),Z295,Z295⟩,⟨Z1108,(R Z5365 u90 90),Z1108,Z1108⟩,⟨Z1976,(R Z6744 u108 108),Z1976,Z1976⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7267,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z459,(R Z4721 u120 120),Z459,Z459⟩,⟨(R u91 Z1369 91),(R Z5626 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2171,Z6840,Z2171,Z2171⟩,⟨Z3472,Z7455,Z3472,Z3472⟩⟩,⟨⟨Z682,Z5040,Z682,Z682⟩,⟨(R u65 Z1695 65),(R Z5869 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6954,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3694,(R Z7623 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z961 91),Z5229,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,Z6530,Z1871,Z1871⟩,⟨Z2757,(R Z7148 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),Z4478,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5510 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6764,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7301,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4927,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u12 Z1408 12),(R Z5660 u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2243,(R Z6870 u108 108),Z2243,Z2243⟩,⟨Z3527,Z7494,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z6046,Z1740,Z1740⟩,⟨(R (R Z2506 u108 108) u128 128),Z7017,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3756,Z7691,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4243 u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1025,Z5263,Z1025,Z1025⟩,⟨Z1922,(R Z6638 u108 108),Z1922,Z1922⟩,⟨Z2825,Z7194,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),Z4548,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R Z5584 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,(R Z6789 u108 108),Z2067,Z2067⟩,⟨Z3352,Z7342,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z563 12),Z4968,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5714 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2259,Z6895,Z2259,Z2259⟩,⟨Z3569,Z7530,Z3569,Z3569⟩⟩,⟨⟨Z774,(R (R Z5117 u84 84) u96 96),Z774,Z774⟩,⟨Z1760,Z6174,Z1760,Z1760⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7048,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3818,Z7748,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3903 u84 84),(R Z7839 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5150 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z6362,Z1813,Z1813⟩,⟨(R u116 Z2643 116),Z7076,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z268,Z4380,Z268,Z268⟩,⟨Z1077,(R (R Z5341 u90 90) u96 96),Z1077,Z1077⟩,⟨Z1961,Z6732,Z1961,Z1961⟩,⟨(R u57 Z2940 57),(R Z7234 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4659,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5612 u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2125 121),Z6821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3433,Z7418,Z3433,Z3433⟩⟩,⟨⟨Z650,Z5013,Z650,Z650⟩,⟨Z1614,(R Z5825 u120 120),Z1614,Z1614⟩,⟨(R u126 Z2382 126),Z6931,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3651,Z7591,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4140 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5184 u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u52 52),Z6446,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7112,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4447 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R (R Z5379 u90 90) u120 120),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z6750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z7278,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4904 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1375 91),(R Z5632 u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2186 u108 108),(R Z6844 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3500,(R Z7464 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z689,(R Z5059 u84 84),Z689,Z689⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6966,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3710,(R Z7648 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4180 u84 84) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z5237 u96 96),Z973,Z973⟩,⟨Z1893,Z6550,Z1893,Z1893⟩,⟨(R Z2766 u125 125),(R Z7159 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4499,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5514 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2033,Z6772,Z2033,Z2033⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7314,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z551 12),Z4932,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1413 12),Z5670,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2247,(R Z6880 u108 108),Z2247,Z2247⟩,⟨Z3533,Z7504,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5081 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z6066,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z7026,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,Z7706,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4263 u90 90) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R Z5274 u120 120),Z1046,Z1046⟩,⟨Z1928,(R Z6674 u108 108),Z1928,Z1928⟩,⟨(R Z2849 u63 63),(R Z7198 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4566,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,(R Z5590 u96 96),Z1191,Z1191⟩,⟨(R Z2077 u120 120),Z6795,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z572 12),(R Z4976 u120 120),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R Z1499 u125 125),Z5739,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2263,Z6903,Z2263,Z2263⟩,⟨Z3596,(R Z7542 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z799,(R (R Z5121 u84 84) u96 96),Z799,Z799⟩,⟨Z1764,Z6194,Z1764,Z1764⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7054,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R Z7755 u108 108),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R Z7778 u108 108),(R u1 Z6 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z5127 u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1773,Z6270,Z1773,Z1773⟩,⟨(R u116 Z2598 116),Z7062,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z194,(R Z4278 u90 90),Z194,Z194⟩,⟨Z1054,Z5294,Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),Z6716,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2865 127),Z7207,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4595,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1200,(R (R Z5595 u96 96) u120 120),Z1200,Z1200⟩,⟨(R Z2082 u120 120),Z6801,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3382,Z7398,Z3382,Z3382⟩⟩,⟨⟨Z620,(R Z4984 u96 96),Z620,Z620⟩,⟨(R (R Z1578 u27 27) u63 63),Z5768,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6912,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z7568,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5155 u84 84),Z864,Z864⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨Z2652,Z7084,Z2652,Z2652⟩⟩,⟨⟨Z287,(R Z4422 u96 96),Z287,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5346 u90 90) u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1968,Z6737,Z1968,Z1968⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7244 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4682 u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1302,(R Z5618 u96 96),Z1302,Z1302⟩,⟨Z2151,Z6829,Z2151,Z2151⟩,⟨Z3446,Z7437,Z3446,Z3446⟩⟩,⟨⟨Z657,Z5021,Z657,Z657⟩,⟨Z1659,Z5843,Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z6938,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3668,Z7605,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4150 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u27 27),(R Z5197 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1851,Z6494,Z1851,Z1851⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7124 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4459 u96 96) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),(R (R Z5400 u90 90) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z6755,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3204 126),Z7293,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R Z4911 u84 84),Z493,Z493⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5640 u96 96) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2204,Z6857,Z2204,Z2204⟩,⟨Z3509,(R Z7475 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R Z701 u94 94),(R Z5064 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,Z6002,Z1723,Z1723⟩,⟨Z2472,(R Z6988 u108 108),Z2472,Z2472⟩,⟨Z3725,Z7667,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4207,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z5243 u96 96),Z982,Z982⟩,⟨Z1903,Z6582,Z1903,Z1903⟩,⟨(R u126 Z2803 126),Z7173,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4515,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5536,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,Z6782,Z2052,Z2052⟩,⟨Z3325,(R Z7328 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z556 12),(R Z4941 u90 90),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5685,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),Z6888,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3548,Z7514,Z3548,Z3548⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5104 u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1753,Z6110,Z1753,Z1753⟩,⟨(R u121 Z2544 121),Z7040,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3786,Z7718,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3859,Z7798,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5135 u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z6318,Z1788,Z1788⟩,⟨Z2613,Z7069,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z5301,Z1067,Z1067⟩,⟨Z1953,Z6720,Z1953,Z1953⟩,⟨(R Z2874 u120 120),Z7216,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4623,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5600 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z6808,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,Z7405,Z3388,Z3388⟩⟩,⟨⟨Z631,(R (R Z4988 u96 96) u120 120),Z631,Z631⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5777,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u111 Z2325 111),Z6920,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3633,Z7581,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R (R Z5169 u84 84) u120 120),Z882,Z882⟩,⟨Z1823,Z6406,Z1823,Z1823⟩,⟨(R u116 Z2694 116),(R Z7091 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z292,(R Z4432 u96 96),Z292,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5352 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1973,Z6741,Z1973,Z1973⟩,⟨(R u121 Z2961 121),(R Z7261 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4699 u120 120),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5622 u96 96) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6834,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3454,Z7445,Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5036,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5860 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2428 111),(R Z6942 u108 108),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3689,(R Z7614 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4166 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z943 u27 27),(R (R Z5205 u90 90) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u116 Z1860 116),Z6510,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2749,(R Z7141 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z326 71),(R Z4464 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R (R Z5412 u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6759,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7298,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4921 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1394,(R (R Z5647 u96 96) u120 120),Z1394,Z1394⟩,⟨Z2230,Z6864,Z2230,Z2230⟩,⟨Z3521,Z7490,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z5069 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z6026,Z1734,Z1734⟩,⟨(R u111 Z2484 111),Z7011,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3738,Z7677,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4227,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u52 52),Z5249,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1919,(R Z6614 u108 108),Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z7189,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4539,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5563 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z6786,Z2057,Z2057⟩,⟨Z3337,Z7336,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z4949 u90 90) u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1485,(R Z5699 u120 120),Z1485,Z1485⟩,⟨Z2256,Z6892,Z2256,Z2256⟩,⟨Z3564,(R Z7518 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z758,(R (R Z5112 u84 84) u120 120),Z758,Z758⟩,⟨Z1757,Z6146,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z7044,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3806,Z7741,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7819 u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5145 u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,Z6350,Z1796,Z1796⟩,⟨(R Z2635 u52 52),Z7073,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R Z5336 u90 90),Z1074,Z1074⟩,⟨Z1957,Z6726,Z1957,Z1957⟩,⟨(R u64 Z2898 64),(R Z7223 u108 108),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4640 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5609 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),Z6813,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,Z7413,Z3427,Z3427⟩⟩,⟨⟨Z646,Z5002,Z646,Z646⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z5808 u120 120),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2346 u125 125),Z6926,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3645,Z7588,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4127 u84 84) u90 90),Z35,Z35⟩,⟨Z909,(R Z5176 u84 84),Z909,Z909⟩,⟨Z1831,Z6426,Z1831,Z1831⟩,⟨(R (R u116 Z2713 116) u120 120),Z7102,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z296,(R Z4442 u96 96),Z296,Z296⟩,⟨Z1109,(R (R Z5370 u90 90) u120 120),Z1109,Z1109⟩,⟨Z1977,Z6747,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7268 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,(R Z4722 u120 120),Z473,Z473⟩,⟨(R u91 Z1370 91),(R Z5627 u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2180,Z6841,Z2180,Z2180⟩,⟨Z3489,(R Z7457 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z683,Z5042,Z683,Z683⟩,⟨(R u65 Z1698 65),Z5954,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6955 u108 108),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3696,Z7637,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R Z5232 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1873,Z6538,Z1873,Z1873⟩,⟨Z2758,Z7153,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),Z4486,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5511 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6765,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7302,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4929,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1409,Z5663,Z1409,Z1409⟩,⟨Z2244,Z6873,Z2244,Z2244⟩,⟨Z3528,Z7495,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5078 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z6050,Z1741,Z1741⟩,⟨Z2507,(R Z7018 u108 108),Z2507,Z2507⟩,⟨Z3763,(R Z7693 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4247,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1028,(R Z5265 u120 120),Z1028,Z1028⟩,⟨Z1923,Z6650,Z1923,Z1923⟩,⟨Z2826,Z7195,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z362 71),Z4559,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1177,(R Z5587 u96 96),Z1177,Z1177⟩,⟨Z2069,Z6792,Z2069,Z2069⟩,⟨Z3353,Z7347,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z564 12),Z4971,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5729 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u12 Z2260 12),Z6896,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3570,Z7533,Z3570,Z3570⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5118 u84 84) u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1761,Z6178,Z1761,Z1761⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7049 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3820,Z7749,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4059 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5151 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z6366,Z1814,Z1814⟩,⟨(R u116 Z2645 116),Z7077,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z269,Z4391,Z269,Z269⟩,⟨Z1079,(R (R Z5342 u90 90) u96 96),Z1079,Z1079⟩,⟨Z1962,Z6733,Z1962,Z1962⟩,⟨(R u57 Z2941 57),Z7240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4662 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5613 u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),Z6822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3437,(R Z7419 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z651,Z5015,Z651,Z651⟩,⟨(R u64 Z1615 64),(R Z5829 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2384 126),Z6932,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3653,Z7592,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4142 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5187 u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,Z6450,Z1845,Z1845⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7113,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4450 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R Z5380 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z6751,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z7279 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4905 u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1378 91),(R Z5633 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2187,Z6850,Z2187,Z2187⟩,⟨Z3501,Z7468,Z3501,Z3501⟩⟩,⟨⟨Z691,(R (R Z5060 u84 84) u96 96),Z691,Z691⟩,⟨(R u65 Z1704 65),Z5978,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z6967 u108 108),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3712,Z7654,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4182 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z975,(R Z5238 u96 96),Z975,Z975⟩,⟨Z1894,(R Z6554 u108 108),Z1894,Z1894⟩,⟨(R Z2767 u125 125),Z7162,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z334,(R Z4502 u120 120),Z334,Z334⟩,⟨(R u7 Z1148 7),(R (R Z5518 u96 96) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z6773,Z2041,Z2041⟩,⟨Z3317,(R Z7316 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z552 12),Z4933,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1414 12),Z5673,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2248,Z6884,Z2248,Z2248⟩,⟨Z3534,Z7506,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5082 u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,Z6074,Z1749,Z1749⟩,⟨(R u121 Z2535 121),(R Z7027 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,Z7707,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4267 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1047,Z5279,Z1047,Z1047⟩,⟨Z1931,Z6686,Z1931,Z1931⟩,⟨(R Z2850 u63 63),Z7201,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4575,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,(R Z5591 u96 96),Z1193,Z1193⟩,⟨Z2078,Z6796,Z2078,Z2078⟩,⟨Z3373,Z7377,Z3373,Z3373⟩⟩,⟨⟨Z599,(R Z4979 u96 96),Z599,Z599⟩,⟨Z1553,(R Z5750 u120 120),Z1553,Z1553⟩,⟨Z2295,Z6905,Z2295,Z2295⟩,⟨Z3608,Z7547,Z3608,Z3608⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5122 u84 84) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1765,Z6202,Z1765,Z1765⟩,⟨(R u116 Z2587 116),Z7055,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3825,(R Z7759 u108 108),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,Z7782,(R u1 Z7 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5128 u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1776,Z6294,Z1776,Z1776⟩,⟨(R u116 Z2599 116),Z7063,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R Z5295 u120 120),Z1056,Z1056⟩,⟨(R (R Z1950 u46 46) u54 54),Z6717,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2866 127),Z7209,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z386,Z4598,Z386,Z386⟩,⟨Z1203,(R Z5596 u96 96),Z1203,Z1203⟩,⟨Z2083,(R Z6802 u108 108),Z2083,Z2083⟩,⟨Z3384,Z7400,Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4985 u96 96),Z621,Z621⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5771 u120 120),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6913 u108 108),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3615,Z7572,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4091,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R Z5158 u84 84),Z875,Z875⟩,⟨Z1819,(R Z6386 u108 108),Z1819,Z1819⟩,⟨Z2655,Z7087,Z2655,Z2655⟩⟩,⟨⟨Z288,(R Z4424 u96 96),Z288,Z288⟩,⟨(R Z1099 u54 54),(R (R Z5348 u90 90) u96 96),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1969,Z6738,Z1969,Z1969⟩,⟨(R u121 Z2951 121),Z7251,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4683 u120 120),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5619 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6831,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3447,Z7438,Z3447,Z3447⟩⟩,⟨⟨Z663,(R Z5026 u120 120),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5844 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),Z6939,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3671,Z7607,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4154 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R Z5198 u90 90),Z940,Z940⟩,⟨(R u116 Z1854 116),Z6498,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7131,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4460 u96 96) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z5401 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6756,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u126 Z3205 126),Z7294,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4914 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5641 u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2212 u47 47),Z6858,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3512,Z7478,Z3512,Z3512⟩⟩,⟨⟨(R Z702 u94 94),(R Z5065 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,Z6006,Z1724,Z1724⟩,⟨(R u64 Z2473 64),Z6995,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3733,(R Z7669 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,(R (R Z5244 u96 96) u120 120),Z984,Z984⟩,⟨Z1905,Z6602,Z1905,Z1905⟩,⟨(R u126 Z2806 126),Z7179,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4523,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5539 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,Z6783,Z2053,Z2053⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z557 12),(R Z4945 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5690 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2253,Z6889,Z2253,Z2253⟩,⟨Z3550,Z7515,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R Z5108 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z6118,Z1754,Z1754⟩,⟨(R u121 Z2547 121),Z7041,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3801,(R Z7719 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7799 u108 108),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5138 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1789,Z6322,Z1789,Z1789⟩,⟨Z2629,Z7070,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4299 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5304 u120 120),Z1070,Z1070⟩,⟨Z1954,Z6723,Z1954,Z1954⟩,⟨(R u64 Z2886 64),Z7217,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5605 u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u121 Z2112 121),Z6810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3390,Z7406,Z3390,Z3390⟩⟩,⟨⟨Z632,(R Z4989 u96 96),Z632,Z632⟩,⟨(R u127 Z1594 127),(R Z5786 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u111 Z2332 111),Z6922,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3635,Z7582,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4123 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z885,(R Z5172 u84 84),Z885,Z885⟩,⟨Z1825,Z6410,Z1825,Z1825⟩,⟨(R u116 Z2695 116),Z7096,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z293,(R Z4434 u96 96),Z293,Z293⟩,⟨Z1103,(R (R Z5360 u90 90) u120 120),Z1103,Z1103⟩,⟨Z1974,Z6742,Z1974,Z1974⟩,⟨(R u121 Z2962 121),Z7265,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4711 u120 120),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5623 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2167,(R Z6835 u108 108),Z2167,Z2167⟩,⟨Z3456,Z7447,Z3456,Z3456⟩⟩,⟨⟨Z679,Z5038,Z679,Z679⟩,⟨(R u65 Z1692 65),(R Z5863 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6951,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3690,Z7618,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4167 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z954 91),(R Z5206 u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u116 Z1863 116),Z6514,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2751,Z7146,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z327 71),Z4471,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R (R Z5415 u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z6760 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7299,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4924 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1405,(R Z5648 u96 96),Z1405,Z1405⟩,⟨(R u111 Z2233 111),(R Z6865 u108 108),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3522,Z7491,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5070 u84 84) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R u111 Z2489 111),(R Z7012 u108 108),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3739,Z7689,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z996 u52 52),(R Z5255 u120 120),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1920,Z6626,Z1920,Z1920⟩,⟨(R u126 Z2818 126),Z7191,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4543 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5569 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,Z6787,Z2058,Z2058⟩,⟨Z3341,Z7337,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z561 12),(R Z4950 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1487,(R Z5702 u120 120),Z1487,Z1487⟩,⟨(R u12 Z2257 12),Z6893,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3566,Z7526,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5115 u84 84) u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1758,Z6150,Z1758,Z1758⟩,⟨Z2556,Z7046,Z2556,Z2556⟩,⟨Z3808,Z7742,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7823 u108 108),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,Z6354,Z1799,Z1799⟩,⟨(R u116 Z2640 116),Z7074,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z247,(R Z4370 u96 96),Z247,Z247⟩,⟨Z1075,(R (R Z5337 u90 90) u120 120),Z1075,Z1075⟩,⟨Z1959,(R Z6727 u108 108),Z1959,Z1959⟩,⟨(R (R Z2901 u52 52) u54 54),Z7227,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z424 65),Z4650,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,(R Z5610 u96 96),Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z6814 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3428,Z7415,Z3428,Z3428⟩⟩,⟨⟨Z647,Z5006,Z647,Z647⟩,⟨Z1611,(R Z5814 u120 120),Z1611,Z1611⟩,⟨(R u126 Z2377 126),Z6927,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3647,Z7589,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4138 u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5180 u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z6430,Z1833,Z1833⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z7103 u108 108),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨Z298,(R Z4443 u96 96),Z298,Z298⟩,⟨Z1112,(R Z5375 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6748,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7273,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,(R Z4723 u120 120),Z484,Z484⟩,⟨(R u91 Z1372 91),(R (R Z5629 u96 96) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2183 u108 108),Z6842,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3491,Z7461,Z3491,Z3491⟩⟩,⟨⟨Z685,(R Z5044 u120 120),Z685,Z685⟩,⟨(R u65 Z1700 65),Z5958,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6961,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3707,(R Z7639 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4178 u84 84) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R Z5235 u96 96),Z971,Z971⟩,⟨Z1876,Z6542,Z1876,Z1876⟩,⟨Z2761,(R Z7154 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),Z4490,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5512 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z6766,Z2030,Z2030⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7303 u108 108),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),Z4930,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1410 12),Z5665,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2245,(R Z6874 u108 108),Z2245,Z2245⟩,⟨Z3530,Z7496,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5079 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z6058,Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z7022,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,Z7699,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z164,Z4248,Z164,Z164⟩,⟨Z1032,Z5268,Z1032,Z1032⟩,⟨Z1924,Z6654,Z1924,Z1924⟩,⟨Z2828,Z7196,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5588 u96 96),Z1182,Z1182⟩,⟨Z2071,Z6793,Z2071,Z2071⟩,⟨Z3357,(R Z7349 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z565 12),Z4974,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5732,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),(R Z6897 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3589,Z7539,Z3589,Z3589⟩⟩,⟨⟨Z782,(R (R Z5119 u84 84) u96 96),Z782,Z782⟩,⟨Z1762,Z6182,Z1762,Z1762⟩,⟨(R (R Z2584 u52 52) u58 58),Z7052,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3821,(R Z7750 u108 108),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4071 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5152 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z6370,Z1815,Z1815⟩,⟨(R u116 Z2646 116),(R Z7078 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z270,(R Z4411 u120 120),Z270,Z270⟩,⟨Z1082,(R (R Z5343 u90 90) u96 96),Z1082,Z1082⟩,⟨Z1963,Z6734,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7241,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4663 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5614 u96 96) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),Z6823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z7428,Z3441,Z3441⟩⟩,⟨⟨Z652,Z5017,Z652,Z652⟩,⟨(R u64 Z1616 64),(R Z5835 u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2386 126),Z6933,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3661,(R Z7593 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4144 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R (R Z5190 u84 84) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1847 116),Z6454,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2719,(R Z7114 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R Z4451 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,(R Z5384 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1993 7),Z6752,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7282,Z3071,Z3071⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4907 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1379 91),(R Z5634 u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2188 u108 108),Z6851,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3503,Z7469,Z3503,Z3503⟩⟩,⟨⟨Z693,(R Z5061 u84 84),Z693,Z693⟩,⟨Z1706,Z5986,Z1706,Z1706⟩,⟨(R u111 Z2449 111),Z6976,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3713,Z7660,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,(R Z4191 u90 90),Z88,Z88⟩,⟨Z976,(R Z5239 u96 96),Z976,Z976⟩,⟨Z1895,Z6570,Z1895,Z1895⟩,⟨(R Z2769 u125 125),(R Z7163 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4503 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),(R Z5519 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,(R Z6775 u108 108),Z2042,Z2042⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z553 12),(R Z4934 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5677 u120 120),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u12 Z2249 12),Z6885,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3545,Z7507,Z3545,Z3545⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1750,Z6082,Z1750,Z1750⟩,⟨(R u121 Z2538 121),(R Z7033 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3782,(R Z7708 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4271 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,(R Z5282 u120 120),Z1049,Z1049⟩,⟨Z1937,(R Z6698 u108 108),Z1937,Z1937⟩,⟨(R Z2851 u63 63),Z7202,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4579 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1195,(R Z5592 u96 96),Z1195,Z1195⟩,⟨(R Z2079 u120 120),Z6798,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3375,Z7383,Z3375,Z3375⟩⟩,⟨⟨Z606,(R Z4980 u96 96),Z606,Z606⟩,⟨Z1556,Z5754,Z1556,Z1556⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6906,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3609,(R Z7548 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5123 u84 84) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1767,Z6206,Z1767,Z1767⟩,⟨(R u116 Z2589 116),Z7058,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3829,(R Z7765 u108 108),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R Z7783 u108 108),(R u1 Z11 1)⟩,⟨Z811,(R Z5129 u84 84),Z811,Z811⟩,⟨Z1777,Z6306,Z1777,Z1777⟩,⟨(R u116 Z2602 116),(R Z7064 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z5296,Z1058,Z1058⟩,⟨Z1951,Z6718,Z1951,Z1951⟩,⟨(R u127 Z2868 127),Z7210,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z387,(R Z4610 u120 120),Z387,Z387⟩,⟨Z1205,(R Z5598 u96 96),Z1205,Z1205⟩,⟨(R u57 Z2086 57),Z6806,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,Z7401,Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4986 u96 96),Z625,Z625⟩,⟨(R u91 Z1590 91),Z5772,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 Z2322 111),Z6918,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3620,(R Z7574 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z877,(R (R Z5162 u84 84) u120 120),Z877,Z877⟩,⟨Z1820,Z6398,Z1820,Z1820⟩,⟨Z2658,Z7089,Z2658,Z2658⟩⟩,⟨⟨Z290,(R Z4427 u96 96),Z290,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5349 u90 90) u96 96) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1971,Z6739,Z1971,Z1971⟩,⟨(R u121 Z2952 121),(R Z7253 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4688,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5620 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6832,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3449,Z7439,Z3449,Z3449⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5032,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5847 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),Z6940,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,(R Z7608 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u27 27),(R Z5199 u90 90),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u116 Z1856 116),Z6502,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7133 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4462 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),(R (R Z5405 u90 90) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),Z6757,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3207 126),Z7295,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4915 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5644 u96 96) u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u111 Z2226 111),(R Z6859 u108 108),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3517,(R Z7479 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z703 u94 94),(R Z5066 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z6010,Z1726,Z1726⟩,⟨(R u64 Z2474 64),Z7003,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3735,Z7673,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4218,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,(R Z5245 u96 96),Z987,Z987⟩,⟨Z1908,Z6606,Z1908,Z1908⟩,⟨(R u126 Z2807 126),Z7182,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4530,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R Z5548 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,Z6784,Z2054,Z2054⟩,⟨Z3328,Z7333,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z558 12),(R Z4946 u90 90),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5691,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,Z6890,Z2254,Z2254⟩,⟨Z3551,Z7516,Z3551,Z3551⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5109 u84 84),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1755,Z6126,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z7042,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3803,(R Z7723 u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R Z7804 u108 108),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5141 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6326,Z1790,Z1790⟩,⟨Z2632,Z7071,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4303 u90 90) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z5307 u120 120),Z1072,Z1072⟩,⟨Z1955,Z6724,Z1955,Z1955⟩,⟨(R u64 Z2887 64),Z7221,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4635,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5606 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6811,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3424,(R Z7407 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z635,(R Z4999 u120 120),Z635,Z635⟩,⟨(R u127 Z1595 127),(R Z5793 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2334 111),Z6924,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R Z5174 u84 84),Z887,Z887⟩,⟨Z1827,Z6418,Z1827,Z1827⟩,⟨(R u116 Z2700 116),Z7097,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z294,(R Z4435 u96 96),Z294,Z294⟩,⟨Z1106,(R Z5361 u90 90),Z1106,Z1106⟩,⟨Z1975,Z6743,Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z7266,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4715,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1368 91),(R Z5625 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2169,Z6838,Z2169,Z2169⟩,⟨Z3469,(R Z7449 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z680,(R Z5039 u120 120),Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5866 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6953,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3691,(R Z7619 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4170 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z958 91),(R Z5222 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1866 u108 108),(R Z6518 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2755,Z7147,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z328 71),Z4474,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5509 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6763,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7300,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4926,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1406 12),(R (R Z5650 u96 96) u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6869,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3524,Z7493,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R Z5071 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,Z6034,Z1739,Z1739⟩,⟨Z2495,Z7016,Z2495,Z2495⟩,⟨Z3741,Z7690,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4239,Z141,Z141⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨Z1921,Z6634,Z1921,Z1921⟩,⟨(R Z2821 u120 120),Z7193,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4547,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5574 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z6788,Z2061,Z2061⟩,⟨Z3351,Z7338,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z562 12),(R Z4966 u96 96),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1490,(R Z5705 u120 120),Z1490,Z1490⟩,⟨(R u12 Z2258 12),Z6894,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3568,(R Z7527 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5116 u84 84) u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1759,(R Z6154 u108 108),Z1759,Z1759⟩,⟨Z2560,Z7047,Z2560,Z2560⟩,⟨Z3809,(R Z7744 u108 108),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7833 u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5148 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z6358,Z1808,Z1808⟩,⟨(R u116 Z2642 116),Z7075,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z267,(R Z4371 u96 96),Z267,Z267⟩,⟨Z1076,(R (R Z5340 u90 90) u96 96),Z1076,Z1076⟩,⟨Z1960,Z6731,Z1960,Z1960⟩,⟨(R u57 Z2939 57),Z7232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4651,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5611 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3430,Z7417,Z3430,Z3430⟩⟩,⟨⟨Z649,Z5012,Z649,Z649⟩,⟨Z1612,(R Z5820 u120 120),Z1612,Z1612⟩,⟨(R u126 Z2380 126),(R Z6928 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3649,Z7590,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4139 u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5181 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R Z6434 u108 108),Z1836,Z1836⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7107,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4446 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5376 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6749,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7274 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4724 u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1373 91),(R Z5630 u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2185 u108 108),Z6843,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3498,Z7462,Z3498,Z3498⟩⟩,⟨⟨Z687,(R Z5054 u120 120),Z687,Z687⟩,⟨(R u65 Z1701 65),Z5962,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6965,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3708,Z7646,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4179 u84 84) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,(R Z5236 u96 96),Z972,Z972⟩,⟨Z1879,Z6546,Z1879,Z1879⟩,⟨Z2764,Z7158,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),Z4498,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5513 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2031,Z6768,Z2031,Z2031⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7308,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4931,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u12 Z1411 12),(R Z5669 u120 120),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2246 12),Z6877,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3531,(R Z7497 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5080 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z6062,Z1744,Z1744⟩,⟨(R u57 Z2512 57),(R Z7023 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,Z7705,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4262 u90 90) u96 96),Z180,Z180⟩,⟨Z1044,Z5271,Z1044,Z1044⟩,⟨Z1925,Z6670,Z1925,Z1925⟩,⟨Z2848,Z7197,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4563,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1187,(R Z5589 u96 96),Z1187,Z1187⟩,⟨Z2074,Z6794,Z2074,Z2074⟩,⟨Z3359,Z7356,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z566 12),Z4975,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5735 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2262 12),Z6900,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3595,Z7541,Z3595,Z3595⟩⟩,⟨⟨Z788,(R (R Z5120 u84 84) u96 96),Z788,Z788⟩,⟨Z1763,Z6190,Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),Z7053,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,Z7754,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z5153 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,Z6374,Z1816,Z1816⟩,⟨(R u116 Z2649 116),Z7082,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z285,(R Z4412 u120 120),Z285,Z285⟩,⟨Z1088,(R (R Z5344 u90 90) u96 96),Z1088,Z1088⟩,⟨Z1965,Z6735,Z1965,Z1965⟩,⟨(R u57 Z2946 57),Z7242,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5615 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z6824,Z2131,Z2131⟩,⟨Z3443,(R Z7430 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z653,(R Z5018 u120 120),Z653,Z653⟩,⟨Z1623,(R Z5840 u120 120),Z1623,Z1623⟩,⟨(R u126 Z2388 126),Z6935,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3663,Z7596,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4146 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5194 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,Z6466,Z1848,Z1848⟩,⟨Z2735,Z7122,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4455 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),(R (R Z5394 u90 90) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),Z6753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7283 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4908 u84 84) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1384 91),(R (R Z5635 u96 96) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2189,(R Z6852 u108 108),Z2189,Z2189⟩,⟨Z3505,(R Z7470 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z696,(R Z5062 u84 84),Z696,Z696⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨Z2454,(R Z6978 u108 108),Z2454,Z2454⟩,⟨Z3715,Z7661,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4203 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,(R Z5240 u96 96),Z978,Z978⟩,⟨Z1900,Z6574,Z1900,Z1900⟩,⟨(R Z2770 u125 125),Z7166,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4504 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5529 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z6779,Z2044,Z2044⟩,⟨Z3319,Z7322,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z4939 u90 90) u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1447,Z5678,Z1447,Z1447⟩,⟨Z2250,Z6886,Z2250,Z2250⟩,⟨Z3546,(R Z7508 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5086 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,Z6098,Z1751,Z1751⟩,⟨(R u121 Z2541 121),Z7038,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3783,Z7713,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4274 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1051,(R Z5289 u120 120),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z6713,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),Z7203,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4582,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R Z5593 u96 96),Z1197,Z1197⟩,⟨(R Z2080 u120 120),Z6799,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3378,(R Z7384 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z609,(R Z4981 u96 96),Z609,Z609⟩,⟨(R Z1574 u27 27),Z5759,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6909,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3610,Z7552,Z3610,Z3610⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z5124 u84 84) u96 96) u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1770,Z6210,Z1770,Z1770⟩,⟨(R u116 Z2590 116),Z7060,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3830,Z7770,Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31138 ok31138)
