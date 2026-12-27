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
private def s20794 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116555749425192) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 666607515802435592) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1098999269653364932) (lf 3178833)) (node (node (lf 1269899) (lf 1117010363385823284) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 6272586616372495335436) (lf 1450033) (lf 1450033)) (lf 123159933796510) (lf 1116978478823964700)) (node (node (lf 1220629) (lf 9150566961834990714964) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 7674611236765148987428) (lf 55530505183301) (lf 55530505183301)) (lf 15772246187) (lf 1026932871938015243)) (node (node (lf 121506840682645) (lf 1103478675124649996) (lf 121506840682645) (lf 121506840682645)) (lf 8634058123378647646346) (lf 3293455) (lf 1026906483658653724))) (node (node (node (lf 1597579) (lf 837764092583641132) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 6125057697579801018376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5973401685) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 9150503897146556252218) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363446580124630417428) (lf 7305586274501646270484) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15772459235) (lf 900814488306286603)) (node (node (lf 10671546515) (lf 9150611998930776129622) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289221) (lf 7674737338654227218470) (lf 117111747289221) (lf 117111747289221)) (lf 974947) (lf 116557561593940)) (node (node (lf 10671579287) (lf 1103472079396962336) (lf 10671579287) (lf 10671579287)) (lf 114912724033677) (lf 3309861) (lf 9150503880653881835548))) (node (node (node (lf 10000343173) (lf 8265096202707324796972) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510458404) (lf 792708307113869320) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8120901705) (lf 3285391)) (node (node (lf 1187857) (lf 9150503904843137646664) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 7674737328758622568468) (lf 34638576050203) (lf 34638576050203)) (lf 125909316706469) (lf 116557561364532)) (node (node (lf 5972959241) (lf 1035951067114553440) (lf 5972959241) (lf 5972959241)) (node (lf 1035937878814244998) (lf 891820484265033796) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2007253) (lf 1117012562409111563)) (node (node (lf 2885984291) (lf 1103490771497566246) (lf 2885984291) (lf 2885984291)) (lf 62128917192781) (lf 3178801) (lf 9150593952646429409308))) (node (node (node (lf 1630343) (lf 954865381221548084) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 5903624713299868942348) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14832853197) (lf 3219847)) (node (node (lf 11879456905) (lf 9150539935839179931724) (lf 11879456905) (lf 11879456905)) (node (lf 12349472928) (lf 7674737329858134196246) (lf 12349472928) (lf 12349472928)) (lf 16711999689) (lf 1116994971229945914)) (node (node (lf 6862900449933387776138) (lf 1103469878763061256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13490512009) (lf 3318163) (lf 1117018061242564708)) (node (node (lf 55528894341157) (lf 1103490773510832196) (lf 55528894341157) (lf 55528894341157)) (lf 14295916739) (lf 3350935) (lf 136347495333928)))) (node (node (node (node (lf 548899) (lf 1117010363385823272) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 7674512142180183867400) (lf 31339370061863) (lf 31339370061863)) (lf 1098999269653250196) (lf 3391829)) (node (node (lf 42334217805837) (lf 123152819290164) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 6789149493632830849036) (lf 11879702701) (lf 11879702701)) (lf 6510223393) (lf 109960223064104)) (node (node (lf 5704687637) (lf 1026937270790029396) (lf 5704687637) (lf 5704687637)) (node (lf 97926681079912863791333380) (lf 891802892078989348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726061) (lf 112159515082828)) (node (node (lf 990879889489084556) (lf 1103472078591655956) (lf 990879889489084556) (lf 990879889489084556)) (lf 44535388921869) (lf 3162395) (lf 7822194192156302082076))) (node (node (node (lf 7158066364012550996100) (lf 981879282806980652) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 7305649318299359805448) (lf 129204227498147) (lf 129204227498147)) (lf 66526426882121) (lf 3391845)) (node (node (lf 647215) (lf 8265105217603160948794) (lf 647215) (lf 647215)) (node (lf 12416508055) (lf 6272631656766815633428) (lf 12416508055) (lf 12416508055)) (lf 15504007363) (lf 1008900880973791243)) (node (node (lf 2214780949) (lf 9150639020528540401750) (lf 2214780949) (lf 2214780949)) (node (lf 8412634141899923931268) (lf 792726998811541546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811059) (lf 1008923973335646294)) (node (node (lf 6509830173) (lf 1103490771094913056) (lf 6509830173) (lf 6509830173)) (lf 8707854109071898132676) (lf 3260711) (lf 8412670146501176623132))) (node (node (node (lf 11074117765) (lf 9150548925446248644652) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510409228) (lf 7305793433487435923464) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 190221619118106) (lf 3391859)) (node (node (lf 5435957261) (lf 9150539933640156676168) (lf 5435957261) (lf 5435957261)) (node (lf 12550815898) (lf 936830092259754004) (lf 12550815898) (lf 12550815898)) (lf 9003074083391570215076) (lf 125351036878859)) (node (node (lf 10330573028833030733832) (lf 1117015860944175200) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 44535120453701) (lf 936857580050448454) (lf 44535120453701) (lf 44535120453701)) (lf 2039929) (lf 1053965465221333003)) (node (node (lf 12013838499) (lf 1103478677137915946) (lf 12013838499) (lf 12013838499)) (lf 123709085556881) (lf 3375413) (lf 9150638988642703196188))) (node (node (node (lf 79174032212100) (lf 109958679560244) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 6493920523659648335884) (lf 3288719403) (lf 3288719403)) (lf 15101304989) (lf 85770967089180)) (node (node (lf 14027202705) (lf 1008918474234003532) (lf 14027202705) (lf 14027202705)) (node (lf 5033746499) (lf 6272631660065350516762) (lf 5033746499) (lf 5033746499)) (lf 136354878750920) (lf 963880280480464968)) (node (node (lf 8043618172539877081226) (lf 1103478674856214536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14027399305) (lf 3211529) (lf 1117019159478976523)) (node (node (lf 125905692565637) (lf 134704133767248) (lf 125905692565637) (lf 125905692565637)) (lf 14430134419) (lf 3162439) (lf 954873077803057192)))) (node (node (node (node (lf 1204357) (lf 123152819290152) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 7231799291609604079624) (lf 26940786647049) (lf 26940786647049)) (lf 14430134471) (lf 3539285)) (node (node (lf 112709673787525) (lf 126451354222644) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959857203) (lf 792710506137124876) (lf 3959857203) (lf 3959857203)) (lf 15101206689) (lf 125351036780555)) (node (node (lf 85771907383428) (lf 1117009263874408532) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840311491) (lf 792724799788285990) (lf 125907840311491) (lf 125907840311491)) (lf 1067481769849749676) (lf 963886877550231636)) (node (node (lf 2214846487) (lf 1103483073708097556) (lf 2214846487) (lf 2214846487)) (lf 1495239061920104460) (lf 3375389) (lf 963856087936040988))) (node (node (node (lf 2483101701) (lf 837764096207568940) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695816810634) (lf 6789149491433807593480) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 66526963769429) (lf 3539301)) (node (node (lf 1302673) (lf 9150566947541339553850) (lf 1302673) (lf 1302673)) (node (lf 12349390998) (lf 747678907909849108) (lf 12349390998) (lf 12349390998)) (lf 8634112179769926238370) (lf 94565516541963)) (node (node (lf 5972959255) (lf 1026940569324912730) (lf 5972959255) (lf 5972959255)) (node (lf 56630687899719) (lf 936845485422542896) (lf 56630687899719) (lf 56630687899719)) (lf 2007251) (lf 1117010363385823243)) (node (node (lf 15100813471) (lf 1103489671851704356) (lf 15100813471) (lf 15100813471)) (lf 8707854107422429315212) (lf 3162411) (lf 8043744272225569259548))) (node (node (node (lf 13221798021) (lf 1008900882047959084) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 7453376393276635529224) (lf 95119232770189) (lf 95119232770189)) (lf 14832853147) (lf 3375481)) (node (node (lf 3288604689) (lf 9150566955237920948296) (lf 3288604689) (lf 3288604689)) (node (lf 1432179320012783646) (lf 6789149499130388987926) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15504007367) (lf 136348502523956)) (node (node (lf 85232590831888008332066826) (lf 1117018059967430756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 44535120453641) (lf 2007261) (lf 1117015861950873696)) (node (node (lf 15235080355) (lf 1103490772168654896) (lf 15235080355) (lf 15235080355)) (lf 123159329734800) (lf 3506485) (lf 1116987273641295912))) (node (node (node (lf 109960827576454) (lf 963886874261880884) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 7305577262904345001996) (lf 4228243499) (lf 4228243499)) (lf 8265136760400524181660) (lf 954848892238331932)) (node (node (lf 10403094675) (lf 9150621000632472748108) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 6789149504627947126816) (lf 15235326147) (lf 15235326147)) (lf 199018786078794) (lf 1053952271081603083)) (node (node (lf 1279039888305635348) (lf 1103490769484300296) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 99739700883462732043010058) (lf 3195149) (lf 1117021359509012586)) (node (node (lf 1026915284114751620) (lf 7453115184498247565320) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1744981) (lf 3293511) (lf 1117002666804314152)))) (node (node (node (node (lf 1335431) (lf 1117019159478976552) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 6051252706886319079432) (lf 1400875) (lf 1400875)) (lf 118211594469526) (lf 3440987)) (node (node (lf 112711552835717) (lf 136347495825460) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 882782498684698636) (lf 12550824099) (lf 12550824099)) (lf 6913040483) (lf 9329049640)) (node (node (lf 954848892909928580) (lf 8634085150467459645526) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377215173) (lf 7453313359374526644262) (lf 125908377215173) (lf 125908377215173)) (lf 1892527) (lf 1035944469373550603)) (node (node (lf 4228112407) (lf 134700107235348) (lf 4228112407) (lf 4228112407)) (lf 130306155323595) (lf 3522845) (lf 7896044218846057807900))) (node (node (node (lf 4630618117) (lf 9150485875051465343020) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 765686709349597192) (lf 26941055131685) (lf 26941055131685)) (lf 8120901717) (lf 3441003)) (node (node (lf 1302663) (lf 9150611983537613340730) (lf 1302663) (lf 1302663)) (node (lf 8120639541) (lf 81369766543380) (lf 8120639541) (lf 8120639541)) (lf 1603336999258325028) (lf 109955995041803)) (node (node (lf 5972959253) (lf 9150639022727563657306) (lf 5972959253) (lf 5972959253)) (node (lf 98531217821735768226848774) (lf 891813887195267128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1728691) (lf 1053962166686400523)) (node (node (lf 15100813457) (lf 1103475378334548006) (lf 15100813457) (lf 15100813457)) (lf 5302214727) (lf 3440941) (lf 9150548916650155622428))) (node (node (node (lf 581639) (lf 9150620983040286703660) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 909801897425715208) (lf 130304007577741) (lf 130304007577741)) (lf 120410684874907) (lf 3473785)) (node (node (lf 10805715085) (lf 9150620998433449492552) (lf 10805715085) (lf 10805715085)) (node (lf 12416589985) (lf 7305793441184017317910) (lf 12416589985) (lf 12416589985)) (lf 15503777959) (lf 1008908580441292858)) (node (node (lf 102814874558611) (lf 1103458883646619656) (lf 102814874558611) (lf 102814874558611)) (lf 48933166948361) (lf 991329) (lf 1053967664244621323)) (node (node (lf 1351717) (lf 1103490772705525816) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 3506491) (lf 117653515960360))) (node (node (node (lf 221195) (lf 116555749425204) (lf 221195) (lf 221195)) (node (lf 1450159) (lf 7231799293808627335180) (lf 1450159) (lf 1450159)) (lf 1843359) (lf 85770967580700)) (node (node (lf 12013723795) (lf 8486466160781729382484) (lf 12013723795) (lf 12013723795)) (node (lf 15235375299) (lf 6494001601647080685604) (lf 15235375299) (lf 15235375299)) (lf 15906726059) (lf 1117002667811340360)) (node (node (lf 88521223397525) (lf 1103463281961631756) (lf 88521223397525) (lf 88521223397525)) (lf 129207314784459) (lf 3162383) (lf 136347495825419)) (node (node (lf 10847144904496058220550) (lf 5682263782215928414216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1531270608053633044) (lf 3375437) (lf 1117004865827602472))))) (node (node (node (node (node (lf 286725) (lf 1117009263874179112) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 7231790284410349322248) (lf 26940786663461) (lf 26940786663461)) (lf 1098999269653364884) (lf 3211601)) (node (node (lf 1400971) (lf 119854284357684) (lf 1400971) (lf 1400971)) (node (lf 62125695672361) (lf 7453178237092054122508) (lf 62125695672361) (lf 62125695672361)) (lf 1843297) (lf 94560953106443)) (node (node (lf 3557007381) (lf 8412724220483030745172) (lf 3557007381) (lf 3557007381)) (node (lf 55531042054213) (lf 765702102512386084) (lf 55531042054213) (lf 55531042054213)) (lf 1062978719843958954) (lf 1035940071326973963)) (node (node (lf 121506840682637) (lf 1103490769752735756) (lf 121506840682637) (lf 121506840682637)) (lf 1053962173196812426) (lf 3326223) (lf 85769423487004))) (node (node (node (lf 1335443) (lf 918828887084269612) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 6272631650169745866760) (lf 102816082665643) (lf 102816082665643)) (lf 53332287348809) (lf 3408225)) (node (node (lf 7527046286980976582794) (lf 7896161328929044070458) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387137825643986964) (lf 675621313871790100) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15369789635) (lf 918828887084204043)) (node (node (lf 14429642899) (lf 1035945569556414550) (lf 14429642899) (lf 14429642899)) (node (lf 125907840311429) (lf 891803991590617126) (lf 125907840311429) (lf 125907840311429)) (lf 974931) (lf 1117009264881107028)) (node (node (lf 1302683) (lf 1103473178908606496) (lf 1302683) (lf 1302683)) (lf 130306155323533) (lf 3162407) (lf 7896161312436369653788))) (node (node (node (lf 11074084997) (lf 954857686519414828) (lf 11074084997) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 7305739390291907379208) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1794139) (lf 3457393)) (node (node (lf 1140957193) (lf 7896161336625625464904) (lf 1140957193) (lf 1140957193)) (node (lf 1414162721943142426) (lf 891794095985967124) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15906676933) (lf 119852807651339)) (node (node (lf 5973155873) (lf 9150621011627589025888) (lf 5973155873) (lf 5973155873)) (node (lf 1035945575462789254) (lf 909834882774548548) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8121147495) (lf 1117012563684425818)) (node (node (lf 2886000675) (lf 1103492970520854566) (lf 2886000675) (lf 2886000675)) (lf 62128917192777) (lf 3211569) (lf 1026906484464451612))) (node (node (node (lf 1122313) (lf 981886979388424244) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 6051198665889813790732) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832853149) (lf 3416479)) (node (node (lf 14026940553) (lf 963882477960216652) (lf 14026940553) (lf 14026940553)) (node (lf 1597507) (lf 891795195497594902) (lf 1597507) (lf 1597507)) (lf 16711983305) (lf 1116994970222805003)) (node (node (lf 8043492070650799079562) (lf 1103472077786349576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14027399365) (lf 3350935) (lf 1053968763756265483)) (node (node (lf 88255274378863047984037892) (lf 1103496271069052996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295916691) (lf 3547567) (lf 102262098051112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119854284357672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 666607517547266056) (lf 26940786663433) (lf 26940786663433)) (lf 1761367) (lf 3424597)) (node (node (lf 80999653353768227677749252) (lf 1117015860944044084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 7453250294686092181516) (lf 11879686289) (lf 11879686289)) (lf 1585320401054597152) (lf 109960491499560)) (node (node (lf 46732801187861) (lf 9150611997831264501844) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111478853827) (lf 936838888352776228) (lf 117111478853827) (lf 117111478853827)) (lf 15906676941) (lf 1117004866834595916)) (node (node (lf 990878240020267148) (lf 1103473178103300116) (lf 990878240020267148) (lf 990878240020267148)) (lf 42336231399437) (lf 3195163) (lf 8412490002516081475612))) (node (node (node (lf 1089541) (lf 1008900880973856812) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 738665111585325064) (lf 129205167038635) (lf 129205167038635)) (lf 5973401673) (lf 3424613)) (node (node (lf 81605370723245044590002182) (lf 963872582355566650) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349489318) (lf 6493992585651732906004) (lf 12349489318) (lf 12349489318)) (lf 15504007331) (lf 1026915279751708683)) (node (node (lf 1543675913) (lf 1117010363386036310) (lf 1543675913) (lf 1543675913)) (node (lf 8412670170696942895236) (lf 882798991359115306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 679987) (lf 117656804786262)) (node (node (lf 10625756950164884652048) (lf 134700912541728) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 8117504253868195217548) (lf 3309863) (lf 8634031075386093895708))) (node (node (node (lf 13221601413) (lf 981879284283686956) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 7453367386077380771848) (lf 97318390292645) (lf 97318390292645)) (lf 1558295504352788506) (lf 3424627)) (node (node (lf 2214731785) (lf 8265105225299742343240) (lf 2214731785) (lf 2214731785)) (node (lf 12550750362) (lf 6051252714582900473878) (lf 12550750362) (lf 12550750362)) (lf 1892455) (lf 128649974415371)) (node (node (lf 1269787) (lf 9150621013826612281444) (lf 1269787) (lf 1269787)) (lf 48933166964805) (lf 1693419988264353848) (lf 123154362925152)) (node (node (lf 15235063971) (lf 1103483075184492586) (lf 15235063971) (lf 15235063971)) (lf 123709085524113) (lf 3391797) (lf 1116978477548830748))) (node (node (node (lf 900799099506311300) (lf 1117002666804314164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 6789068428839538032652) (lf 3288719399) (lf 3288719399)) (lf 14832804045) (lf 85771235524636)) (node (node (lf 1204243) (lf 9150593979034708475980) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 6789149501329412243482) (lf 13356277955) (lf 13356277955)) (lf 16644882632) (lf 1008916276754251848)) (node (node (lf 1286173) (lf 1103483072902791176) (lf 1286173) (lf 1286173)) (lf 936859236700815496) (lf 3227913) (lf 1117019160754192486)) (node (node (lf 94569074278532) (lf 5460866824533992112136) (lf 94569074278532) (lf 94569074278532)) (lf 14698569923) (lf 3211591) (lf 963880277192015912)))) (node (node (node (node (lf 1335429) (lf 1117015860944044072) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 7305586267904576503816) (lf 31338833158153) (lf 31338833158153)) (lf 14430134423) (lf 3359063)) (node (node (lf 95118293082253) (lf 1117019159478976564) (lf 95118293082253) (lf 95118293082253)) (node (lf 1532083) (lf 7231952416195958210572) (lf 1532083) (lf 1532083)) (lf 123709890896033) (lf 126450682626059)) (node (node (lf 954848892909928580) (lf 981902374027870294) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377182403) (lf 828753595062485030) (lf 125908377182403) (lf 125908377182403)) (lf 1925351) (lf 1008922873824018516)) (node (node (lf 4228128799) (lf 1103489670777962516) (lf 4228128799) (lf 4228128799)) (lf 1495237412451287052) (lf 3440925) (lf 1026906483658752028))) (node (node (node (lf 4630585349) (lf 9150422824656682041388) (lf 4630585349) (lf 4630585349)) (node (lf 8633913990596238000266) (lf 7305658325498614562824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6510288981) (lf 3408231)) (node (node (lf 1433745) (lf 1008908578629353530) (lf 1433745) (lf 1433745)) (node (lf 11946737814) (lf 6494019607249497178132) (lf 11946737814) (lf 11946737814)) (lf 1876069) (lf 94567329038380)) (node (node (lf 3825393673) (lf 9150612001129799385178) (lf 3825393673) (lf 3825393673)) (node (lf 98530627489893313900199942) (lf 7453367412465659838520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007219) (lf 1008926169741606923)) (node (node (lf 10805813393) (lf 1103490771363348516) (lf 10805813393) (lf 10805813393)) (lf 8707854109071898083468) (lf 3195179) (lf 8412679153700431380508))) (node (node (node (lf 1105927) (lf 9150593961442522431532) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 7674737322161552801800) (lf 130303739125901) (lf 130303739125901)) (lf 14698569931) (lf 3408249)) (node (node (lf 5436088337) (lf 1008916275210747976) (lf 5436088337) (lf 5436088337)) (node (lf 174826577149998) (lf 747680007421476886) (lf 174826577149998) (lf 174826577149998)) (lf 15504007335) (lf 136347495333899)) (node (node (lf 85232590957989897410068490) (lf 9150639029324633423974) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 48933166964745) (lf 1941725) (lf 1117015860944044043)) (node (node (lf 12013887651) (lf 1103496269726875696) (lf 12013887651) (lf 12013887651)) (lf 123159329702032) (lf 3522869) (lf 102258474123304))) (node (node (node (lf 109960827576452) (lf 981901273039798324) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 7453151215494289850380) (lf 4228243495) (lf 4228243495)) (lf 15101288663) (lf 963856091493089308)) (node (node (lf 12013707411) (lf 1117004865827897420) (lf 12013707411) (lf 12013707411)) (node (lf 13624729795) (lf 7305793446681575456800) (lf 13624729795) (lf 13624729795)) (lf 199018786078762) (lf 109960223391816)) (node (node (lf 1279039888305635340) (lf 1103492968507588616) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 99740291179273090748661770) (lf 3244301) (lf 1117021358502264843)) (node (node (lf 125355869642884) (lf 7674476113383164837896) (lf 125355869642884) (lf 125355869642884)) (lf 48933972254741) (lf 3342663) (lf 954875276826345512)))) (node (node (node (node (lf 1597575) (lf 128650377510952) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 7231844327605877866504) (lf 58827831877675) (lf 58827831877675)) (lf 53332287348821) (lf 3473755)) (node (node (lf 112711552966797) (lf 900822187572265018) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 891789697939456012) (lf 12550824083) (lf 12550824083)) (lf 7181475939) (lf 136348502523944)) (node (node (lf 116558702747780) (lf 1008923971792142422) (lf 116558702747780) (lf 116558702747780)) (node (lf 117111478853765) (lf 7674674288259443916838) (lf 117111478853765) (lf 117111478853765)) (lf 15705358510) (lf 1053958868151468043)) (node (node (lf 10805829787) (lf 1103472078725873686) (lf 10805829787) (lf 10805829787)) (lf 130305886871749) (lf 3178785) (lf 837755300114546716))) (node (node (node (lf 4630683653) (lf 918828889500385324) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 6789194527430081380360) (lf 26941055131661) (lf 26941055131661)) (lf 66526963769417) (lf 3457387)) (node (node (lf 1433735) (lf 9150620990736868098106) (lf 1433735) (lf 1433735)) (node (lf 8120639529) (lf 7453367392674450538516) (lf 8120639529) (lf 8120639529)) (lf 195719848296484) (lf 112155286732811)) (node (node (lf 5972860937) (lf 1117012562409291866) (lf 5972860937) (lf 5972860937)) (node (lf 118210990497987) (lf 7674755362948341383224) (lf 118210990497987) (lf 118210990497987)) (lf 134155586912434) (lf 119854284357643)) (node (node (lf 1008894837821505680) (lf 1103478676869480486) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1712209) (lf 3457325) (lf 981870488190664732))) (node (node (node (lf 1122439) (lf 9150638997438796218412) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 936823495189987336) (lf 130303739076749) (lf 130303739076749)) (lf 990912328639266970) (lf 3506553)) (node (node (lf 11879456909) (lf 9150639012831959007304) (lf 11879456909) (lf 11879456909)) (node (lf 1507504) (lf 7453367393773962166294) (lf 1507504) (lf 1507504)) (lf 15504007335) (lf 1053944576715079738)) (node (node (lf 120407060603027) (lf 1103463281693196296) (lf 120407060603027) (lf 120407060603027)) (lf 48933703852041) (lf 925793) (lf 125351842578443)) (node (node (lf 29140078370853) (lf 1103492971728814136) (lf 29140078370853) (lf 29140078370853)) (lf 6107619411) (lf 3162431) (lf 119852807651368))) (node (node (node (lf 352267) (lf 1117009263874179124) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 7453160222693544607756) (lf 11745452199) (lf 11745452199)) (lf 1794263) (lf 85769423388683)) (node (node (lf 14161207443) (lf 8634040113371674230868) (lf 14161207443) (lf 14161207443)) (node (lf 8338874188302428700867) (lf 6789149506826970382372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130307900137643) (lf 1117002668079775816)) (node (node (lf 88521223397517) (lf 1103472078054785036) (lf 88521223397517) (lf 88521223397517)) (lf 129207314768067) (lf 3211535) (lf 136348770959472)) (node (node (lf 10847144907794660253702) (lf 5903624711100845686792) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1531272257522401300) (lf 3457357) (lf 963886874261880872))))) (node (node (node (node (node (lf 548869) (lf 1008923970718318632) (lf 548869) (lf 548869)) (node (lf 31338833174565) (lf 7305577260705321746440) (lf 31338833174565) (lf 31338833174565)) (lf 1098995421161226388) (lf 3244369)) (node (node (lf 1663115) (lf 1117012562409111604) (lf 1663115) (lf 1663115)) (node (lf 11215841098488869093392) (lf 720652912099065868) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510288977) (lf 94567328481320)) (node (node (lf 5704491029) (lf 1008922872280514644) (lf 5704491029) (lf 5704491029)) (node (lf 55531042086981) (lf 6789194542823244169252) (lf 55531042086981) (lf 55531042086981)) (lf 15906726117) (lf 1053954470104891403)) (node (node (lf 720662262378037388) (lf 1103496267310956556) (lf 720662262378037388) (lf 720662262378037388)) (lf 1679437) (lf 3408153) (lf 1116978477548240924))) (node (node (node (lf 1597587) (lf 954857684640104492) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 6493992579054663139336) (lf 129204361732267) (lf 129204361732267)) (lf 66526963769431) (lf 3514795)) (node (node (lf 7527046286980775231620) (lf 954865383100809274) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387139475112755220) (lf 693635712381304852) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15369789603) (lf 963864887317676076)) (node (node (lf 14429708439) (lf 9150621006130030886998) (lf 14429708439) (lf 14429708439)) (node (lf 125908377182341) (lf 936839987864404006) (lf 125908377182341) (lf 125908377182341)) (lf 974899) (lf 1117009263874179083)) (node (node (lf 1302679) (lf 1103478676466827296) (lf 1302679) (lf 1302679)) (lf 121509793800333) (lf 3211559) (lf 8043735265026314502172))) (node (node (node (lf 13221568645) (lf 9150539918246993887276) (lf 13221568645) (lf 13221568645)) (node (lf 1351106279510458380) (lf 7674674271766769500168) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 190221619183690) (lf 3482023)) (node (node (lf 2214731789) (lf 8265096218100487585864) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 7674755343157132083220) (lf 102816351084699) (lf 102816351084699)) (lf 15906676901) (lf 123151745187851)) (node (node (lf 5973155849) (lf 1053965465624068192) (lf 5973155849) (lf 5973155849)) (node (lf 1035945575395639430) (lf 936856480538820676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147479) (lf 1026943867054456843)) (node (node (lf 11208532131) (lf 1103496269055787046) (lf 11208532131) (lf 11208532131)) (lf 101553310987325458780586000) (lf 3244337) (lf 9150611967044938924060))) (node (node (node (lf 4899282953) (lf 102262098051124) (lf 4899282953) (lf 4899282953)) (node (lf 1062946280693858444) (lf 6124985642184786214924) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101305045) (lf 3383707)) (node (node (lf 11879587985) (lf 9150548943038434689100) (lf 11879587985) (lf 11879587985)) (node (lf 4765294659) (lf 7674755344256643710998) (lf 4765294659) (lf 4765294659)) (lf 136354878750920) (lf 1116994971498381370)) (node (node (lf 8043618172539944263818) (lf 1103473177297993736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 114912455598217) (lf 3482023) (lf 126451354222603)) (node (node (lf 88255274414894044026257412) (lf 134703328460868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 14698602707) (lf 3195205) (lf 1116994970222805032)))) (node (node (node (node (lf 1106053) (lf 1117012562409111592) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 5903633718300100444168) (lf 31338833174537) (lf 31338833174537)) (lf 48934106488855) (lf 3473749)) (node (node (lf 81000833945388945089052676) (lf 125351842578484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457409680) (lf 7674611223571009454092) (lf 97318457409680) (lf 97318457409680)) (lf 15101305041) (lf 112155286634507)) (node (node (lf 117108525670547) (lf 9150621005030519259220) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571876035) (lf 6789167522324991524902) (lf 125907571876035) (lf 125907571876035)) (lf 15906676909) (lf 1117004865827602443)) (node (node (lf 990879889489035404) (lf 1103475377126588436) (lf 990879889489035404) (lf 990879889489035404)) (lf 44535388872717) (lf 3277083) (lf 9150359765465805717532))) (node (node (node (lf 872488965) (lf 94565516607532) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 6272640657369000624136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 8120901719) (lf 3457381)) (node (node (lf 1187979) (lf 9150548933142830039098) (lf 1187979) (lf 1187979)) (node (lf 12349489302) (lf 738671708655091732) (lf 12349489302) (lf 12349489302)) (lf 15772442819) (lf 1035922479140667403)) (node (node (lf 5972877333) (lf 1008926170815397978) (lf 5972877333) (lf 5972877333)) (node (lf 8412670172895966150788) (lf 882802289893998640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1666396739890462770) (lf 117657073221718)) (node (node (lf 10805829789) (lf 1103473179177041956) (lf 10805829789) (lf 10805829789)) (lf 8707800064226900869260) (lf 3326247) (lf 954848890426392604))) (node (node (node (lf 11074183301) (lf 9150566939844758159404) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 7674728314962298044424) (lf 97318390292621) (lf 97318390292621)) (lf 1558295504352788506) (lf 3539315)) (node (node (lf 3288473609) (lf 963880278936961096) (lf 3288473609) (lf 3288473609)) (node (lf 102816283967642) (lf 720658409657204758) (lf 102816283967642) (lf 102816283967642)) (lf 1612353544697692198) (lf 7516618763)) (node (node (lf 50031738724379) (lf 1053967664647323748) (lf 50031738724379) (lf 50031738724379)) (lf 40136939708425) (lf 16712106168) (lf 123152819290123)) (node (node (lf 11476983971) (lf 1103483075587145776) (lf 11476983971) (lf 11476983971)) (lf 123159329734856) (lf 3424565) (lf 1008900880973791272))) (node (node (node (lf 900799099506311300) (lf 112157702848564) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 666609714825691148) (lf 4228259887) (lf 4228259887)) (lf 14832803997) (lf 954848891969896476)) (node (node (lf 1812127763) (lf 1026932872743518284) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 7453250302382673575962) (lf 13624713411) (lf 13624713411)) (lf 16644866248) (lf 1008916277022687304)) (node (node (lf 18143888236557) (lf 134699301715976) (lf 18143888236557) (lf 18143888236557)) (lf 1663051) (lf 3293449) (lf 128650377510923)) (node (node (lf 125355869642914) (lf 7231754255613330292744) (lf 125355869642914) (lf 125355869642914)) (lf 14698569875) (lf 3227975) (lf 1026930672914726952)))) (node (node (node (node (lf 1597573) (lf 125351842578472) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 7674521149379438624776) (lf 31339370061833) (lf 31339370061833)) (lf 118211661586583) (lf 3359067)) (node (node (lf 112710479126669) (lf 128650377510964) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 7453313345080875483148) (lf 1466531) (lf 1466531)) (lf 123709823778976) (lf 126453166161960)) (node (node (lf 116558702747794) (lf 9150566962934502342742) (lf 116558702747794) (lf 116558702747794)) (node (lf 117111747322053) (lf 7231952430489609371686) (lf 117111747322053) (lf 117111747322053)) (lf 15772475567) (lf 1008922871206674443)) (node (node (lf 2080595991) (lf 1103490770289606676) (lf 2080595991) (lf 2080595991)) (lf 1495239061920055308) (lf 3473693) (lf 85769423585308))) (node (node (node (lf 1409392645) (lf 7822320301741961707564) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 747672310840082440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 66526426865737) (lf 3359083)) (node (node (lf 1302667) (lf 9150593969139103825978) (lf 1302667) (lf 1302667)) (node (lf 1515577) (lf 765693306419363860) (lf 1515577) (lf 1515577)) (lf 195719848542276) (lf 1116987273641295883)) (node (node (lf 5972877321) (lf 9150621008329054142554) (lf 5972877321) (lf 5972877321)) (node (lf 98531217785703672605851654) (lf 7674728341350577111096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859795) (lf 1026940568519524363)) (node (node (lf 123705863938193) (lf 1103496268921569316) (lf 123705863938193) (lf 123705863938193)) (lf 5436465227) (lf 3309867) (lf 8634040082585348653084))) (node (node (node (lf 73735) (lf 1026915280557473836) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 891787498916200456) (lf 97318390243469) (lf 97318390243469)) (lf 14698569883) (lf 3424633)) (node (node (lf 5436219409) (lf 9150593976835685220424) (lf 5436219409) (lf 5436219409)) (node (lf 1432179320012783646) (lf 765694405930991638) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1892551) (lf 136348770959412)) (node (node (lf 87421711769747) (lf 1117019159479058534) (lf 87421711769747) (lf 87421711769747)) (lf 48933703852101) (lf 16376496348) (lf 1117015862219309152)) (node (node (lf 15235113123) (lf 134701986283568) (lf 15235113123) (lf 15235113123)) (lf 1728595) (lf 3359035) (lf 112155286732840))) (node (node (node (lf 1138699) (lf 1008922871206674484) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 7674512144379207122956) (lf 11879702699) (lf 11879702699)) (lf 1843419) (lf 981870486713761803)) (node (node (lf 14161191059) (lf 8043744303011894837332) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 882793493800976416) (lf 15235342531) (lf 15235342531)) (lf 199018785882154) (lf 109958679560203)) (node (node (lf 1279038238836817932) (lf 1103496267042521096) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 120410282221763) (lf 3260685) (lf 1117021359777448042)) (node (node (lf 10846892702916925472774) (lf 630578720528236552) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1531272257522516036) (lf 3195211) (lf 1026932871938015272)))) (node (node (node (node (lf 1204363) (lf 1117021358502264872) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 7305631303900850290696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48934106603593) (lf 3490139)) (node (node (lf 6346382602072256233604) (lf 9150485882748046737466) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869924) (lf 936825694213242892) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 7181492323) (lf 136348770959400)) (node (node (lf 1237015) (lf 9150593984532266614870) (lf 1237015) (lf 1237015)) (node (lf 125907571875973) (lf 828753596807315494) (lf 125907571875973) (lf 125907571875973)) (lf 7583965233) (lf 116557293158484)) (node (node (lf 10805829783) (lf 1103473178237517846) (lf 10805829783) (lf 10805829783)) (lf 112713566560397) (lf 3277089) (lf 900805694897848348))) (node (node (node (lf 4630814725) (lf 9150503889449974857772) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 7305703361494888349704) (lf 24741897609229) (lf 24741897609229)) (lf 6510288969) (lf 3506539)) (node (node (lf 1433759) (lf 9150639005135377612858) (lf 1433759) (lf 1433759)) (node (lf 2039993) (lf 7674728321559367811092) (lf 2039993) (lf 2039993)) (lf 15369789637) (lf 116557292929076)) (node (node (lf 5973155861) (lf 1026943867859796064) (lf 5973155861) (lf 5973155861)) (node (lf 127008023060679) (lf 936849883469054008) (lf 127008023060679) (lf 127008023060679)) (lf 2040053) (lf 119856096477274)) (node (node (lf 1335331) (lf 1103483074916057126) (lf 1335331) (lf 1335331)) (lf 53331750395977) (lf 3506477) (lf 9150566931048665137180))) (node (node (node (lf 1237127) (lf 1116987273641852972) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 5534689831825006821388) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101305051) (lf 3539321)) (node (node (lf 14026940557) (lf 1117002666804641864) (lf 14026940557) (lf 14026940557)) (node (lf 1507488) (lf 7674728322658879438870) (lf 1507488) (lf 1507488)) (lf 16711999717) (lf 102262098051083)) (node (node (lf 120409073885339) (lf 1103464381204840456) (lf 120409073885339) (lf 120409073885339)) (lf 13490512069) (lf 3187075) (lf 1117018060974129252)) (node (node (lf 55528357437477) (lf 134702523154488) (lf 55528357437477) (lf 55528357437477)) (lf 14430150867) (lf 3244351) (lf 123151745187880))) (node (node (node (lf 614411) (lf 1008923970718318644) (lf 614411) (lf 614411)) (node (lf 1433771) (lf 7674521151578461880332) (lf 1433771) (lf 1433771)) (lf 1794207) (lf 85771236016156)) (node (node (lf 12013756563) (lf 963886876006727764) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 747687704002871332) (lf 1613893) (lf 1613893)) (lf 15772442827) (lf 954875276826345483)) (node (node (lf 86322065875085) (lf 1103473177566429196) (lf 86322065875085) (lf 86322065875085)) (lf 981896882577490058) (lf 3244303) (lf 774704900767809564)) (node (node (lf 10847144907794593103878) (lf 6051198663690790535176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 121510330785989) (lf 3490125) (lf 1008922871206674472))))) (node (node (node (node (node (lf 286739) (lf 117655261069352) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 7453151213295266594824) (lf 22542605918217) (lf 22542605918217)) (lf 9003002017000365523092) (lf 3375445)) (node (node (lf 1155085) (lf 1026943867054456884) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 738667310608580620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332287299617) (lf 3489988619)) (node (node (lf 3556941829) (lf 9150593983432754987092) (lf 3556941829) (lf 3556941829)) (node (lf 97926090784102505085681668) (lf 792723700276658212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906726093) (lf 112157702848523)) (node (node (lf 990879889489084564) (lf 1103464382010146836) (lf 990879889489084564) (lf 990879889489084564)) (lf 44535388921925) (lf 3522841) (lf 774704901304713244))) (node (node (node (lf 1597603) (lf 963864884029063212) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 6789140484234552836104) (lf 102815948431523) (lf 102815948431523)) (lf 6510288983) (lf 3375461)) (node (node (lf 647185) (lf 9150539925943575281722) (lf 647185) (lf 647185)) (node (lf 12416606359) (lf 720657310145576980) (lf 12416606359) (lf 12416606359)) (lf 15772475619) (lf 981879282806915083)) (node (node (lf 963857191810515078) (lf 1053959968065929302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7822338331541218279556) (lf 7674638261661448142890) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 811091) (lf 1117009265149542484)) (node (node (lf 1318945) (lf 1103483074513403936) (lf 1318945) (lf 1318945)) (lf 130305886822541) (lf 3227943) (lf 8265096193911231774748))) (node (node (node (lf 10000375941) (lf 963864885774172204) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 828737104132898824) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 190221619183642) (lf 3359091)) (node (node (lf 3288473613) (lf 954873079682203720) (lf 3288473613) (lf 3288473613)) (node (lf 12550815914) (lf 909808494495481876) (lf 12550815914) (lf 12550815914)) (lf 15369543845) (lf 123154631229492)) (node (node (lf 10330573028833030750228) (lf 9150639026026098540640) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1646665) (lf 909835982286176326) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 1035951066443415563)) (node (node (lf 11476967587) (lf 134701315194918) (lf 11476967587) (lf 11476967587)) (lf 123709085556937) (lf 3309873) (lf 9150620974244193681436))) (node (node (node (lf 79791760605864921497911300) (lf 1116994970222805044) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 6272559594774731063308) (lf 1433647) (lf 1433647)) (lf 15101305037) (lf 9060024331)) (node (node (lf 14027071633) (lf 9150566957436944203852) (lf 14027071633) (lf 14027071633)) (node (lf 5033730115) (lf 936831191771381782) (lf 5033730115) (lf 5033730115)) (lf 16644882660) (lf 918844280247222283)) (node (node (lf 8043618171440365453450) (lf 1103475376321282056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 13490495625) (lf 3178761) (lf 1117019160485757030)) (node (node (lf 125905692565667) (lf 134703462678598) (lf 125905692565667) (lf 125905692565667)) (lf 14430134467) (lf 3227973) (lf 918844280247222312)))) (node (node (node (node (lf 1138821) (lf 1026943867054456872) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 6051207670890045292552) (lf 31339370061861) (lf 31339370061861)) (lf 12618104419557713788998) (lf 3490133)) (node (node (lf 81000834017446539126980612) (lf 1117018059967332404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 765688908372852748) (lf 1466419) (lf 1466419)) (lf 15101304993) (lf 123151745089547)) (node (node (lf 117108525670533) (lf 9150639019429028773972) (lf 117108525670533) (lf 117108525670533)) (node (lf 117111747289283) (lf 6789194543922755797030) (lf 117111747289283) (lf 117111747289283)) (lf 15906480301) (lf 1117004867103031372)) (node (node (lf 2214846491) (lf 1103478675661520916) (lf 2214846491) (lf 2214846491)) (lf 1495239061920104516) (lf 3293467) (lf 954848888547082268))) (node (node (node (lf 1409359877) (lf 1116987273641361452) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 6494001586253917896712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53332287332425) (lf 3506533)) (node (node (lf 1187975) (lf 981886980865081402) (lf 1187975) (lf 1187975)) (node (lf 101167016493206) (lf 6789149498030877360148) (lf 101167016493206) (lf 101167016493206)) (lf 15772442787) (lf 1053936877918584843)) (node (node (lf 2214780937) (lf 9150593986731289870426) (lf 2214780937) (lf 2214780937)) (node (lf 56630151028807) (lf 891809489148756016) (lf 56630151028807) (lf 56630151028807)) (lf 2007267) (lf 1117010364392734806)) (node (node (lf 123705863954589) (lf 1103478676735262756) (lf 123705863954589) (lf 123705863954589)) (lf 8707854109071898132620) (lf 3457321) (lf 9150539909450900865052))) (node (node (node (lf 13221666949) (lf 8412724198492798189612) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 882780299661443080) (lf 130304007577771) (lf 130304007577771)) (lf 14832853203) (lf 3252619)) (node (node (lf 5435957257) (lf 9150548940839411433544) (lf 5435957257) (lf 5435957257)) (node (lf 102816283967642) (lf 738672808166719510) (lf 102816283967642) (lf 102816283967642)) (lf 1892579) (lf 9329049652)) (node (node (lf 85231410240267290920763402) (lf 9150639028225121796196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 48933703852103) (lf 2007277) (lf 123154631360608)) (node (node (lf 12013854883) (lf 1103489672657010736) (lf 12013854883) (lf 12013854883)) (lf 114912656949392) (lf 3473717) (lf 94565516541992))) (node (node (node (lf 109960357789828) (lf 1117004865827602484) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 7231790286609372577804) (lf 3154468903) (lf 3154468903)) (lf 14832738461) (lf 954848888546885643)) (node (node (lf 10134659219) (lf 9150611993433217990732) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 738678305724858400) (lf 14161584323) (lf 14161584323)) (lf 1925227) (lf 1035937872303685643)) (node (node (lf 18143888187405) (lf 1103489669972656136) (lf 18143888187405) (lf 18143888187405)) (lf 58829979623499) (lf 3178765) (lf 128652189499498)) (node (node (lf 125355399856260) (lf 7305541231908302716936) (lf 125355399856260) (lf 125355399856260)) (lf 8043744303020015894674) (lf 3260743) (lf 109958679560232)))) (node (node (node (node (lf 1204359) (lf 1117018059967332392) (lf 1204359) (lf 1204359)) (node (lf 10920724719606218129416) (lf 675614716802023432) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14430036119) (lf 3391835)) (node (node (lf 112711552868493) (lf 1117021358502264884) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 7674674273965792755724) (lf 1466515) (lf 1466515)) (lf 1859683) (lf 7516520459)) (node (node (lf 116558232961156) (lf 8412724221582542372950) (lf 116558232961156) (lf 116558232961156)) (node (lf 125907840344261) (lf 7305739406784581795878) (lf 125907840344261) (lf 125907840344261)) (lf 1925295) (lf 1008922874092453972)) (node (node (lf 4228112411) (lf 1103496267847827476) (lf 4228112411) (lf 4228112411)) (lf 114912724082885) (lf 3490077) (lf 1116978477548339228))) (node (node (node (lf 2483134469) (lf 7896107278036934131756) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7674611221371986198536) (lf 1417261) (lf 1417261)) (lf 5973385289) (lf 3391851)) (node (node (lf 1433739) (lf 1026922977138868282) (lf 1433739) (lf 1433739)) (node (lf 3825639465) (lf 792714904183635988) (lf 3825639465) (lf 3825639465)) (lf 195719848542244) (lf 1116987274916986924)) (node (node (lf 2214764553) (lf 1053962167089184858) (lf 2214764553) (lf 2214764553)) (node (lf 98531217821732469624815622) (lf 7674737348549831868472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1859763) (lf 1035947767908483083)) (node (node (lf 15100813469) (lf 134701180977188) (lf 15100813469) (lf 15100813469)) (lf 5436465223) (lf 3375405) (lf 963856089681149980))) (node (node (node (lf 319495) (lf 9150611975841031946284) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 7674755336560062316552) (lf 130304007577765) (lf 130304007577765)) (lf 14698504347) (lf 3449251)) (node (node (lf 9731940489) (lf 1026930673720262728) (lf 9731940489) (lf 9731940489)) (node (lf 1432179320012783646) (lf 792716003695263766) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1892519) (lf 918836587893719098)) (node (node (lf 102815008792731) (lf 1117021358502314090) (lf 102815008792731) (lf 102815008792731)) (lf 44535120437257) (lf 991345) (lf 1035953265466703883)) (node (node (lf 8338730055520019054755) (lf 1103489673193881656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5839167571) (lf 3473723) (lf 116553870114856))) (node (node (node (lf 106507) (lf 1026937269984591924) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 666609716570521612) (lf 11879702695) (lf 11879702695)) (lf 1843415) (lf 1053928081825431563)) (node (node (lf 10403111059) (lf 8265105231896812109908) (lf 10403111059) (lf 10403111059)) (node (lf 14161633475) (lf 891800693055733792) (lf 14161633475) (lf 14161633475)) (lf 1630361895557480490) (lf 109960491827272)) (node (node (lf 1279039888305586188) (lf 134699301928968) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 129206375243971) (lf 3293453) (lf 136348502524016)) (node (node (lf 88859811084653856798556166) (lf 5534689829625983565832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1531272257522515988) (lf 3244363) (lf 112157702848552)))) (node (node (node (node (lf 1335435) (lf 136347495825448) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 720650713075810312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 66526426882133) (lf 3539291)) (node (node (lf 7526974222789667537028) (lf 918836586081779770) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387139475112869908) (lf 5903633724897170210836) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 15504023779) (lf 94561490010123)) (node (node (lf 5838725143) (lf 1026938370301657174) (lf 5838725143) (lf 5838725143)) (node (lf 125908377247941) (lf 882796792335859750) (lf 125908377247941) (lf 125908377247941)) (lf 202317723467824) (lf 116555749425163)) (node (node (lf 1319071) (lf 134700241453078) (lf 1319071) (lf 1319071)) (lf 130306155323589) (lf 3227941) (lf 9150485866255372320796))) (node (node (node (lf 9463472261) (lf 7896161321232462676012) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 7674638242969750470664) (lf 26941055082509) (lf 26941055082509)) (lf 8120967257) (lf 3539307)) (node (node (lf 783713206245867654) (lf 1116994970223247418) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1531963) (lf 882786896731209748) (lf 1531963) (lf 1531963)) (lf 15369789605) (lf 116553870114827)) (node (node (lf 3825475593) (lf 9150612004428334268512) (lf 3825475593) (lf 3825475593)) (node (lf 963880284776317062) (lf 7674737355146901635140) (lf 963880284776317062) (lf 963880284776317062)) (lf 2007269) (lf 1117012563415990362)) (node (node (lf 2617548835) (lf 1103489671985922086) (lf 2617548835) (lf 2617548835)) (lf 62127843418185) (lf 3522861) (lf 1008892085954936860))) (node (node (node (lf 1368199) (lf 918836583665713204) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 5682263784414951669772) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14832853205) (lf 3187075)) (node (node (lf 10805715081) (lf 7896161338824648720460) (lf 10805715081) (lf 10805715081)) (node (lf 1441952) (lf 882787996242837526) (lf 1441952) (lf 1441952)) (lf 15504023753) (lf 102263910432826)) (node (node (lf 120409073868947) (lf 1103466580228128776) (lf 120409073868947) (lf 120409073868947)) (lf 14027399367) (lf 3195139) (lf 1117018059967332363)) (node (node (lf 55528894308389) (lf 16442392638) (lf 55528894308389) (lf 55528894308389)) (lf 14698586323) (lf 3277119) (lf 7516618792))) (node (node (node (lf 1155211) (lf 117655261069364) (lf 1155211) (lf 1155211)) (node (lf 1433767) (lf 6051225687487578062860) (lf 1433767) (lf 1433767)) (lf 1761439) (lf 1116978477548142603)) (node (node (lf 14161240211) (lf 9150548947436481200212) (lf 14161240211) (lf 14161240211)) (node (lf 46734412161093) (lf 7453250307880231714852) (lf 46734412161093) (lf 46734412161093)) (lf 15772442795) (lf 981896874993221643)) (node (node (lf 88521223348365) (lf 1103475376589717516) (lf 88521223348365) (lf 88521223348365)) (lf 1053954476615417994) (lf 3260687) (lf 85765396955164)) (node (node (lf 15503515811) (lf 6124985639985762959368) (lf 15503515811) (lf 15503515811)) (lf 121510330671253) (lf 3539277) (lf 1026937269984591912))))))
set_option maxRecDepth 524288 in
private def p20794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x308613c828c979701745e54c1f81d20f3a60ec3dd175d306e24383c498330b941994c1785e20caa5ebc4a10a050ce65eb8338982b14f42aa4bf38ace2f340fa4bd385ca0cd25bfc3a301411996263832a8cc303d429d465f81ba0e8405046578a1209820c1c1830aa90bc617882ef0a75193e1d3855484b7096c2aa464d80822dd2325c1170c8f11b40c445c1979a170414245dd808e17722d1c0770b4516ae06285aa8c8b01845bf4561877215822aec0590ab90b5e02b82d6843b01ec10e464180ee2fca033c05500cd053e03c814e83eb015c0fa408f80ee023a10fc07b043d054603c815082a701e40a9433780b20cda19ac0590669022e03b808a86e701f41b9433380b20cca19cc059067107e602b81f883fb015c0fe41f780ae07da0fdc05703f50dc603e8370811b01dc046422180f60882315c05d17a5189632b864a8bc7195c315459f8c9e167a2bcc65f0af1174e2f185d28b7f178c2df45998bc616622c3c5e30b0d1876312861c8c1f189430745fd8c4a17f22cbc6250b2d18ee322863a8bf719142fd462d8c8a18b231ac6650c8d188633286348b4318842d0459d8c8216722f2c6610bc914b6326852c8c8f191c29642d18582065c13882d097fb015c5fe4b9781062e5a5c9c08317252e0e0268b8296d7039c5b540a580fe0292050c07f01410dfe042837e870302141c0420180be080211ac083046908b6041822c845f020c1174231810608c25afc08316bd08ce041823288071504201434180c20d02038c05b00e1027e03f809e813b01fc04e40a380fe028a093c05d024d132629f84c88813150420444058a821012200c5410801101e2a0840680db016c0364b5181022d420b1c08102c50586040816082cf02040b3434380c20d0a5b8c0e316e117760bf85dc9827128c17d4c11895a00a2607c5070aa930362e785bb8c8a16ea5e0c50b0aa9177606c807f013e02745ac81ba8b4f12445bc434580c20d1216bc273032e0b045e082d70b4e193c2ee45898cbe1622605c1c5181309fc600c05f18012f2e0ce80be96c30cf420c45b38b6608822bfc08316c102ae2bf80aa807f00fc02d8bca980f010c5bb4b8580862e12602c03f1709300e07480be80d3006400980688b47168c0474bbb80ba049c0088bba80e701140394c0189ae08025ffc5e90acd158602a807d0ac2198a5fec26f178117d633085f497f7020c13a80be97f303940dd4bf781b62fd602f8277017d2fce016808e8cc70ed402a82e906a20cd22bec57d015516062c080aa8afb15f42b580668b07160c0554649816202f414645798af202aa2efc6630c9214b22bdc04d0221157e32085de8017002c055857b0abd16d631085b4978f020c5e345e78c9e179a2f9c1c704c117862f085f2976b2ed45ef45a38b4602aa5f8c04904a22fbe0e381ea97db15ac2b9421d858208725f5c07b04392fa6078818c97cf016c0208bba8aef16d431085768f57040c08487aa8b5f173c32285ae97cb02c405c8bd28c2f198c30b46558cae1952304c6630c112f8e148829e97c306dc16f4bdf85220a72321c0d90c8516ce055857b0b6516c632f85b097bb016c071836900e12f6e32785a68ad7193c2b545d58cca17522b8c6610ae12f5633085b2979f015c5ea45ab831e05b4055808d0b4715e432f856e8ac700fc020818a8ac317cc05585630b0515762d185ab0aba15842b385f1179d2f662be80aa979f2f3c03345ed8c9e17b25ebc5ab0c4217c25eac1c303ed2dc60218b7097a701040344bd1810a02fa2e3c5610b8d2f3e00283348c8701fc0bf86428b1b19042c64bc99792168a5e6c65f0b45162e330858a978f071c11a45e98cbe17a22bdc6610af516065e3858082cb02040b24bcb81ae01a25e4c65f0acd0e0e0428382978f07d45e2c5610b5518de33186369787036c14641f38b5602ac2b0858083db07b400981f29783070c0fa4bbf850a02ac2e0865f0af1190e023809c80df016c03745658aca190a5dec015004e07aa035c04500d52eee06f806882d302040b44baf8a820c5423584008a9b2ebc2ea41d18a8215320e7c1cf03a214ea5cac46f17292ee604a83b2976f05340b84bb58ca6172e33185ca976714f415e854c97632df40144baf8cca17225d6c3d907ed192e325852c9757164c305c6570c15185630a86650b212ea613c82de974f187431285d8974b199430a4ba3836e1252309c6650c252e8616482cb053208ba5cfc5930b9b195c2e64b9d87b6111a5cdc023004a12c25ccc46f012a06d40c44b9783aa09f41174b95836602540c44b9384f608ba5c8c46b0a160c7c1d44b8f8a0e11841bc83a8971b10745c5c3d707e92e260088025064d2e1e0e481c705992e1602d80e100d12e0e0798110970303bc08845db8cbe176a5bfc34109a3134429d4b7d8392072c29d433f80c20cfa5bdc467075d2de60cf848096ef037c5bac05b00d1044e077811296e7119c1d94b7180b60da40364b6f8a1e15525b6c53d0a992dae24883d296d3016c1b3806c86fb02141be4b67891a15525b2c19f0376123c2aa4397810a0bb41cb406b80b6038c1b2806a872f0e5c1be4b6388de15525b0c27d04612d7e0e6822c96bb0dbc27a46298cc618a25adc53116b3143c5abc4670aa92d561b7844a96a70f2c05f4b5181fe058a5a7c3e107c600a25a6c3db08892d2e1df83c311d5) (ReplayFast.packedGroup 6 0xf0c1a383531a362b22332c01b001a1992207c52b0a4a103a3b4c3dd08d61da21e1c3c3176634c21b8c2e906e134ce05c801716c6058a698c5590eed2ffe004800317fd34be24c84b498c331840464d2d80360034261832a9a5714342aa4af7825e2bda50cc131143128ce030805f00b60d3c1ad8a32990f077c37547298406081c52046eb990e326a374c6eb0e5210f437446eb884e10ac3754d2980c201741ee84189a4f003400c850b0a1e07c2692c55508da11bc1934d2388c61552690c10917c617443078ce49a3f336c5f14d1d80be017414982b2960b082c1038b049a3702bc1e94d1980be01741584d178212326216ac19305a915762ae81f69a2b14d429c81d69a2721dc11a4beb88c606322dac2e506960cca2c7c11702221636236840081530cd405481f68aeb005400d8021004e2d3c20241fd873a053e176837c800f11540b44001858208ec2ba814f0002001c0fe45758b1e16342da8575043a000c0454a37846e08ec1178a3683fb09a45f5417d84de07f208dc17d02352e66192804d0991249e0c48c59124703c40b448e389fa0be41bf47b796ba1ea631d861a8e9f18842e44543824e0aca291c5430a8a148c29085590aae1ea431e861d0e9e11dc395872d124611d423c89130a32144c2238445017e249c0a5836f11c62e643db814d10ee22aa3a7c74f0e96250448d847b08fe24b428c8513088e111405f894502960dbc4748b950f7e0534459887785260b223d4c7a90e9e1d2c4a0891b08f611fc49685190a2602fc4a284f109e60dbc10c88e9194a214410d8c9f11651ea623b872b0e5a248c23a84791226146428980bf124e13c4279836f0432238c65288470436327c45546bd8ba619742a5466d8cda040c08487a88cdb1e4c08288768cd31af433481090cd91af608281030d79344602f8201003e02fa687c4470c2a05ca686c3dd0a75342e020806e9a13126c25a4cdf8a46149466f4d078aa634160c48187008e0282681c379076118be2fe862e991b126c64684f09a03126c313862109e133fe24e84f099fb143c04d826099f70c3418e802899f3012c0524cf7893612dc643cc870c610a8608082a095bb33143724a7d820a339253ccadd14fa0e1c53c4add87120e2c56e4cf5878e1252679c4b719e318b42e74ceb80fe02046754cef88ca1d5a611c0ad184533b614682de99d711a40db81888cb7183c32d854a99d30dbc2784ce786de111266cc43317591b061b7821b09e919c6042808108be3362335c66b020a040c360466b8cd604243384ce587ae10841fb4ce38936086c1b784f699c30f64219810919bf0fdc66ec29f19b7174c308464b80fe007400780810c96061266cc3df08b5335e2a9818899ab133c29d4cd380fe003c041801f0aaa334662d82628ef71dec3aa4ccf893612da666c0b7015a0a32665c5590aae1d3a664c3d3075d331e1f2845a998b155c36f47ff84f6073410047f384ee330a0eac7ff0fe60c043f441d383a6075429d4cc3838a0802614c2eb18510e6e233839b0aa933060728cbf833e02fa65ec275051932ee0e3822c8973126c25c4cb987120e1c5374cb794ee04d452e4cb581ce036453a4cb3805a0e240464beb84762faa658c04d022d2fae045857717d532be0ca80ed029d32b65f6808a995703f40b44ca980a200a2653c4a90a753296145850f012e098210fc269038208e410f4ca384b2328606d80a0993f0a4c1634c9d88de026c0c64c9b893212da64cc3d708360fda64bc629096d3256232855499271194200411b81e2058208ac11b00220452648c3df175d323e1ef8400991b12d4645c5e30c711c6638c8392991303740504c878ba60a7263cc45f07be100a639c3df080d1da618f84068ecb0f742024763863210223abc3dd08051d1e18f84c88e6f06dc16e47198c4217e2381c6190c160fda377c5e50c051ab625284a300511a4e3b287370c3618ec2fd8c790e8e01f403b81b50ec6321c381839107260efc377869308ca1c64182875709c631ca349c7370c3618ec0da87630eca1da434985090d59321e3b28c790e8e119c28387688d271cdc30d85bb00ee01ec12282830d2506d603e807b09e906be0da81af017d1cde63c874718fe11d439b47698aae30543b44c85821605d2641c5bf048d32062988c0e98ff01e403e844898fb17ec30d4c7b85220b0a63cc55b0ec931de0e3822e98eb01f403b8c7498e301f403d8c7098eb0f041c84c738aae1da2638c49b09ed31be1ec844a98db01fc06c80be98d700440f54c6988de2e5405f807f0311319e230845a98cb012c04f4c63809a07ba630c5710bd52ffe19a8bff00cd317e0cf8c5d81ce02fa16ac26d05a9316e29f81ee98b311a40c64b2d869a0d4c5964c57810211d405f801702c531560d080f702c1314e28783b098a311545a84c4f81c22da60228b68989b03c40cd817902c1312e1758417067d31260648039071a023a5ebc50517ad311e0708c2e96ef038402d8b77001e067c6204c4581d20a32621c03100cd30462578c10988309e405f4c3f896214ea61ec46b187715042aa4c3980fe062a61bcbcd17f930d623685549867105c0934c318bc20cca2d9c07b04e20b042d94c2f86d201c2616c3dd08012dfe12c8b7e98570f642224339867207e2614c35d06811dee2ad877a984f008c0884c258a0e140a611c00f16e9)) (q (ReplayFast.packedGroup 6 0x27bc31c85e30aae1b4c121869f0a1a143c36486bb093612d44f4c30109c21ae2121c5570da61a1c03b807b048607744f449ef8aae27bc36949f380ee01ec28485050d3e1b240ee824293df01f467f8c710d2627a626e86c88fcf008c00881ee8f270df45eb455d819a15723c5c2e5066d1e0606e80a28eff09f4280851a8abb2ffc2ae477d837e08140fa417d838605f23a8c04d02311c4e23284028ddf0c1418187e681ff243418288f0800f03fc00346e98082044a352c4ab005119a626a83408ccb07345c945e582f22d42246c48d0bca1e1c0ef878a8bcb076c0ee8792891b1df43c081e10efd0656126804b013903b61aa838d007203241db82e501da16d42f585ed0bca18141838433078903b61aa838d007203242108427060e1bbc1e2400b80f203b40ca800a82df1084213842d120d006e0378015067d006602e8347003212340b7801b06a60d445738d1b00ba05bc246801900360d4c1a88ae70922168e09b8acc8037017402d8101068e257450b834f0696285450889ef0b46006a327c1391419124e237818c887711ac20343ff88861202197c45702c505be00c812b02dd006e1978347003600341ff8d29064d05be00c812d02dd0ffe69a8bb3087610bc21a875082df016c2468019068e04a450f83ff149e0d2452d81011a36124c204816e87ff016c00c8129143e25dc0808347017202bc00d800d07fe06ec692834700be01742a9864e87ff0d1c00c810100b625dc02f805d07fe1554327cd2d080614e415945a387fe1552246c019091a04ac030805d02762b8a0b7c1b70cd103160b780c5011910ee389843b0e45123600c805b00c20174509812d14a90ffe00d800d08ca286a1e1c535080d0e9e23583dd080d023e11f808e874b04bc53043a3874a193a1cdc34709d90e6667783d2872f148c2a5432f868e1ba206ac3511679014e1ad8b3680330d1c1cb83c301aa0cbc1a8834d06a60e6400c8053167a0b6424a4053868e0d441a683530732014c05d80af13e60f3a1ccc3ff091a2d1200cc0d5065e0e5c00c83c2823f33c425d4019868e0d341a980530032047a029ca0313c900661a9834d068e02ec057805f00ba014c00c855513de2b7c58f8b2d09220e64066826b15ea0f3c5a18191070a143c28383a3077208bc54c86a51655047e1a9834d06a20d1c02f805d00a6006c0068019164a27a45a28ae71662155469b80cd0416130c6968b0b065234a401883850a1e0e9c54e823f023e2872197c39707860354030805d065e0e6c1ad813515c10e6e3328061068e0174029801b001a006459c8ae31692279c1ab80cf16820ffc69b8495161200c469c855509860b641948d29165e0e141cd850f074e09ac5a38a9b076a168a4fac26f179d0cbe06a805d00c20cbc57183c309222bda4f7c0af14010cbe06a835907861244030832f13de2bca4f9cb6f051927be030805d025e2b62352c02d13fd0cbe0578347140e0f3a06ac3c3072e0d1c030805b140a28241978a550cca294c1aa8a4900b6018400c8d3714520ffc02e8a1312e2294c029801b001a125469c855509860b641948d29147a0e141cd83a70a1e03541358a5113de0ed401b85a3847e047c2d1432f9412016c1a3805f00ba014c00d800d003227cc4bb8a17146a296c1a48a4f07fe34dc51581bf092a34e42aa84c305b20ca46948a41070a0e9c28780d504d6080c4fa8037047e0cbc08fc11f0d4927ce504805b068e01741a7834b142a293420683ff00b625d405d801b001a006424a8d390aaa130c16c83291a5228fc1d3850f0a0e1a9451b89f287ff006c00683ff1437119c1934a0980c2016c5218a47069e2912502ca05015e0d1c1e74a058786282450d8a04943b09ac0df823f065f168c047832f0ae62f6c0fb4a1b80c2016c4bb8971069625ba502ca2d070a12442468347017602bc030805d00b6014c00c8a1b14aa285c50f8a2b149e064401e85550732143c28383a314b20a3411789f50772290451180c5140a168a50dc49100c2017402d8a1b142604c450e4a1b80ba016c1a58a110262286a516c00d0032349c62d8b669433283c50c8a2a9447017c02d826b04d228b2504c347140f280c1cf8b670785281611d823f1445280e00d800d0a8214fc1954a01873e0f3a4ffc23b0b4527f652b838b13e50e660578399079d27e629f874b8a162d8a1e1c3c30b572ecc2d587508ccb018402f8b2314662c822d5c5570e950e5e02d8061072e281402e8aa1026a2b0a1cbc397068e16ac68d835306a22b222d5c39706a60d44564805d09222a8c0978aa6872f2ecc50083c300b634f41a7834b1412280c4ff839708821d421cbc05b12b60d1c029801b001a11cc6778d3b072e1994696832713f6281c4fe8385074234cc03e83b913d616ac4fc4d3d80b6282a500c05b068e28043748a0a9403016c02e89f71a7627ec0988a0a93ff016c02f89ff04e6280269dc49114160d3c50443c389060f0a2d5c0370b55108e29a841887870d1c057842307a60f0a69cc017001a045a1e1c3c300b610f452d4ac189da13ac24f84c8884715642118353069a2b041e18347176602bc02f801907a62c945a28d371616081c34d4d37898e318a211cbb31a6e10ec21784230e4634a43974d3787860d1c057806107a62d22698c5cb05492b061e18347015e018469883d3158134d623587569a63) (q (ReplayFast.packedGroup 6 0x20c1654a3390ee05645194a37885a11044654a3390ee28540ab812685330a6414d8028945b020461c4a1b8596020c50d4a2987060ec2511c15d10ed287613a822e94372e8413e82ca942b0a4c50082b294270b1c1c9853a942306cc16f45438526150a506c1db053928265be81ea8e37078438d4a07804a00540884a05895614ea501c0650291280633282c693ff013c19447458e8a12e24f9ccf3054927be22f8c3a93d301440268406924f11bc5dc47cd82120fda39ac7350c1a0fd23acc10105491d26011822e8e8b33c4152473999ba1a7a38cc49b0e311cd63168d088e670124052471b83be1f3238cc62d096d1c56024809e896b178c25a470783be326a382c30517151c061498ca68c2b185463746ff9756326237ec0f102211bd65d382c28de31bc42ad8557120d1bc6482855912211b9e0128015022d1b2e00a81ee85f30be41c146c983421b1607b81628d87194c2e58609053e14ac1fb46bf81ce0f4a35dc42f07ed1ae624d86868d6318e42e682a48d5f0fa429d46ab8b9a186230ac61519091aa60cd82de8d4f0a2c13246a398f615345ef46a1862e132234bc3230d2707a426446918f96042c488468f839a09ec11a4683885e10c420d88ce8cef11a4493400184da00022d9c1970b6519d62a78cd08cdf037c03846418346315a2b0c0cf0ac1023e01b808e8bff083458245fd856a34622fcc4611a0509c62a08d0c843b09c410e419583460cba062c0db032900d601a80c48bcb067409344fb81ba2dfa27cc0c30c81001e0d18006889b068c628439389fe2e5a181c27b16bd090e03e807700f60e4c27d824309f22a2a121c4fb07261134282875b04860c0c03b807d00f6142435881e1048e16dc2ea84f70dba2e941c280790bca2bb457f8049014a11240ae873a8bcb13e41c944fb87261134282875b048601dc03e807b0a121ac40f082470b6e2e9403c84fb0bca2a0422b84490e7517961c984fb089a14143ad824300ee01f403d85090d62078412385b70baa13dc36e8ba500f2112439d845715d22e1c02481f089ef01e403d8c7a872711343b68243089a0e4a27ac27d017d0e4e1818393070a01e403e86b10a2213dc30d844909ea1cea27bc07700f616ec12381db0d2d13d603e807b0bca1de427a85f90c4213dc24e84dd0d2513d62f2877900fa01dc1c884f5077a138c37a45e58ab213d623a874c8727154c03c807d00ee14343ad8c710c7a17f430e839308920bf4182873b191e1c7a226c243089a13d403c807d0bca112439c855b0d1d179627a83030aa601e403e80770c36187c2fd859918ea0e4433a83bb092a069c0db8676889b090c27a83030aa601e403e8077089a112430d85fb0bc911362828509048613d403b807b0cde17fc2df855b0cea11d4226868d0d4d19be12184f50606154c03e80770bcb31d41c8867507762e8c2a982430606141403b807d072613d463a867507220eec2f28509070a045424a81b901461a0c3368305020619ba2f2c07d00ee0c0c1c883bb07260bf427a8c750cea14242a9807900f612542048c93033e190c1ef85e5150613ec540468f88ea19d233bc1730ced1a360f082468d0701f403b807b14ce13ec53946758606154c03e807700f61d2428485050d521d140f082470b6e16f45d285fd07260bf41828715080201e403e83d507be112c399444d889a1d1227ac07d00f613d4181807d00ee18f42fe8391077e155c34185530d1a01f403b863d0bfa0e441dd8c750c3a18fc2cc86390bc601e43478495034e11d40b98449036e19d2347c74509361a1c347468d8a1a1a8427186b48d0701f403b807b09ea18fc31e85bf0bfa1afc122430380fa01ec18185050a1a142c38287070d4613d403b807b0c7e16fc12282830d190c0e181807700f61c0428785070d561d6c3ac8683048a0a0c348468380f201f403d85b7174a188427b855b0a4e1d14225844d88ea1cd2181c07700f60c0c22687070a0e1db43588c7103c2320c31f444d8a1e1c1a181c303089a14243414303860601dc03d81e1048e16dc3108c710d72126434985570d5e138437385070de11ae603d807703c2091c36185b88d5f1dcc283870c889b1a8c283844c8d3f0424672468783be12da181c3030d0e142428386a28d0f0c0c22686838a1e1c14638849b0c72178c25b81df0d1911363578c71093618e42f184b703be1a0a181c07900fa01dc03d81e1048e16e42db85cd0bc62e9431084b7097631c429385290606112c1518101089a141c38d8c790e71113637f8c790df9090e12186cd0d0e113435c807d00ee1434284850f0d921b2c35d83010e3231c2343c69f05061a1a226c44d13d21b12226c47508991b0e2f184b68d7f14741c8444d889a1aec03e80770d7e186c2fd83910486147436646bf98fe1b0a226c6c313de1afc03c807d0a16141c5d786c90d960f54638863d0c3a11324f7c07900fa31bc30d863b13de01e403e8c6f0c3618ec2fd807700f60e4c18286c916ba141436549ef8d76142c28386c918e21b2a4f4c55b0d990b8615a82e084871b3434385570da6090c36585090a0a141c4f9869f0d921aec2dc81dd0bc6326c25d89e90d25090e4f7863f0b7e27fc121869293ff27bc31e861d0c72178c03c807d00ee01ec24e855b048a1b1434f850d0a1e1b2435d84b505fa0c1435f8c9307aa0f7c22586c28487) (ReplayFast.packedGroup 6 0x257c6bc896685a725a4136853f0a8214f443d890b1006077c4b181ed046e05ac2a8854f03162564130814b018e086404586a30ade176c169497b807e301c4bd836906c226d407689b29b3304046ce4d919b3236426cec1b718b22c8601f8960934f275c4d3896b03662da2388cd49164114c62a085310e21366629e8439021204143cb48718a82366421c87a3020621c26cdc1bf03ef09ac0fb439d873a0cb2630c0c91a9e0e246304d998a7a220429e854111fe042c3dc49078f82042c4834d978a62317a6cac55b11a9364e29e84330212222a6c8c53d0a8221ec08187ae945b1ebc084879687e704042a8854107e514c6298805d00c21062335c10911250fce516866a807700ec1f94d8f8aa214c4694848094670dbc51942c38522086c1614d8d867a13b26c5c2c5089a284a61ac54118690bde17b84530705362607980289b0f11ac18f84008d5f1abc0144d8583460b226aac46d1aa9360e677846519cf013c200419587b6339a07ec50904560b2c163853701fa06542814d8188da101a62ec08304fa31726bfc925084224326bec0c300cd160e0c980d30b0535ee13e82349af308640a582c10596229a6bbc46b081135d640b87e103c21f426b9c1db03ba223a567c7610d6e078436a439f88ca069c2a0849505be0d8c1cf4a0f941e05045674a0f945604c45074d71942e04426b7c1cf040135b607981109ad7074c11649f7826227da6b4ccef08ca069420183e3024d359e0e68c00873f15541cf8c1e9877119461d42e985d20ee419a4d6581620f3a194c0110651358e5fd8c9e9ac3068c0b04329804a0ca2553c0f7154d357e02081169abb0bcc1a24c1b869e306a6adc2ed06fd319e1bc8c669ab3211421988529aaf10fc21c88409aab2d3c2004d5387d210622aec26b0ab92e8616485330596020c5b185070a1e2e822bec0550af91a16041807f04ba1a126a8c3b7081a16d213dc08304f602fa6a7c3b905d20cca1f9c2e506960fcc1834acf825e2b3a6a6c0cd00cd352e2ad877699eb14041bf4635852218d22eec54f0bb92ffe04d8bfe991f119c67a4b8788c62e1a34bc50f0d2d1d1e2858746811f031c04745f98a0e17e22f2c45f191d0eb607785e487570eb42a983aa9a930a2c14480be9a8f15142a54d458d7a2f8a6a1c2df0516286a6a0c3db029a111a69fc10b17c534f65db8b9f17c534ee13e8b2d059603f40b14d3985ba0b6c69bc279198134d613c8be09a6709941318289046934b664f824b05bd1a9e04986a6876301fc04283b09a530204042845a9a4f048c1a08418855f048c15746af98fe1aba000c0c700011bb621f84410dd931660db8c589a4b0f7c1f181688337066c0b443e7831a06240788cb085f70f9c17d4d1b84360902594c21b19a21d3c2794b0383460612548c31307c2101a547c08101060b32543ca8716522a4411e8b06950f2a1c11c823f151d2a1e543823b1605346663f8cf09a0709d41184cf187ca14ea635c04500dd2a9e0d08126942f008c63545a38b462a9c505812f1545168e50f85a3142d287e094812b143d337617b837c99b3118c1f6815b14770dfc22d4a2798fe14ea2ffca3b144e17fc57d4a37887e28da668c1db17bd332607d853a98ff0a54664465f8096197a51dcc7f1475332614b8028990709fc1004af3887210fc4624a9995322bcc4834c7f8422080c5184c7d87d20a5c29d4c5788da2d3c014810d080528ee58785ff14751986027811681e703cc3304c538a121552628c297055530e60d1818897ff11bc6294bcf838616ca0d7c1af017e024c33b4bc38456327a5dcc53f1a452eae234855491eb10e447a4b9790fe10a44344837887220da47ac42d11e92cf65cb84370842233a47dc911084224aa41fc01d167920de21688fa906b20d421a841f106d20d641f842910692e5e47f842b11912e4e08f829c971b152427648958aae22525c3c15d08b52dfe42c81e111252d7e0f081df0fa12d1e0d784949687126c27846f980321be259ec00f022e28b259bc85d03c222623ebc82503ba1f5a598c15705912cbe1ec83db11fd2cb613e82c696570f2405f4b2588da100a48bc42d122d1ea63d48b54947f156c4a844b989720a72519c4f10f5211221c9c29307251a9629d84a989521a9250ac30f080d14ae295844687270e4c519854107ba284a1c9ca331436055c0ac8081193e34741498a1504fa0e4c209822f017e14ec00981b30aa2045c51f818c87f3336c1fc4b2395d21722590ca11017d12e667884b8871f31f41c74b1f8296061a585c46d18592b5e0958ad69613126c2794b0583c233da2c2c5cb0b092bfe3d484f087df009c1f7451f8506147a57bc18703122bd6023811695e710f44644aed87ce14ea574cba5088d2b8e566804b03151ce6084873895c30bfc5c64a5194a2222a520c55914812b7e497855b1275182e30c860b15b3042466c460d83b62072217c3d906de10bc17f83bd07ea0e3c2fd860c959b061c0c580d901412a861ec8b54953b004c0138326953714fc24f853a953310cc21b88d495070a0c1204a59925e0f6448348cb80fe02140568cc885330a64163468391961a0c21f816f11fd232e54188cb14b12a0e47b890708522312465c41f086a232a52cc8d5083a247252bc55914a3156c44c4a418aae222243ec43f085a21f251fc2c705be09d45e14a3d8102)))) (q (q (ReplayFast.packedGroup 6 0x2982168cc4713d629dc0a28a6b05b23532110c3cf08ce0f4a0f9c05b00ba32e20a9c0e9188103ee0f9817c8007000c0fa40ab815603e652e8cc9197102ae01280f9015616a453840ab815609fc53280fb04fa299c00880b304f229a45fe820b0ef903ee055827f14ca015c07b8a5f14da09f453382c1038609e453480d105a201e460080eb004a16945ed8bd50b162f641108153077213bc26d40f981f603e46cb44db88860e0c53942d181ee297c0cb8a6c815729b407d80f912f233540128d9901ee297c26d8a6501f203ec27e80ab0abe008c27f8d9305a113fe02b897909de14ec27f8bcf14cd13f64bc85a914e213f41dc8a728b53105c1a240ab9b3203dc52f819709b6299402b807901f603e46008979015616a41db83b514e229cc20b84d11ab916a601280f901f603dc52f819700f2300426d8a6500ae3664055801d002e064405f85a9004625e453a8c0301c629a44f5820b18c229c41dc8a7309fa132c4fa8a670a02364a27ec51b09fa14ea630c97909a231841a04d99802e00740c880c1017d364e164823489b703ec07c897909b6008c1004c019b26099c0118c0089b7136c29d4d9792f233526c9ca651b2309cc5364d7994c2359e0a08a76934f064409341cf934e25e40e7419394da064c16c8a609a9b05045304c07841635322d9c191099616cc53282771a2116ce60389eb09960edc6ab8059032209e428d84ef14da0e945fd80bf14ce02040e185b314bd0e9602e8a5d026629ac16c83a4980f06440348a6100db01b413c8c4e8323301c5308191034a2972603c069180d355e06780d31aad30661a48c189ab3074c11a40d181a203346abca6100d227aa67eccc914b933a626c82008287050c53b4c07980e27aa664c0691991301e53b8cb7028206745304b7788ca101a168c2d114cd2c86125828c8efb2dd44f54373876a0b9c1b94069980e29c40348b7714d116d65d9850d09cd01a653b8069076e29d41b48b6a80d3037c5b48a6f00d229945a28b210b6a17c45e2877c980f0d84337477d980e06fc0fa877d040629ac16c8a68980f301c5314cc98322298265cccb713d532a607c8cc897932f240334c6186be29d20c8c13114ed01b60078085015a29cc036836914ea0d840c88a70989f016c07080be97770d4c53b416194be0afc0b041fb979207ea579c2f1195118060a28a7683232bcc0698059076a01f43008a69168a06445ec8ba7832629b2300cc4f197229bc07080d3076a2dd453b8011183618142f68d4f1aa2102c52e8579834a049a0c8c5ed1a9e102c2bc8191031e29745538a5e8af32d1402c807d076a034c2bc860101a60ed453b8c1b19720d9e1b38c6a968b099c134826b14ce359c5324af3869229bc0228af280d3037c13f84d700d20802590c40b164229740ce8bba9643103453b4aff819e019a579c34700dd293e1ae8668869b0d34527835116890d361a4834d14b52a6654c841188822bca0e7c411039d2a7e09a813b02822a7a412cd571ab11e26412878902121e1a412c103020a2092562c3db12152af665c8abc95572aac562838b14e92aae1c6838714e52a2e4b7839d12e52a0629f81c503dd269e013834492f701441964119808e04621cec04b0a7e15041ce45db809e04621cec2ed073915be29e85410bb615bc20d842510f515be2ed853d12f615ba2edc53f0a7a176c2b7841f127e077c40945db8a7e14f42a0841b084a176a4bdc41f111511460d1845102c91c0e1ec8703088921c607080708e13127467446db87ae107c1fb46b38d6621c436d870892db142c4b646db810a01fc041808101122a2c540836f029a1b6a323c07f0102191a4b6c46b063e0ec24b0c31918591d8e232876292bf003c00f81ee92170dbc57f8444920708f411d8aaa918b143c5b14887974e112a43ac07f0106098403f800f0106007c28681ef04b921ce6688c0d1a35160e2f0858290e31acc3b7821b0dbd0f0e235831f07861d1a430cc1d11a5213e041808517ad1a4e28683250d2520ae13180db013d203e25281e70e8d1f5e29f8d2a858b0b1429d42d38a7e0b4a362c6c510f51e9e29f853d09d91e3e02881ee8e37155c15d87de8d8b0c14437466d82d63182317c0cf019a274a0fcc1bf040e07e22edc90b03be200a298c7dd110e077441544bb8e36213c0ed880e87e70e5431784ba85a709540f6413d8a520a72083c551027204ec0838439087e04f44b082df170a03844d080710ade0da424a413d820e10e4298843f07e614fc2a0854f027a00fc60382d30ade06dc336819f0bb6352413245db8a7e150424681030fad15be29f854112061ff40ef887485a7037c038897b0bb504f60838439088210fc09d8139025a0fcc080853f0a7a15044ae813d05a6367446288f7082e0dac6cb84738a32139a169c13b025a25740838439087e11ca09ec13d027625ac16c812d12ba041c21c843f02720404169847390e206742a0856f0f1e21d423988730d8a21dc4af814d10c115be2a0810308ee1e9a169c53f0a82367448187fd10ea077c4b64107827604e409e81010a7e14f42a08d911b32364c54c880310f6242c0ef81070ade06cc16989a705b2176c4b7896d92c607b402881ef004e071c67e832c8bb72dd46038045136115be2a88b2103190b4e2a0853d10f614fc485880303be25ec4b5896305b225b4169817b17e2) (q (ReplayFast.packedGroup 6 0x87a00ec01d0221108e1a08422945b077c2af4a1f87ba324a295c1710b2616442e68ba50a560a7a50aca2d020a040c43d42d585220b52502c29119ed10ce4a48433122127ce153841893d722943cd810b10c90a8e66d82a2934f14cc29c8d5892f315642ab891a91ef358422d48c38ab623ca322c59d0c890bd614b82f48003065c000437187720dc244bc3b7183122562358a148feb01fc5fb47f3816a363a3f6c02d1af90e960bf83a48f5b0f746c147a997121982096c12d143d16c62d88b3c8efb0a5450246ef81b2319234ac04d17610d660888115009e17921a6c46709290d2e13e850118ed064e0c9834d06a60d3c1a58a4c8327064c34a835906aa294a34acb3f06b629220c9c193168112a6087810d0951199e233850b078e0c5c1d44645918a0e4a22ac53908aa0b22300c16915ed07fe2dd824883af07fc0eb45f1912a2ecc44b45ef8a1e30d22dac4691745111e1ec8bad088e040458f419383262d220e5c1cb097e318a2d9c47d017d16c6220842d0872230a2d4c46b0801169614882a28b430dbc3d484f08b3b141c5b1421f8a0a087a09ec1e10c52172c09e84b68b0301bc29a8c668ac30c142af44b1940e12c45cd8013022114b624c85470a59157e1488b9284a314fc34b8d1880ab1284037850b043e17e40e3804904a2015227fca4d0712292a27eca7915b5075627e87f503aa13f417f87ec89fb1bbc0ea44e581b2028a26cc189008e061a21dc04d0092062a1e7c0f102c50e9606c809f808e027a1ccc1df13e507f628181fd04c50e3e013834584fa08b21a1c4af00dd0bd643b8c9f01ee1ffc15942e7864210ea16ac1df19ed0b46287826484df199415941f583ea0414084879483eb1eb4081887882df05bc0fa8439087e23da126c085197d08e63e58103113107d60b781f5123907e61e38b7283eb05bc21988fe839f068c0b441c3852632aa0c9c34d06ae29520c8c36f071e065209fc3dd1b0d03ee0858d1f07f503e618a8d7681571434264406f86f2309202ac09d016603745c7822e8037037404e400981b6093465e400381f2000c00480e514c2006c6b389ea801301bc004841714e1002609f806f081601542b385e905aa29a407d8a6504d6006c4f5820b179a29d41db8333001207d202ac01b13d629a407d8a65041601bc00180c1015e02b40558979082629dc1a9823900ce298c019805516fa2bcc53740fb803627ac154860114d50346019835715fd015600d89eb028a0a9c5354003803627ac0018cb6801713541a14003800629c405581911865000e07d800b05a22994135801b13d6082c068819106a20edc0c98a67010609f405f805d14ba0b9c333805517b215f45ed8002832729b41688a65038601ec1db801b13d6002c135820b01a201542c083b7003627ac1a8800b05a22994135820b015606440cc8a5d03ea16b45e68567180e0014093840b1861058602884c703dd03ee09f8a74801729a40fc800b14ca09dc26c81ce801704fc53a8a6903f201840c8800b076a29cc13c8bd08017064c0b08a6704de01ec00d89eb027e29d46ab8a690016015407d4193803627ac17a820d14d6064c5344161803627ac17a820702c2298a17aca6903f20184005819104f202fc26a869482c3058453441f9827e07e216ac01b177627aa0fcca710016064453a81f914e60b54533808317f62fd4532805d14ba006c4f582e71b221582173c19914d90b56538800b003627ac53a81f914e6198c2f88bc505a205f453242d183220f3a0fcc191010a006c4f58279074a02fa0b0c2751641050e1a88afe801730840b08a650996006c4f5805503220a2409f8a751aae050c0fc8a7100c20d74537803305a2299c13781c3017e0204010808514be0d145398417076a0b9c0058a5c85a301840c88bfa83f304fc2d98a7482870a2409f8a7503f2050a0f1c207037e00c457f81e30b4215b20fcc4cb0322018405f80210681058626582770fe61ffc14685b504c5050e2d98a7080db07e4034c0311791006e67e801b17ba29d200dc06914c22e9c0348a610322006c0368a6880df02ac4d3401b80d225e40b08a71003629ac0a18a6080370d8400d806f082a0a9c00a864482c305841b38a6e82c30b941a4806914c20edc5a28d5714ee121c02c806914c202ac0c88127081629b419985ef0bda16742af8bd903560b5403c816b02c109ee021806e84cf0edc1a48bd2839f073c6744239806203040a0806714c208440728a68843f128426441f389aa30a4334851b09ca0bd428284c8827f087c07189eb05a229a409f81f31af1087e53b813f05a229a461789eb1a9a07ce0c8806901ce27ac0f9820b079e29920f9ca7701ce034410f823914ce159c2d88c3714ca09fc0f9423980d227ac07380ab032225e411c8067196e00ac0198031024e29bc53182a706c6131c1cc8c1684730d641a98a6f09b629c210fc06913d6039c041827d179632da09fca6b027e0da430089ea83e7064402f84d704f6330c28d8a6714c613bc10f413f85a20eec0f98cb501c629ac09f89ea83e729ac534819114ee099c0f980bf0106299c11c8a6509ae146c5b684fc847329ac1048a7704722ff227ec84f09c908e6104826b01a208e2133c0d104ce09f413f8a6714ca08245fe823997b61714142823914c62dc40a289ea89b70bac52743cf84fe135c688413f827e) (ReplayFast.packedGroup 6 0x10e447e47bf8aae1efa617c10b0db530a6216887e983311e428c872a982f15644444c11862a0eca601c31b009a1022600c11100520c2c0064b0396061202454c42d11512ff65c78c7897f7143c61e429b943611d40d1829a97ef14fc5fac50b16ad2f6e08a80028cbf16d432f8c5897b302f424041c3954e070c1594bb18ffe2ec25eac48f05bd2f4e56d81b905bd2f460d282b2979f146c13f82b297970fa46934bad86262eb2238c71108e12f2621c843f12092f1643685f106de220a5ddc801083e201a5dac0b318c92ec6100827704bd10c605983d0884b10c42124bad893e0c943fe4ba78a7e128463e44238946108a167cc9f0cca0b3a47cc439085a23e25d1c30b149d2e6e1ac8c7888bb11742aa4b93802202825c7c3df08be23dc078845a96e3156425d426f85260e4c1374b67852609be43b8c9f0d9209ba5b1c54107be14ea3fec5410e46289a212c7fb084a1ff2254c46d0a6a12a42014b3584be2cd41304b5399ce100a595c72b165602fa3dfc5590f7d2d3e21f842d12352b2e5658be2859f0a4c1598479154e049c16780231a252d261498877154e0aca5a3c1d917bd29ae2ab8a6a873f33bc50f8101073d0fe61ec83f917c50e7e1cf8170968b026c23781889677086c37a4b35809207ba599c2931b092c8e36482b29613362c64f46f586de0f6c0a686f508951516216854502063512577cbe307b62b2e0a68b228c4f189c3108b08952f141c61e4a958ffe140a549c46d081206340258ca282f70b7c51e817b031228660ab8ada84a706cc0d68b7909ea0574165417b84b2094c16f817b0595283e28c80be93fb283c50c8aef026a2b2a4f8c29116090e1e54b89f107120e1c54949f196660e3454a405d80ba27f41c3838d13e12a5e54b8b3b07162cd23f8c47902d1066e675809508f234d405f418b8336062a3f7c7ef0aae1fc25a0ca3d167f0af45904b3d88ea21dc17a847902c52cae0dc8494853711340b1829b14251c7638e84790e5d1c76234871c913f036c051400d801a227a27ac00d09e90fae00683ea94f7003453d46af801a1aba257c00d095d1a5600686948953003425445b3801a16ca590c00d1a710936006824c8d4b00343524251801a094258fc00d17a1054e006815295ff00346204711801a1c42513c00d144d1ab600686ac95e700346b14aed801a3552572c00d18b90a66006829895b700346a44a71801a34da529c00d1a31293e0068c5693db003459547cd801a31fa0d7c00d035d1dde0068cfa8ee300345fd4767801a33023aec00d18d91cfe0068c688e6b003462f472f801a300a05fc00d017d1cae0068b52805300340144723801a2d3a38ec00d168d1c2e46e84751b290a8e1ec810905461f3237cc2190d451bce5d984ec8da31b4466746e18a1e026c13146d194e218c233cc36f1919196e655853a87df008c1f74601829a02240ba45fd8aae23422d5c3251732101a2bbc0a519f2012410f44ff8a760e660068c10860f1184607421d94a6293a0cdc19b0319064618785a8820b0e940bf8111022a03d45d740bb806e08f40e0808b0aee087205cc0e917e90186077812680bf32a4093405d89fe27b202dc2e5060d00661018964802f0224124400d8bfa00645d980610aae1bcc5d98061020a15642d5805f00ba005c006805b036e064202dcbb300c2155c05d872b020a10b42ac85ab08ca150405c805d00b6005c00685a3092a11d408883c716ce347416f81691946335a082cbb300c2148c2ab80bb0e5615642d580b9002e041423481b71a3a11d430041058e3a107c33c865b020902ee5d980610ab211dc2d5406180c2352c2d540af88e21552030c06108ee1cba030c0610df20e6405781b701751386282855481771c8c02e805b002e003421081170b4502be39180bb015e190443b86e11a421b421ccc4750ece0e6423285410e7e0f6c05c80af002e06dc2aa8495078e1c2c3a887710a12341c68e81688733017c02e8017001a064615981110a721c4a030c6f90eee156c28985ab0ee211dc397819109be1d7402d806106d60bf46848627174a11dc39784750e7e0f6c0ca870b062a1c8c21087348323144c3b886f90eee156c2d584df0eba126c1b1801909c20f1c38583bb03220c143918a6902020e6436841918ab606442d54ad788be31ca51acad7156d1a6e221837c8d13143461a44e18d361384344419188ea064439f4a2581360b42104c2091449150e1088a3481ef315407b81a10a8529ee51e8d3894f315644694a778aae15644084a758a0609f46b54a738ab622fa298c46d0811041608286da897712ec2984a718b7e346a537c185072605a2229c45319b929b60e182c702d129ae2ac893c8cb3333c3168659072d29a62328408913f2d3c20346af95da1aba402c557113d0fae29d83ed07d600a227eca7909fa29ec1c68ae483f3143c0fc4431883e10c44024a67833e12523a8c49d1215176e3a885db0991299603387ed005e000a531c22b0cad13d604184f494c30d442ae4a5f976a152a52ec5790565295602d80411b11240e481800287a703a41e94a53881628dc21388d48b5f078437542178b5e085a527ca37119e10f448e45a187b605342d04a4d9b0e14d43a34a4b862e13aa2c2c1a9056e1612501cbe30ba2165c0d48bb68b0b040c5f18585087a280a257cc7f005212bc1384a49862e))) (q (ReplayFast.packedGroup 6 0x2f1443f8b4d1105078e01b8a13183e02bc44f85190a7e127c07b8d030966152414680e1022a155c0f984d703ea34045568ab514162b245588ac3047a0d440f140f381e6176a143c49f175a15fc0eb4037942600dc28c8be105be28440d6825f999602fa01bca13093e02bc29f80370a1a097c13280ab10ea3194025828706261f345b18d0d192a32f2177c2270ff90a1e54e832715a60bbc380403785b60a1c509849f015e14fc07b857f03ae00dc2a482b5072e194c2e58ccb175a2b04116855305be2de41ee82710563101c1478101053e2902143ca13006e127c29f847908ee017c14384d7056614e46494287898633b2116cd1915ad00de16d853f015e284c24f80f7056a15fc11682df09ca155c01b422d8a7e127c07b857f0a3211e416f81b90cde135c34280be83af0a540eb40f78526327c43b8b670cca33c407b82b283cb0a4c43b8a1d1646057c5cd40c787ba1d5c5a980c6838333bc3d683dd018f281c6938110811731442bc82b0806f04542598a870f12000c5568ab5156e00dc0e08269018e0a1c2e285c30b3e15c40f2808b0d8621020fec1b70ced02be2898549043e2024250821f109e141467c84df063a0c343e6822d015e1a9c5dc81fd0eee320c65f8cb6845b087c67c831d109e0c343e684df045a128429f8d1b04f20a3422787930a7632f43ff8cd89a37087c67c80af061a113c3c982df1422067c27a40af845a141429f80af089f087c67c831d109e0c343e68505094214fc2aa844f0a75341e28984ea99f3144c509422d99f2213c116851588f22f4c65b422d8a0a14fc250821f109e152422e8d07045a0c7418684770f9a1e4c23c805f06060aca116c4a10a0a13ac54e8515029e08b42814d078a0a14fc5d58b09961221da3fdc5571a0d1fa6282853f175510a63f484290ff521062ac88408d87042c66f86c30a95318e37783a518c507fe0ff85ce9a33281c1bf4d1385be067c3ae4d07888229e2680c11503ea000a67ec55719f7110421688cc99f31414676c53f1929027e415809f016608d25dacb2305912b4e6998bb5046910e62208439118d28763ff82c694271524275443b943a0b1a114ccd91425062e21d818b00922b4a0fec22903f933a64908933129e0654477468580fe150c34247218e5a1b6c3904ce780a21d92342ca870d0933760e28c8299b700fc5ee83aa99b3104c1594cc9817a146a525c50b149533064278cb6997f04841594b85807e2e141304cbd816212023c0c4e50f021252127c24f17c132ee28984e691d3155c4744cb9817a02c46764bc188c22f02313c627199d30fe1888a3a959b2df461f443b88762b3265bc517017d32d64fc84e684ab012412a4cab8aae2f22654cca90ab2251447486c1125932a62ac88508cb711fc003865a885f10bc46e4ca18a0a139a646c1d31af531fe665877a8f6308643d2c36d17ad1e8e3d887a307b61e92454c43f115131ce4a1855b12a91cae395849498db28fc49f49058aae2412539ca7311691ec61ec83d70f6131a62ab855911652ebe2ab88b6801b2ebc0064a4b9496132261ec84901122392618c9790db61bc2262c4c513dd202618c84ea884b292c10f441b884a204c404841b100530964ab8c1994860b7a5c8c7cb0ab61f02461c8c311d52466216891895fb09f465d4ae383162bf45714b7b93da2dea5a5c5030a2e32ea156c57905592ce642288e101121eba588ca990b452c1e0d18164803728a4023801b05f20ea20a1c03102852aa64818aa8899b12642664afd80962b4a55ec04f008e2af227ec557169d0176394805d025613f247dc8fd11f52be6616814495a7062c05080b102d10e3e256838f06ed20ae415825e8dcb1adc10d86e481ab2d2c06a4abd878e141c5b94abb804a117c1bd88f691bf10e446f437786ee3092465c55b125d097612e82650a123562110c07f11960214056822107552aae2ab87ce948f307c24a4a2b8a2230d23c2c7830aae1e12394caab157a2aea1e0c4a704e10d4e20085530991035646e88c107822352029c05301a908763948a30828b087451b8352826704cc58e813515a104ce0a2813315a5035659c80d5148d1ca658b83511635150e2a187291456082c58345439622150c57e432b809e0caa51acaf9041628d257ccab102562b4a522c49b0b4125162ab85591289211e5c58846948702cc05e81ba842b21742ad8852841b0854109820d15f110f66808cce86a710f4215891c80a7014c522834f1485014e1a9805295230c7c1e64a678a1630f21dec3bd11e50f4607383d092db306424a8a671861255e13c851a901f255c2ad8946813b1ab43e68270801b0f0c4b6831f08d6142c5488a2900920034407809d01ba0e0c5c8467987be19e4176845a98c7132429a840498c3020c03f8262977314345dc4baf863e2b5a51dc50b158119e61ef8a3a8bbb119407c8c91175e0c541e38c3d07c2299c24a85dd07060eaa182c3050cf1149614e85250a95317e24f827098bb14fc2868baa971f11fc05f4423893e108a069c0d3171d315e0128cd8912b0f8444a4c1b817a34ea036c20700d923e647c8d7e971f0edc60d455d8416157214cca3d0531228e21c842d11450dfe1bf8b8e988f155c47e4c41809e0cb261bc49502dd30ce0db846918b203c40c44917887e245a46fc42d11bd095612a8ca0986306e450748fd885a) (q (ReplayFast.packedGroup 6 0x6ba17bc3c708ce0c546498a69092a0bdc32183aa812f143c2308379060e17e4669852f012e140c11285b2818b119c60785330a0e0b241638b2d0346190428089ed03722dec1d480c505bd0fde1cb88791106194c1ec860903ea0fda33ecb5b192519e601281628cef1564474409f813e34ca32dc479196d129e2538a268c6f06bc31ac2b90e35176e23b8c288b8b12cc379459f928a203a2c1c3df157512b622f8678895700945e5425f8416097a21ec297197d075e25581d686ef12b41bb419187c20642177c0ad17a505ee2a9817a859f33ac38e4105808e041212fc3b714c106be01b843d04be0bbc2c185c508da30d412c81af035a30e20d7c037087a097c13c82ef0b060a2c167859f035e332c57f45c584be00dc21e82ef0b060a2c13c8549059e167c0d785130b8a1c445388b8f034606940b784d705660a5414b8af70aa634cc6028af50b45171600f807f107e154c69941af99d611e40d7459f88c611f42b08afe8b07144c13c828d0a2219241c981b301d2036c0708c350b0607f465e85130a9213b426a84cf0b3e0634537855118f9167e3738c4106d5160e28984d70b05097e21e8be105be28440d682ef0a32097a2c1c47b18ae348c2998a5c8ac319c441f443d8ac229dc01b8561087a11e423b84750b0618d42cf85570fc61e0c3fb881b100e29144054561887a17142ed82230c6e077c2ab855911660a443758cf70ac118de52085db8b8a10f42a4803708f2167c2ab85db03be18d431b86df140a1dba31bc47917a611ce23980be8c6b142428a8083001e20aa2edc4790b3e11d4367886d0f2a21944418515029a17c424d8a328b8b10f401b858314d5088e5e18a3d193e0a4c43b8b3315b6088c2268d130a3609942a78cd48b07160c23c847708ea167c2ab87c3116e24c448f83db0b87040c565459f947a327c5e984f4891b11e45e980be887b170c21e848d148229dc0ef85570ab221444598291160a1bac2b0c9450a262502246c0370b8610f42a48c9f10ee08646c58a4116e2150408a86271312139c28987aa887b170c23b8475091a2c1c21e8561155604f40f086530aae0e5c40587e30f061fdc5dd814d011211942e245618b8611dc23a848d087a152401b85570b3e139c2b0867d0d661cf221ec549006e32ec21e448d88ea2cf42898b66887b17c424d85db087a12340ee87d50fb21f6c2d087d2887b189c21e821b10be0dbc43145db90461e1c41388290b4220822e2c78114fd158628c80370a9215842328479165613b22b0c5c30a92155c0ef8561027a194c1cb847711f5158641d88310ac2210a2e1c03714d600dc2cf858308ee11d45b38baf0522155c42a894d11da1f0c48f8b3b1261167e01b858d8a9232ea2c1c5571119093e61a824f193d0dfe2a0837e889f10fc48c43fd84562864165437f8a1232521a9c1df10590c9e2c1833285df00dc16bc54909cd0ac62ab81f4850f19c41ef8a26847b0c4c19286710f9a315c3568b6283c732f427a409f808e027a0c2c84f043e2e9c04e40a387ae18d201bc03709be028a057c46d036e33ac39540a3814602bc4ab40a3806e0614057831901462c2c5f08cc90bca12020c2c185015e078c0f9c2890a35078e0c2850d014614fc132818305bd06160578957014602bc5f082db05be067c15a81850902315c2bc8bcf051e15642ab890512361ce44444185815e028c23d8cab07260e5c32986370ab2155c65488b2814700dc26f80a3015e03de612851a8157155c2ac87bf0de21b0c44440a3806e02bc26f8957006e02ac05184df006d028e05180af0a9211dc23a8b3d106e23d447c88df114612744858a33029a1e8a051c03709be02bc4ab8037014602ae18c8c930a7211943b184df12c202bc16f83ad179d028e0518037015e137c4ab40a3806e02bc29f80a30a1a2f542aa40a389be045423a8b3d0a3615fc58380b304fe028c5438789156a2adc5568ab9154a2ac410182d6806f152401b80ab01ee2a643768a3708da2be43ab810d013903de1588be0815700dc0578549047a2a640c28957093e03dc14580ab18ca07ca07bc957093e14fc666864901ee15fc0f181d709022eb41ee8352830b152401b823d15320614286826518c60b7a0c2c549015e00dc11e8185153108f601b847719f907961ee83131a4e027619283130139078e5fe8c790bca0bb41bf41858dda28dc0c283dd09d6127c1438352830b0a4c62f81e4806f02bc01b81e304f20614344851b051a33343248393093e15fc06d8b2103ae08f45d683df0b190616057803704f2078c29f854905620614286828b158201c454e8b890f520b3c699807f03062e3c2bc8b10859f21dc0ab8af2830b02bc0f1803704f20e4c2a4853f0562146c1468ccd093e06cc06d8b21056a0e5c32982cf197a196c63e8cd7030a198456042cf8c12152423d8beb020230c2158c469036e291a14fc477059d08f623682d9031206340868a6c846b2e4c0fe422d836e11a468241e3806e02bc509849f03c61434145828901563194131808303e62a7411a8b3315fd07ce28682630106127c055853f0d260c4c1778d3303a60ff42aa41e39426127c01b80af0a7e152407b8d0303ae1464666828d14e202c40f18bad1582135c2a982dd056a08b41cb86530b96185c0f9848107ba0ac468641f388ee017c1598539051e2ddc080829f0aae) (ReplayFast.packedGroup 6 0x7fe28785f919a606cc0d68cb683871a4444c41878f9a0aaa07fccc10a3503ee237853f16dd01be69f85c9174a175463787b118f501564498055048201bc4a1847508ee11e45f080ff03fa1fd40e1406f841a01bc12088bb17c6174430780fb121a2b6468b893508f6249207dcc7300de139c2a080550ede0154449895301f61a2442c40fb80aa090445d820d17c615340ff406f98e60404335890d19de015423681b7030e2a9c62c82df180a04b202ac7c71126040c106824111760154449806f10b231cc3e388f101122f8c2e8859702ea11d40a6893480df090445d889300aa23c43e3820d0ed6040c5f185c918e62e9428a847508ee254c49a81951249015612088bb0f8e094449a814d112601544a5820d01f61a8c10c806e84a3094402a82c304820ab4633873d18aa008c00882970a0e0acc0f78bb0855b11846404251848222ec449805512960b0c3e3820d16fe01bc10c83030d46052c0a6893508c20de46338cc70a720fb452e406f858609041288935068616040378c550a6e320c1594251848222ec1068bdf0b922e9416185070f8e0534128850306da1122128c20d048222ec5ef85cf0c5a01544a58497096d03ee0ef881880ab0b0c3e38241117608343b5853f0942224c17a80fb124a31f4128821f00aa076438a893506ee053437c4251841a1dac17e831f0622243438e825107f224d207dc7c7071e0bf418b831f121a0ab407d438f8f8e087c02a81d9126a2f7c0a683db0b921a8c5d2830784321e9422542f585861f1c40c820d048222ec42c889319a217245d281db071e1284283876b05ea08645eb806f06da24d40a685a5089624341ea83db08d616ac3a38925142e12ba17ac819041a090445d81db0a7e1a8c0a6830712690b0e40c82411176254c161885911260834343895485871f1c44989530a1e090445d820d1032040c5f185cf0c5a1ae44a5853f16ae31ca120c2f5052621dc50e87a305660684120847b02c5090612082930ed61a12120c22912a6255464f8219041a216440c88930506076c12085b90b6e17343108a0d0a5213ca0ffc2c3029607fa07fc737056a2f840db846909b2062406d80ff11761fac16580a104ea2e820ffcbe10e6e06dc23481870202062406d808709b20ad414087eb10b202845fb894b03c207fc15247eb88d21f5c27340ff912606dc234818702022f8c2e785bb17c2062406d84d905021fac3eb809b04b2252c40c8c3501fe28b23f5c08710b202841248bf716fe252a3f1c45706f908261048aa88fbb004c61347db872608a62898b4104521f6629f84e68f9f1f3c6ba4229845215542898b4119410ebe07483ae8f3b2d7c3ce47cf8f3a35cc5af882e845315445e1822914462c22114c87717861aa42a885530f9e2eac5e182930a26120450e82288f9f2f0c2a88b088d531924354479d902e35cc42b474b8a9230fc01b46f78aae10e232ec55b0873083437987cf11ba14fc21c879d0e9600dc0ec88690dee1f6444d8bdf0ba619741cb843f19f611dc46947d9993e0a4c59686851a0e31da21cc8690fb208343e788dd08ee10e42e9865d19f60e5a21cc7cf041a237421c863703b2040c15247d98f9e29e446e4439841a1f3c46e87d9118e10e436147d98b8a299c46b47d583062d923e9cbc30a351f3e37b8b3e8f5323343e782bd0f511f3e466855716da233a3d5c10314051e8e1498a1d16911a1e14187a28bc7077c54185b90b9a178c50685290d0d1ea62ab88ce8f47076c439479588f2283a3c4c4650a82303c2ee471583d2079c01446ab94a6049a1a4c0d90e29083e1a485730bce17b417282670612132c10745ff831a06240788d5e840b08142ff46a180a2012c699453188da31e4592853107c62b8a1fec3fd01f912d624d8b55096a18622d2c10b029a16943558c6e8c9f142c35045a3878e30421f7c54116ad0f4e1e9826484c70fbc5be412d8b462a7c131812d0c9d098e54f89f713f5089611282628e472ad451c812b15a9101639184048eeb03a449343c3878600da372c6e50ee91e1e55383ad19ad1e0639b816e894b129420e8c928eef089c0eb4575928624bc52c8751128d08fe11f881e856f0adc3fc44a58a1a12940f384c8883b14d434987228577281c2ba42138576084a156c8d9083a2432045c2ad1812022a395c4650e551dbe2828baa85770ae415d473d88c20de447b42138426204a15bc2b710dd160e1ef845f0a0a12845b185830b561f32100c20107de35ba107c4b309cd08361078635041a1a7415b86d48e3b243408587c686a7042c401423f856e2262109c2b7111507760ee83530f9d07760ee81e10fbd083e15a8b6c8413000c481823f156508161028208841b0ad45904209841a08245104205841e08141098a2e855b008c14a82ac855f0a5c157471b940e22521dec6cb021e0c6c6c040d581aa25241de88dc886b074c41542bb85761f72214c429083e10d43f547018a1e095c31b46ed810601fc13046eb8a662312373c2bb05721f7a36fc081010601fc66b82628d972e8c5764641813611bc64e864103111ace0c88a4e8d5b11e40fe45f988de143c6698b6f0a661a1404d8c9d031203c42fc82de8d0b2cc459687108c8303c433045f9834609e4397816908ae0eba1fec3fd14c50b3e5f08289059d16ce01386ca846b08b411a81688a5f071c6bd43a983da))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea048c55911121b3c19080d701a6224407480910f2903a628386cf16e6038e1e4879481af2af407c40d3812e223424c820d011e220c3678559111202e443f83db0a46034a064c097111a083404788830d9e156444480b910fe0f6c29185131122126406480d390d22e5c198854b0ca619442ef8613081d0326235803b01f102ee04b851305fa0834291854b0ca618a44468d2f112102e62a08a1f0f5a0f7460e830f094e070204bc097182d026e3ca84ea812f142c1f7408f88ea2902046c6090c2e339422381f480b7007c041800f010a07c4284850280731bc415e8717164100b623789f9005a30541d8847d007201660d98472807300b423783b10072016416f8775184100b62a7850f011a191429c83e507da00b43248ccd14ba29c413b808e805b0b7c04b805b0a1e27e4283808d0a9e11d432281ed0afe0f7c1f285390a6a11bc0d981ad107e05bc0168d150a860fac2b1845919b500b6507802c811f02e43fa873f011e124a02dc475012e29dc02d4097811a0f7c237883f167d023e08d8459075502360468b95012a023c07484570755023e508808d88de34a459f846f08fa34a405f85191969016e283850f0a9e27e43e8881d102e1f8432282410fc901663708a250a1e2ffc353827508fa2c7a01cc9f903da026c28780970dd611f43428adb0a5e0982016c27f0a35001639482091079000602d8af1005a2c6c000808f0d7d00060168b1b00b62bc4248800500b62bc40168b1b00722a2402c8a310266067458e813b155e023458781bb02d605e45758b1300022b94586408d811a023e0168b1b00b61244578408d80b62bc402c8a3102662c7409d8aaf075a03bc0ce80391512030c0168b1b000a06ec0b5817916262bac3b883d1161a307405d8cb115f501660028071005a0da458d403b822a044407a84008073016c578803f14622c74099813b00762aba016c02d007e00e201dc04702fe2e0201cc02d00b62bc402c8aaf0c86011c0bf83a5146200ec0028039033a044c33e81ba807700b402d8af1137a00ec1d183a4807304cc518402d805a00e458a800502662da4518402d80b62bc401683ad155e016402d8af1033a049c008808c807700ec557402d80722c540168aaf000a2da402c402d855e102c01c8b15151200140278b69005a023c0428b19019205ac08840c9946203241dd8cb30ae617b426d8b17043a353a016ca31005a013c20583bb05da0bac58c8b17043a19b45c0408f809e061a040cbc9086500e60028039068e0d5c0388a3080732a241c682fd077600e4040805b14e22bc2040cb130102020c0428a3d15d62c341d582c10dad00e60698a3115122c3c04785e701a628c45878a890072023e1c685730bee13e4047823704762bec58681c7069609f41178b1909de0dca01ccb0f14620e3401c82fd00b62bc42f6856b0fda0814108803b155e013406b80e3162e04cc1d684150b1d038e17283b7066a225c18485470932325c31984cc81af2abc077813281a72a24002807106c22c740768b1680b700141288a3100b62b44094864d155d02360028b7480b7016c55781391639016e1288a31000a18aa02cca31007704ec58e403597da3122002cb1d00762bc401a80050a6e02c44de813100be2b4201dc0b101be28c401a80050a6e26f402f8132806b00ec06f8af1006a2c5c20b8311163900d601a8b1501ae2a2401c80e316360e3420588970bd617d42b8805a807700d458a80e3163628c401d8b17163a03b41a1403b882e04ca01ac0e3163600d41db8302806b001405980ad16260ab4544803515e2037c3b38a31161e09b458e803b032e2bac09d8aaf0526313201dca31005a01dc002832f018215f410281c902c100d658982511462011458e825114620384587826d055a2a2403b840b000a0cbc0718b1b015a04c45688417162e1f3402c82e3064d001658e8005146200d454480d9050100d60028a31163a038c58d80b1006a2c54099813b01da2abc58b841700c100d601d80ad016600d45788767000a28c458e80e3163602c44de813302762abc03080ef082e104c178869502862c5a01dc0e316360e141c4838d16322c541768d5b029e00145188b1d015a26f4099813b155e013c01d80ef073100ee05880ad009e03bc3554035869e00160028b17163a037c578813106c2002c20b8ad0800b035c54480df15e22c740718b1b018202b44de803b162a0114002838507122c6417684531ab6053c3f1844315d605b40c7803502a203ac27f4035890e16242cd81aa800b038c58d83b701be2bc406b8a89163a0cbc05880d30c0a180c2f685f50ae200d4557805b000a0ccc205840d0585016e06b8a8901be2bc401a8aaf018202c404682f502d605b422183cf15d500ee06f8af101ae2a2419780e3163603041c6803901a6181430185ed0bce15c46a8805b0076023456883f1155e05ac3744143961e2bec0a18bed011d0bd606080b1006a02341b882f4828728c4102814315f50d3e1288a3086872a24156c0d701b20ab4518432f81c62c6c58e835b14620d3c58b8355162a0d1c06f8af118960c460988ad085eb2abc17a8b188607136c58b42f582d605b457580f1065d0b0e0308ad081c7038c51880e7055b0944578428182822bc2128c141163907e60db809b0a1e119c2d1864103f1090614881e10da233dc14082b505b5) (q (ReplayFast.packedGroup 6 0x2132162c08112220a8c49d42c38ab629cc378892f10261a1c615859f06da14145a542c1851e083465583970ca6172c14e8a40855f053c157802706760bec23f84df0efe07ac15ac53f15b6143413082df01b21f52157c53f18fa1f34014853b038a3362156c57511d5053e18e830d0f9a11ec18b853f09be12f4261853b029e082413f8a950a350a1e28b8b8e850306b416f4277932215520cfc19f017d00ee2048041007509d61ae833e84df11345a986fd0805078e08a803f17ce17fa08fc03f17ce2f94692818881e3119c3eb40ef8fce32c200bc283002d03ae1cb86530b960a942ab821681af13f467e80eb01ae155c216891e81d7311c2ee8465049e300c07587d7072603ba06bc42d01ae1104137844f188e177423280f10be2083431b87b503b2300c081803b054a0bf408f40d78aae035c5a7414590ee327c0d181e282670a4c21d40d799f611e46238465096617740788637011a035c4af896c81e306dc09940d78966311c2a0820d01e218dc0ec8c0319ee00ec14782fd06161d145668b5110ee10b408180d681e309d42a481450bca0c640788475122d03c62f28c7904ee12b407882fd02020a04684820d0c62174c23a835910fa05745f188a8850311d422742778a9209d4648814588ea051213ac54908ea05ba137c42d0f5109b65f1813080371c6c00d425998f21ef212bcbb309cd094e1b38d0b0ec9094600f800f03d500ee01d8408849f293401b424d849a207a0d5c1ab049e29dc40f424f8d322cfa126c1ab14ed0896284822484830c64252423b8cee230a10ec4750fe1085e046889883cb0c640f242098a723362102c1b704a507c605882ee839308a413741c382160f6456541c18452093c1c941ab835616d40db82cf1a6a311416f41ab9766207c2ac881108ee207c3c18807085a148c106854b0fbe194c08185cb0c120a9453e81d9100206bc5fd8bf703ba20520cbc1d914bd06563f7868b167d01c64388a1100e1063e15e81d0830f290444586c7167d05fe1ee83bc82f30dbc0a68be30b922e94224416d8942141400a83250d26087c1be8b4a82af055c0b0c513052605b20abc1610a32144c0ab87c1147a29ec15a8a5110ee052c0d18adb05be069c08181710b26173415281d90445055e2cf8a3d07261c44342815708fe11f437582cb123a24bc461821902e71edc0ca41618a2628f428c855b02c2254429f849f030e05fc14782c7059236140b9871102f1061e2ad8a5103b2061c10a81db103d061e2ad851302c22544111855b0b3e27e41c98bb90d12230c49d86f109be10ba0bfc55b02c2254429f85130b3e29ec15a8a51053a173c2e8863b0c1e327c10c81731a5605fc4628bb911862d7449d417f8a26167c27985270ab605844a8817f11862d7449d847b08be24ac37881c3193105fe2ad84df08d6237437881c30d7505e622682c482e70e4c6c58a1a82c3156c289859f147a29ec15a851914a2126c0b0885d02f205fc14e84b90b9e174431d8597168613cc10c82cb0296068c507871115b632943e582df1186069c1c5817282ff077c40f41798a26167c51e8a7b056a294414782c70d0a086411184f303b208e435841618a26167c24d8a7b056a294411b81e102c20a3c0b6c2c70cca09bc23d8b4882c30a742e7863b09e6086464f41518aae02320a1c2830273076c10b8a0c826304c436c8b3e826322cc2ab88b4800f001c0a18647026211b42a0896d05be04e45b78c910c9212020a1c007035a06cc28c824d0eba02fc0a18138800f0b740d681b30a322c84126875d000e050e3388c1d062a169c1d5400782722db439b846d186a2c842898a7b05b619c4003851104ae08340d7877a827304e416c81b3035a11b461a8513141e19c451e800710ea144209cc46d0a82191c2548131026630d416f8a93021e1b2c65180270312068c14384808267191c23685410b6a2eac5f08a9302a6043c0d184fb031104c6236854116160f743ab8b61009e043415386a4825330f43dc4127818632b4532411b905e042442240e9910a03a444041139a5a088a074c0e910dd03d62ad892b07b62944221820d09022de40d18877117e32e416f80f508da30d412c818881eb1f2c11c8aca81db040c3e040a18e8e00da003cc350a0a150469580ed021e03bc18c8961080232f400380a116f20622077c4750b6a11e464481fc81db0e4c29840eb863211943b1804d007503a60ca85f081af1ecc3c88799140a1ed2069c04d1ae103261498bb481772ef45f7879280df053403740b98a660b3204bc1b90362283a047ca1517b5023604680970be2141429f808f17562902047c6e7011d02465248036811f024443c808f083e21fc23b8a40811f023c04883f6812f2904277808f011a14fc5fa8bc5012221e4047888307b211dc222887f0c32107c05d408d911a083404b887f012221e420f8d470ca61824382886d14821b6c2338475110607d40db808c812f156423b8888812329042ed809108ea220a048c09108ee21fc1ed84650a82025c44680b90c3202ee32a86e7072d02e622184e1178a111204bc63703b208341cb86590ca617c4314851319362242048c0970122141c61a4097812e223404885f10a82231441686450171024604b888d08d6150404885f116de2c2441680b990ca086c0ee86268123024406486cf0ab2222405c8315172e) (ReplayFast.packedGroup 6 0x16e4cc895b026a261a008c16502c6004402d409387fa08ac04982cb034632da03ecbdf0e9e338a03dc47502de03fc54c407990de1e5c044882e80ef290c39a407580ee02e403a85490eb61b3403c81df049901e605c80770eb61b34106807900f601f4351876d04521b7203bc53f0172032439d86cd00ea1564121874d18762eac38f80770cf5032603a8475017215643a640c7822a15046b640b98aae01d203ecccf191631c203bc07900fa01dc30a40af821200e203acbb301721d7c29f8243015e01e403e845d0e8201d430e844880eb01d43b9863d036902e612180750ee602bc638863d019230ec39240758da6090c05c86b5018e01d433f80af00f201f403b855508ba11943a086150e49031e03b807b0a8214fc36987250ebe03242de868c817301d433f80af00ee01ec1bf85090e4a03242ec811b0dc608ac063845d017225fc369815f0232042c4c640c78cfe01e403e80770e8231bc30f8599018d046e27b86d2819301d433f807900ee165c063cc850da501d636980af00f201f423a84770e821cc41ed80750dc6221c27b4075815e11dc5f08075193e0a4c5a48229039a1a1421d40af818e02bc5d987410da6090c0648725023606a409e411b815e031c5d987410da60324392824300f201dc08d873107b6343c09ecc350cfd046e10680c7015e2ecc3a082430da6150461a80070cfe1eac58486e2819301f403c860b18dd02be03c8077018e0324369811b0dc613dc2ec8597015e19fc642824313de1c92057c6d302361b8c27b85d70c7617ec2dd807700f6118c057875f0d1a31c435a877303fe1c3463a8778815f14fc057411b88aa11ec398811b0cfe05745c3847d059613d410285011a85046e369807900ee090c4f7872502161bfc64240c980ea2cfa063c075167e1d4a057c2431a4502062ac84b3046e08340c381e1027a194c05785570a9207b40408b4f088221840d740af841a152c292852119e50076007801c813f09b40c34021801e008202dc2990cf20b2a020c5f304c900a60808103164a0962010c01f109e012a003c0070a8201040108053015e00a41ee8b7d0f1d00a63b28b0b009a09c425883dd16c2048c0884007800e014c12b4007815e0f745b08123183a00840208541194e1df4014800702fe1a941ac86c916a621dc2a9805a800f02bc020800f016e001a014c7570eca154c18d8c610051016e02d809e815f1bcc029c50d00a600841ee82711536130463081e48133031c088405b802610d2029c02100820f746168b0b0b521d942f2855304e21f740e5809f00a612c426980c880a72a6c5d880c8808b0a7410b40218042016c14b8295052601041ee80450b1e1d92010c05b052e0a541498041004211ac28783b100a60e9c014811105e62ffa010c05b00420a5c14a82930a6e0104235850f0762014c1d3802902220bec5a283750545016e14b829500b6026403f8029013a0c2c0c784ec81330f7402d8295052e02bc01482eb08320a9c185809903a213b2057c099052a0a5c02d80210c960444025875681330a5414980410a1a131c699405b852a0a4c020805a8043010414982950042016e022805387ba143c04c82e7009a34ca022c3dd16a6154c23686a10eca2e0c04f4021852e0a540108029008a33bc0db8a06808b0084590818f008a0a5414b802100522fec14982d90b66014c2a9805b02fe13b202dc3dd0a82044452184070dde0972029c295052601041ee8541186a2cd45218d58808b00845fd8297052614dc020850d0d1202742648349008a0b64521811a808b1434344854105b603945b24021816a0084022850d0d122fe43764045831e0a54020804b008a13b2025c55303de3182022c0b70eae001e1ee851b16c2001c5c04021816e02d40108bfb052e33bc50f84650fae27fc0578110808301040a782970a12011461a811080830114284804f009a011c3d68041183a11ac1e983b280832ecc022814f009e013428485371732011c1328041001e0f740258053067a139a029c41906d604940a9404b841a053c1498045009e013408782af0c6e1eb4020801503020f343348192808b011426d8764808b016c673805b008a012c3b2404587ba016c173814f055a18dc157821f19de142411282650eca003c149820d07ba0c6c022818108320494153872f00a50abe28489ee855b142461a42a3852e0a4c0e7421f87ba27cc0e8405b829e0a5414b850900b6318401482a3030a063c28984e880b7053c29b805b043d0a8e185876480b7213c02d421f829e0a54202814f052a0a5c04e81ee83070a740c3414f831e09c4250814e83032344435889d11aa1eac3cf414f8782139a063c123018e0d746a940c7804a053c19583290a82048c6a9846b018e0fa414b84d0829f14fc0088123084635b208dc9a704c103fe00280b7016a02b426f80fe800b11ec0a782a3043e137c28d827d193e332415a80b312ae138c29f820d055e154c26482df092e0be45b28181186a27e40c1803708620ab4002811b14a229cc2cf855b05810abe0a782a3043e137c28d847b04fa327c66482b509c6083461682af13f200dc156805514a229cc10a859f0ab61274160cb2903550abe10f80f6854712fc0a782af002607a4026876508f6138c0ec853f041a137c64182090a760a3c14982c114a20a742e48ba5058a0b0c41288450546))) (q (ReplayFast.packedGroup 6 0x602046c2b101d502065de879280ef0624491818c809719241404011802200b4106804b19d606dc5f080c908f22ea456d808d0751012e0088077010202b400f800f009620fa056c011015a06b40d9815a815b020403b8011041a00b432582df17521c4423f81a3168a06bc3f38cb104aa0892046c46f0c92308439f809517d2073a03bc1970ca6172c1068011011a1f6c03b408d88da1504106802d000e17bc2408b79035e068c12d81888023163400840778ab212ec0c38bdf0261004616b801108f201dc040c5590aae29ac040885080ef004423f80d708f208341cb86530c1201dc31b8bfb048101de008847f01ae08340ec83970ca6172c2a48c0b17a2007614785570089004628c8011005a2e3400e808d141e2b6c0f882df090201dc06f80d9000e0cf40bf8bc70b6632944bd836a811b21d44af870118c100760088519005a2e3410683a9003a283c05680af197a035c39583970ca6155c046822703ea077469840af841a0ea40088b8d08ee30742ab808d032e194c0fa85cb17c631a2056c02d012e2de460e81970ca602bc11e401d805a02b466682df003a06ec07c8477031500460a2802d0452286c0e5801102c6008c13e822e8397051411486a9143505160a28a3d08fe2b6c16f802d18362e3c06c81cb02fd051601682d704460512115cc1b0a35089e3e1808d0d86242203bc07705bd088e28c8a3d0919058623c8ada80f7058459981cb0445016663c816e805b00b4113820d08f611d40cb86530b9601641158c7880b311d41218196805b097423e807b0a9200b456d805905bd00b60168a1100f6097423e815b8a9211ca016c25d14e2095c1138d0304ba083403d83a9005a07b42318c2112ae036c5ca81d7031a056c02786b30cc1046e08d8ada84570404115425788c611f412c826d041a095a136c50919a632da12bc25700f60ea212ec4630ac1096612b807b0366083416f828b0751095e231847d08f611d41bc8507181e145c3f980bf142202541d7422788f607be1148c9f05262d240f782271811090612087be849f035c31a83970487194c3df8609048315244bc86f1185e29020f3c52303cd01ee23a8241015e09042a4807b0486076423a8559148200e415c82a519be1af2057c559015e290209ec54901f604f2121c53f178200da120c4c5049d08f62e5822b8ab2027a051c547014507961ed816482a3054424f8293147a14fc07d81e50d5d08965bc8b02840b0f8460941e79482297c634418b832e194c304855716f207d4390809682a3079c3bb40fb89ae2d2426f85490316081407d80d70fd21a0a07dc2250a16127c0a8820d032e194c2e5822b17be076426482fd040a03ec0c58609047a155c4238842847b15240ed8557049908ae10282250a1614fc5d58c68844b05440cb86530b960834112803703b22f7c402422582a208340cb86530b9600dc0ec8bdf0316137c3048557114a22ac5708438840b062c0a881970ca6172c1068225006e076410242258316137c0a88549043e0894341842903b603c441a422582a2062c10f82250456155c40081db01e2210a115c549044a062c37842258a16127c10f81d909920c8c17e84df0e9605440cb86530c120834361849f0a7e0fd45c583d50ce6289a10fc18b02a208340cb86530b9608165ef82a50aae27aa0c5c151093e02840c581970ca6172c0ec820d054a2f7c2ab81030f35062e236818b093e02840f38151041a065c32985cb03b22f7c662841d093e14fc1068bad040a14ea0c5c51302a208340cb86530b96127c05081d903161d6418f8d76831705440cb86530b96127c05081d9031611b41068b63047a08120c5c1970ca6172c0a8849f014208340ec875908da285c0c542058a720a3c150840683ff0a4c11481ee83f309ec63584c883df28045a441e583d21a5c01b41cb839621da0cbc5590aae08340cb8397169e2f2422080070872214407f80811279065e0cb8557041a11dc291854b01ae23f467d847908ca1e2428b83a9109e2caa0cbc557041a079423b81970e59079610684770a46152c28a80d683a3286c23d8393183611fc0b18749002103ce29f80f280eb01d45df41cd8262156453941658baa2e940a6830718f5046e4af86de802f076c00b411982ca04645d9893a823310e408d8883041a03241148293125a24dc08c880b01fe10fc49881df0cb1046e0e68883041a046c457852308ee244c21685451016297c3dd81db03f2212a08dc11b039b1564496411b823622ba0cbc42d072d046e291888308ee244c0d7842d032d0246048811b006e128c1c1866682cb155c0b241cb8fce058a0bfc2d10c6d05960bf8bb301fa059445841b585261a120b2c0c9119503f65d9816511a203f414884770396240410681b4839708343a1824108ca24cc4b68055190e203207ecbb31195024e04980fc831f2eac465417f82ca2ecc2fe818f02fd06d639c8914831f155c29f8743109a203410681811162334434385d11272183c28b855b125e11e423b865b122a06e434f872b120106063ed8b0882ff155c426880d041a24cc2f18219193e22c41488687190e24e4289805482cb2ecc2ab888482bf2bdc08a415d8be2077c4a7414f92721f2445e8d41125104f652584e6826b0d4c3f0411b8c9e00da08ccd850901032623c8c9f04520a4c59684f503e20a7a05cc475127d) (q (ReplayFast.packedGroup 6 0x2f346cd84d7137d00ce00782e500c600cc103806e806700c41a384cb001e00cc2b385e9179a0104037c4d7137500ce1a3800f00ce050401989a5027604144c7406385ca00c41a384cb0422033403385670bd22f341748337081a15bc1e5804109ae270c4ce808500c30694507405b868e132c007897713aa279c1b18031042203344f2806705ca159c2f48bcd09ae271c020c1bf015100f629f853d06be13b2019c00f019a030c4c0401f803e25bc01e8962800301043d3835f00c214fc2a087e7000232c408e812b00b5000629f854101de14f429f800109ce132c3d3834700c6264c4c38033001e263c15480491315018e29e853f09ce257c007806305be039c0ce8a0e80c704ec4cf40618a7e25c43f3897700c22574031895b020e102c2bc40638a7e150407740618a7e1504206810701de256a000c20d0002275c020c051001e14fc2a0854f03da16cc62d832d07420102000c00f0a7e14f42a085b3041a27344b5803309da139c1af8347099627644ee80610002082c603855d0ace0ee42f48bcd13b61e2c4fa840b1396106c1e38cf480c315442a78061027609da024c20b04d607ec603401f806600c44d8400f8092003c041801f00fe19d46664061809a2a02024c5510a7a15042a7820d00c2012408a82d9011a09da024c061041a012429e854105b201d2030c5510a82018c030803f0bfd018603180810092023c4b189a100de0182047c0630a7a14fc00287cf0a7a14fc27385330236135c5e840818aa2150416983e680c7018c2a081150a7a0204046c2b11429020602485510a7a15044ad8bdd186e2662031c0630a820454024853d010205bc4d58137133102062a88541022a125409681a502a501d63c089dc80df26842a88541026e01bc4c481a10242057a030c06f026e01844c44049810214cc02c82ab05b201d409280530996102c29f853d011a13b41a3808f009202440a089a0812302440a089a2812306fc103806d014e032c19c89a8809326ac4e389df136e032c1398048811f14fc4af8adb03d90236029853f0a7a3632040c075082e01d4092853f0a7a09e4276808101c22dd40078c4e810301d40918125081615442a08977020e256c08a8661107e054c1b5407580b214cc159406f8a7e150409b812f130e03bc4cd405989ae014a02bc0050f9d014e29e87d8809306fc1038bf3188500de3e78988801300245b682bd00131bdc106886b00121e7c01b804911921bcc29f870b11a2070c584889c80931bcc38580530942012444e843910d600243cf820d11a2053402b874703b22f7c2e485d10ab605942cb88d507b60e7c3d440578092227401b883900121e7c435820d087223040ca8cd1181a005a029c86b0092227401b8839041a10e446d86870fdd01262a08037001210e42ad86f311aa30ec282829a806f002437d865d11aa00dc44e847501260116111822a806f197446a80090f3e21ac106803711b61bcc23a87d717ee234423288c102f2042c46440378cba23541bf88c900121e7c435820d0de611d403788d0801310e46ca80090fd21bca004c8db00122274234886b041a10e437987d7032a1a1c41c4009836e11a41148c9f10ee2f840ac81c10012063408b801302663174276402d85be006e51e801b08ea06dc0dc8c1b033d006e5d9800d03de11ec00d800502ae08aa00dc1ef001a28f40da81d0801b144c006401181da061a006cbb309ce2ecc275801101ce036407281b301be0304058800d0a0a006c11b8bc30082195c1328c830efe07a4271884f094214fc00280ff1ada120402f858300b228545638ab115722a8c5058ac9156e0ed402b8273033228d403a401b89c6083400880d9036602c4006884f000a03fc0ff84810b06023c59c8079025234845394011909e145c0cf400d909e06e432d4005801a006c002801101f62ea428d400d88ee0032002c0050022003424787d680370014008800d109e1452006c005002200341498b2d02a21f4a006c011005a006c00680fb003900360088005001a083402980ae8037003400880050fae00b442785170036014c23f847080370044289800d006e33740ec81970ca6172c106802d0a9212045e8828f0306156c022400d8022001429f802d0a92299c00680fb09022de45ec80b519920b7c1008425049610f41bb8714801b00442a480ff1a0e11fc00880ff000a143429f800d056a31842638220801b32343478208800b0044016808113f20014024847701fe083400684110119003600680d3003502362a480aa809300440408049027a004424f802d010227e4002804900361524127809109d5006e28580a108d60f0c18f801a80930014008808113f2285c024857b001901265de81d9000a0044040850b0a7e00b413181eb064601245148467015a0014008808113f200b410f801d99921202002c01101021524289820d032e194c28b84250b96076450b8cc3000a007452e40058022144c2a4884f08ee00142754081802203ac01b81d90a92083423b80fb016e020406b895717c20232040c0ad01d611dc01680110a7e00dc05b8263068a020205bc01101d611dc07d80ad006e00b405b851b02da02ea05bc46508ee02dc13f8bbd142e297429c89e90f9903ae0168011006e02b457e8bbd0f2609440ec820d03ce035c00287fa815f004401b81d91956079a056c0110a7e) (ReplayFast.packedGroup 6 0x17c404a87c90386243a04ac59f012a27e416784750136029c116823502aa0872053c475036e026c05881fd0143036c16f409581360b3c23a805b0a22066c356407788d211d402d8077012a144204dc0c90b3d02461ef801880930a4c024408f8d12317401c4085803a13b2041c5ab00c100d601a8018806f043c6c0401b85fe0022000c00100361f142378037010631b40db819b08f201da00dca3f127e006c23b8920803728fc05c801907b6020c45c888f041a170a000c01b0f8a28fc000893e8037083444781030036215c4778951111e00cc45c8be30b9e16ec00b88168037223c081816b041a021445c801b022502164a8888f0ec22f8c2e4855b174a24fc05c84770a2a33a201bcc6d090602e2000c2cf00b6120c05c895110ae0834234888f006e00044a7839311721a1c40b403790ae223c1068511045222e440b879d19a20a0c2e785bb006e0922041c0c918d90206002891080cb0194004407f83c20a9203dc2eb04e901d60c9836b001101be23a801880030004607406d80020a6a02fc00100bd01a60008a7480cf00042ce406380022dba030c001144d016e0008baa80b300043be40538002074a028c00116f90126000853a80770004629401d97f600741e3831508d630745d98049080203e4648803b0fb6047c028403b88d600ec028c1ed090200145bc81a50f9e27f2024c46b149a300c5fd8c1d03d6285c14a81c514b900765fd8c910039010e0008a08803b0c54235840900022a5c17b8315183a007426f84cf09aa07242bf81ed03ae06441b58c2314a901060008554807f220408187b8807b00044f9853a806b0004691403188c2006200fc001118900665d98005003200d4499888503be203200cc1191276000400f80190ab624bc0db8bab02f600c4473803512660c0400f893b077e0fcc01bc0870d5900d649d8001006a14340c7801e806b04641a38033127600c400f8adf0fd21ab401a8d6501ba08d201ac84d116224e410d8031003e239c08c83bf08f208d405980db04622c9c141880c806700040c04031803e27e41cd8118803f2ecc002801e805f00045ac402b909e2e9c25083dd08d616ac257401f803e00643a1811903e20d1c04d401f803e22c400c87bd110a24bc49d80fd0b0a203200fc019052621dc5e186c9179e113454d807a803324ec000884d110a04640c088b105222214106880d00ca050a007c21b1519000e07980028003000429f854f001e010c0f68c5b038e2e12007c019001e041c2058101000a14f42a08a1502de000401f8c58801f0014000800f0a7e14f42a789b70f9e00fc1324019800215442a081e30a9e003c00c8265000a14fc29e8036803300fc000c0590002003c29f853d00a6132c0188019003e25a44e489bb0c5e27d45e685670736003c29f85411886019c4d7802b005e1f9c08b898e803f0064018805309960164000800f0a7e153c00f81ed046e2cd40de80350c5e00cc4e2826b0b8207da019c00f0c5e153c29f81ed166a06f400982370fce132c2a08033007a019c01781171316097c26a8994807b159c2b68bcd0b8e07dc1428269137100d6018854f001e14fc00f81ed166a06f4130853d0032014c2658059000225d44b281f70b5a13b426a85e1068e010200cc03100a60164000800f0a7e14f42a7801903da098401a803d12ea25944b384ed068e132c0be85ad0bc21354020403d8a7e150410580ef131604ec4e34035801e016400c896913aa003c29f8541027603bc4c74031801e00c40e38c5b009a00d44b4898f0276275201ac0350062071c62d8051005614fc0f6823717e2014c02c80010a7a00f410589c512fa26fc624838d041e13544e0403d800200c45f881c718b60144015853f03da08dc029853d009100d60188bf10002071c62d8051009a00ac29f81ed046e014c02c853d006a00f4024c97512b225bc624838d041e13544b8403d8a9e15441d9853f0a7a150401e898513c6265c0ea8347024e001409a403d899600f44df825f09aa278201ec4cb01a2159c2b485e90ae2099c62484d5130500d600789d312d226044e7803501a100c6007801f135e01644dd8969000218bc29e8053099614fc276834700d9007e29e80590032014c2658001001e14fc2a7803d006225d44b28d9b0b5a13b400f84d50bc20d1c132804192e20ba41338a8a8063014c29e8059003200f42658001001e14fc2a7862f00622714276801f09aa0d1c13289c11886159c2f4866304ce270c1ce89be8063014c02c8019007a00c42658d9b179a159c0198c06807b132c02c800112c626b402089b4803300f400c8963041626b200cc211003100f60078969135e081c4dd401f80a6132c29f853d09da0d1c01e8059001e093400f89af0aae1f3a00fc4cb003e258c4d6804184be13544d9403d80b200040078975138a274c4da862f041601a46cd40338a7e14f41cd401f8a7e14f402b400180a6132c000800f0f4e0d1c01989af12c60d8c00f84d7009226b2019c053001e00cc4b4803d0406135c4b2403d80661e9c1b1896f00a600f44b8800f12d2016c1a384cb09ae25946cd85ad0bc20ba43c58973081a15bc042895d07960182019c7a7068e00f402984cb001e00c401989d1042203340338567179a366c26b89c080671e9c1b1803100a600f43d3805b068e132c0078033139e084406680670ace)))) (q (q (ReplayFast.packedGroup 6 0x965e18add0a2a0732005c091013212842d58007004e00940ac81451802002a00ec03100c500564f880448027085c0008123023604b2007c02f00ad001e00e800709c6137409f8253001e287c58582bb079a0d0403a400f800e007427184dd07ba0c4c25e8341007a2db2003c01d000e0f740078013002a00ac00e801519de013c0868ceb013900ae18f8313063203a406a84eb0092127c02c857f0ffa07ac08b80c3024e03340ed8b00802b2c2c007801d07ba00542a98961080e031c24f84ea802b0f74003801d001e010c264849f0eca2c2c50f800f003a044407f84aa8027007400383dd00860612007c01d07ba0c9401b87ad003a03fc00e8015000e0f74009800f094200ac0c2850500d227a434d809880271eb400980070201003e00e832500a2013451d87ad000e04ec0238013046601141e680d501de04940e68089001d014600380450f5a00741928015041a0f743b48407079a154c04c815f09d6127c62f84c901de1ccc1c382a703f20172011c55b023d00765d980a90046004c1ee801d000e11ac23680a500a2014c04c8465193e056c03940a9800e07b4054801d08da119400384510203327c1148133183208ba054c01d08d6001c23680a909ca227c16f4073824a04ec02b8072815300742368465027600742328101000202a40f081288203001c09240a9803a11ac003846d013211940928073800202a443b820d01ae04c40d4810300e62e7c03f40a9829a29fc03c80890152038200ecbb302021d5c087810d000e04dc1068141003a2c2c18582fd023a12bc51541418b8a0002080c007026e00043ab8101041a013c50f8129024a07344f881e100fe01142e785130c5a326c02a411d80022b7408e855f022d04de0038032825b12e4022411b819606ac08d8001045202dc0a185cf0c5a1c1c090c51300a9046e08d8229016d046e06581db018203940a185cf0b7617ec006811b01b615dc044824704322f5c1b6839109121214542411b852214140608c3500820554670808081c7045c09484e701c6025c1a640f197ee04a2077c0ed01ca02c40758151017503663ed80c58526050205fc0f9015f156c07e40a189ce143461d87d700de03c402a8477091e046c0358751008a213c0b6406b80b601bc167811901be03bc09b806b038602ea039cbb700e605da02dc2cf00b5024e0628a1a8117036405c8aef015d01ce03980b88037059c00d83fa80e7022405d405f975202fa01fcbb300be00fc046406b84460b7c04981f280bf06dc0808c5901420b3c0db82df1a6a0a3201fc03f020233bc045403f82422ecc0808cef08ca01ac0dc81b705b206c401f816309ea1024389826f059601cc29a853900be1c8c159827f017e344443a8513024d01ae0808465081212540358d69025904865d981010ec60004090837f008a126c534814f00b61c4c048801d19de00fc0818ac501bd0486080871307c629a46778465024212542bc83650259048600e81010ec61194020800d0a2102f628d80bd07fd00a6048802881d30c6454840d381220264201405b80b601bc094405b81d203ac02d80d70156045c0a6812902421194069817d0a2a17c20bec11706de2a8430d863b19fe01540bdc09702db058416f412180b6035c0a680eb00761f5c2f880010936048400385a101e5048607580d302420f6425a416b868e0f12004c351001105a61ab800882cf10dc0044163885600220afc44307010576221816882b7110c0b3401988b600620acc37b0031055e23e801882ab118c00c409988be0062015c5050055013e0278098826708a40994139841a04e20a9c20d05a9012e167804a82a30834343406d844601b20a7c2cf0cbd05161898204828708346684141951e1a12036c51300d9016e02d80e9805e04a202dc12900b600040758141008a11d400c822300aa1c24182863d01a6187400380e880b7016c02a8a570446061a02dc50d02520504265847500b608aa0a0c1170125012624f8048827b11ec00c4005800a241a000c005000100fe002803e80230014008413b800a2e4203cc00500f104de00282b6826b001411f4029800a00a2074c00501d104ae002815681eb001407a4129800a294202ac00500a9049e00286e4824b001410a4123800a2cda090c0050d89035600280d4823f001411c411d800a2b3a08dc005165d0466002870e822f001436a4113800a1a02085c0050ea9041e0028726820b001447f40fd800a24aa07dc005115903e6002891c81e7001444040ef800a2382076c005107903ae002886e81cf001447240e5800a23ca070c00511d5037e00287a081bb00143e040db800a1f2a06cc0050f19035e002886681a7001443d40d1800a204a066c0050d39032e002885c8193001442940c3800a1ada060c005129102ee00288a08173001441940b7800a22fa05ac005114d02ce00287e4816300143fc40af800a2122056c005105d02ae0028796814f00143f0409b800a1ee204ac0050f5d01162cf80050be202543e48475008a083408182a50b922e9423b80c9029d011600285f1008a183442d4045800a011445e80a70fae1194106809a808b001423a80950be220740ed804510b502a610687aa814f001440e820d02ba029c4a380050152032445e40a9800a11d404a85f1057e2f7c2e48477174a053a053c4830b3d026e00284750032) (q (ReplayFast.packedGroup 5 0x188c2e58005001704a40148be2800b001c001848301e9000e00180c108ee000c07280c100de009410b829101fa0f6c00280cb0016036c044814d167600fc0ba80450a2616440b284e68017000c060803f000603f400280cb018201bc072802500161fa4022821b02e5002e00180fd000a032c060806f07b6009410b829101ca0004106812300fe01f42e980450a5a0482002c00301ca03040378217004a00fc16780a1026a036c28981790089000e001804500160014006850d002230ec05080170232025c035401781420b3c01f806f004a005c10681c303e2044c3ca4017812a08340bc4011801600343eb802500060114070801100aa127400b8039003603e409e83d91215006e3eb849d002e00e4286800505220f5c2a380a30c4a172431c8709042600d469f80dc802f001c344809901f2168406e401181c2002c00687d70a1a009400282910006011424f82130022001c34480990d2603e406e836f07b6053437a844b0432186441585cd168d0046005800d01c2009400282bf0072084c084809f0ba2137c307801a801b0094005800500060114000815301a20094037803f059e139c0588785019a025c0bc816105c1002e1068003008a0094005818701920544068400b804a0114037803f0016086c00680eb002202ac30085950c762d72008c045001a009410d806f057e11a40db804b014e0a0c008863f0b7e09140438026802301bc022800d01d61b04012400d804a086c01f806f057e2f8c2e7863b16ba03ba005c03f00de009405680ed17c60dbc2e785c90c762e9427885270889000e10680030016144c050400b8006001465d803b00420034012800b01f20b7c56d8d2102ae023c1ed80dd00222b2a005c03b00420034143828b05bd001602d8186800700940158291005a032400180010b5e0482001c02b005a042c2508505002e00d4001800b0122026404140038192038406e8089000a000a00bc02b005a0324012801701f203441488283027203fc0324017805600b428280e1004a0a441ed801701ba30d439c8038802f03240b285b7002e0342016c025057e01bc01f8be30b9e17242e885bb0aca2e942cb851309ce1fa423b802d011618043c2809b0506076c28f8b4d07120922016c0df03ca039a015c187197600fc03780250fd202ac03c8003029a001c0ba80f30b220f6c5744003894214142bb8002804b00940198025016e02ec06b80b90166083414181db0ab604c4037803f08ee0a9407d85cf0b920f6c2dd8565174a111412483890a3d009e0c48c3302b90096012802715ba00ac0bd80a0805700940e68027804e00b4144812b0a35009e062806d0141) (ReplayFast.packedGroup 4 0x1bc4002c003000a11e4005801f000e003600f89f900ce33ac03b805e8017000c0468bf7000600bc037820d081600240458001001e139c03f85130b9e1c6402240098006119c020806d0a16139a003c06707250016003840b000a06dc046811516d62b24004866f141500260048169158601ec55f4007836e000c1e381a700de001404681151592002c00380808017120c10683851a421a7c38186070c220db41da8ba50b0e16642e98667173a051c0a48001019e01fc0b586030b1615c465784f902ed001e002808d00060f1c08a8ac9020e29c428e8ab6800b102c106800302de16c4210806f191e041c0d381b7011a025469e852b016a052c01780928007000c2ad8135000a001c01282171a420202003c007026a009400382170522001404080fd0006338409e40078ab6000a002c003000e02bc0018483025200140018023004a001410680070006120c63f8be3027603d42e881a901320244069859716a6281c0b880610296238c00c40058006120c11d8c3508da000c21380070906009400280f50122002c06984010b9e0bf42fd800d079a03541ca80870f0e2b9c245812f00e2296a006c0250006120c00380f50016173c316809108da100417e81290ab60a4410683190002004c01d8d090089002e106800a800b08340018483004a))) (q (ReplayFast.packedGroup 2 0x73400f89f900ce049400a80008017002c095822901ed002e3788005039a02fc09e8109041a2f8c2e8860f15b2070c06e4005800a1bc4001800b0a16102c002820d1a42073439c8041051e36141ff803080170834002800b1a420734084820d00021a7c30885d300fe102c0018125025600745e180bc8017) (q (ReplayFast.packedGroup 1 0x214000c001000603c40714001800211dc0038001001201bc002820d01f604140e1809a800f000c000801f000e06dc025800c80030834001800b01b2) (ReplayFast.packedGroup 0 0x5d980050002299c00140058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20794 : (runProg 6 (evenMask 217) (s20794,get4 s20794 0) p20794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h90 h91 h94 h96 h108 h111 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u32 := (R u96 Z1606 96)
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
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s20794 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5154 u84 84) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z6739 u95 95),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2183 u108 108),Z3689⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5388 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z6920,Z1182,Z1182⟩,(R u111 (R Z2449 u103 103) 111),Z4116⟩,⟨⟨Z440,Z5766,Z440,Z440⟩,⟨Z1724,Z7507,Z1724,Z1724⟩,(R u119 Z2761 119),Z4531⟩,⟨⟨Z691,Z6058,Z691,Z691⟩,Z1922,Z3388,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5194 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z6793,Z1049,Z1049⟩,(R u12 Z2246 12),Z3756⟩,⟨⟨Z296,Z5540,Z296,Z296⟩,⟨(R Z1312 u58 58),Z7046,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u121 Z2538 121),Z4207⟩,⟨⟨(R u91 Z531 91),Z5805,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1756,Z7613,Z1756,Z1756⟩,(R u57 Z2939 57),(R Z4580 u120 120)⟩,⟨⟨(R u71 Z742 71),Z6294,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1963,Z3495,Z5010⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5270,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6835 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u12 Z2262 12),Z3823⟩,⟨⟨Z334,Z5661,Z334,Z334⟩,⟨Z1461,Z7153,Z1461,Z1461⟩,Z2596,(R Z4276 u90 90)⟩,⟨⟨(R u12 Z564 12),(R Z5844 u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1814 u103 103),(R Z7799 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u126 (R u121 Z2997 121) 126),Z4643⟩,⟨⟨(R u1 Z817 1),Z6422,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2044,Z3545,Z5040⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5330 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),Z6886,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2382 126),Z3868⟩,⟨⟨(R u71 Z366 71),Z5715,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z7273,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u116 Z2700 116),Z4414⟩,⟨⟨Z646,Z5970,Z646,Z646⟩,(R u116 Z1854 116),Z3326,Z4688⟩,⟨⟨Z882,Z6602,Z882,Z882⟩,(R u121 Z2117 121),Z3613,(R (R Z5086 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5163 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z975,Z6743,Z975,Z975⟩,(R Z2188 u108 108),Z3708⟩,⟨⟨Z267,(R (R Z5400 u90 90) u120 120),Z267,Z267⟩,⟨(R u96 Z1210 96),Z6961,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u64 Z2474 64),(R Z4142 u84 84)⟩,⟨⟨(R u12 Z456 12),(R Z5776 u120 120),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1735,(R Z7548 u108 108),Z1735,Z1735⟩,(R u126 Z2807 126),(R Z4544 u120 120)⟩,⟨⟨(R Z702 u94 94),Z6114,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1928,Z3441,Z4927⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5200 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,Z6799,Z1056,Z1056⟩,Z2250,Z3776⟩,⟨⟨(R u7 Z316 7),Z5552,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1375 91),Z7083,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u121 Z2547 121),Z4227⟩,⟨⟨(R u12 Z547 12),Z5812,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1761,(R Z7639 u108 108),Z1761,Z1761⟩,(R u57 Z2946 57),Z4594⟩,⟨⟨(R u12 Z771 12),Z6322,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1971,Z3503,Z5015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5283,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6856,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3835⟩,⟨⟨(R u7 Z338 7),Z5670,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z7163 u108 108),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,Z2611,(R Z4291 u90 90)⟩,⟨⟨(R u12 Z572 12),(R Z5850 u120 120),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1819,(R Z7823 u108 108),Z1819,Z1819⟩,Z3071,Z4659⟩,⟨⟨(R u65 Z845 65),Z6450,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2071,Z3563,Z5052⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5360 u90 90) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z6890,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2390 126),(R Z4058 u90 90)⟩,⟨⟨(R u71 Z370 71),(R Z5735 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1672 1),Z7308,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 (R Z2716 u84 84) 116),Z4478⟩,⟨⟨Z651,Z5986,Z651,Z651⟩,(R u116 Z1863 116),Z3352,Z4703⟩,⟨⟨Z909,(R Z6674 u108 108),Z909,Z909⟩,(R u121 Z2125 121),Z3642,(R Z5128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5175 u84 84) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z6756,Z982,Z982⟩,(R u111 Z2226 111),Z3715⟩,⟨⟨Z286,(R (R Z5409 u90 90) u120 120),Z286,Z286⟩,⟨(R u57 Z1242 57),(R Z6988 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u111 Z2489 111),(R Z4167 u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5786 u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1744,(R Z7584 u108 108),Z1744,Z1744⟩,(R Z2821 u120 120),Z4554⟩,⟨⟨(R u7 Z710 7),Z6130,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1948 u46 46) u54 54),Z3451,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5232 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1073,Z6808,Z1073,Z1073⟩,Z2254,Z3783⟩,⟨⟨(R u71 Z320 71),Z5564,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z7103 u108 108),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,Z2556,(R Z4243 u120 120)⟩,⟨⟨(R u12 Z553 12),(R Z5825 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1773,(R Z7723 u108 108),Z1773,Z1773⟩,(R u121 Z2952 121),Z4615⟩,⟨⟨(R u96 Z794 96),Z6370,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1975,Z3517,Z5021⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5295 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z6863,Z1108,Z1108⟩,(R u111 Z2325 111),Z3858⟩,⟨⟨(R u7 Z342 7),Z5685,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1574 u27 27) u32 32),Z7217,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u116 Z2642 116),(R Z4306 u90 90)⟩,⟨⟨Z621,(R Z5860 u120 120),Z621,Z621⟩,Z1825,(R u126 Z3205 126),Z4666⟩,⟨⟨(R u65 Z853 65),Z6506,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2080 u103 103) u120 120),Z3569,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5373 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z6894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2396,Z4084⟩,⟨⟨(R u65 Z418 65),Z5745,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),Z7413,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4499⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6002,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1893,Z3373,Z4714⟩,⟨⟨(R Z915 u90 90),Z6725,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2136,Z3649,(R Z5136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5185 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z6779,Z1023,Z1023⟩,(R (R Z2239 u108 108) u123 123),Z3737⟩,⟨⟨Z292,(R (R Z5415 u90 90) u120 120),Z292,Z292⟩,⟨(R u121 Z1279 121),(R Z7012 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2509 57),(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R Z491 u90 90),Z5798,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1752,Z7591,Z1752,Z1752⟩,(R u127 (R u119 Z2869 119) 127),Z4571⟩,⟨⟨(R u7 Z722 7),(R Z6154 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1953,Z3458,Z4970⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5256,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z6825 u108 108),Z1077,Z1077⟩,(R u12 Z2258 12),Z3805⟩,⟨⟨(R u71 Z327 71),Z5575,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u12 Z1410 12),(R (R Z7141 u95 95) u108 108),(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R (R Z2585 u54 54) u58 58),(R Z4267 u90 90)⟩,⟨⟨(R u12 Z559 12),Z5833,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1790,(R Z7750 u108 108),Z1790,Z1790⟩,(R u121 Z2963 121),Z4635⟩,⟨⟨(R u96 Z804 96),Z6402,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u7 Z1990 7),Z3530,Z5027⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5305,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z6870 u108 108),Z1118,Z1118⟩,Z2339,Z3862⟩,⟨⟨(R u71 Z362 71),Z5700,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1649 96),Z7265,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 Z2649 116),Z4396⟩,⟨⟨Z631,Z5954,Z631,Z631⟩,Z1833,(R u64 (R u62 Z3276 62) 64),Z4679⟩,⟨⟨Z864,Z6542,Z864,Z864⟩,(R u57 Z2089 57),Z3595,(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5379 u90 90) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z6909,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R u127 (R u111 Z2437 111) 127),(R Z4110 u120 120)⟩,⟨⟨(R u65 Z427 65),Z5756,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1704 65),Z7490,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u119 Z2749 119),Z4506⟩,⟨⟨Z679,Z6030,Z679,Z679⟩,Z1905,Z3382,(R Z4723 u120 120)⟩,⟨⟨(R Z941 u27 27),Z6732,(R Z941 u27 27),(R Z941 u27 27)⟩,(R (R Z2161 u46 46) u58 58),Z3671,(R Z5146 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5155 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z6740,Z971,Z971⟩,(R Z2185 u108 108),Z3690⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5394 u90 90) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,Z6926,Z1195,Z1195⟩,Z2454,(R Z4123 u84 84)⟩,⟨⟨(R u12 Z452 12),Z5768,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1726,(R Z7508 u108 108),Z1726,Z1726⟩,(R Z2770 u125 125),Z4535⟩,⟨⟨Z693,Z6074,Z693,Z693⟩,(R Z1923 u103 103),Z3390,(R (R Z4918 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5197 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,Z6794,Z1051,Z1051⟩,Z2247,Z3759⟩,⟨⟨Z297,Z5542,Z297,Z297⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7049 u108 108),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u121 Z2541 121),Z4211⟩,⟨⟨(R u91 Z535 91),(R Z5808 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1757,(R Z7614 u108 108),Z1757,Z1757⟩,(R u57 Z2940 57),Z4582⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z6298,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,Z1966,Z3498,Z5012⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5274 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1099 u54 54),Z6841,(R Z1099 u54 54),(R Z1099 u54 54)⟩,Z2295,Z3829⟩,⟨⟨(R u7 Z335 7),Z5663,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7154 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u116 Z2598 116),(R Z4283 u90 90)⟩,⟨⟨(R u12 Z565 12),Z5845,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R Z1816 u103 103),(R Z7804 u108 108),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u57 Z3020 57),Z4644⟩,⟨⟨(R u1 Z823 1),Z6426,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2047,Z3546,(R Z5044 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5332 u90 90),Z141,Z141⟩,⟨(R Z1127 u94 94),Z6887,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2384 126),Z3875⟩,⟨⟨(R u71 Z367 71),(R Z5722 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1659,(R Z7274 u108 108),Z1659,Z1659⟩,(R u116 Z2706 116),Z4415⟩,⟨⟨Z647,Z5974,Z647,Z647⟩,(R u116 Z1856 116),Z3328,Z4695⟩,⟨⟨Z887,Z6610,Z887,Z887⟩,(R u121 Z2119 121),Z3620,(R (R Z5112 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5169 u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z6744 u108 108),Z976,Z976⟩,Z2189,Z3710⟩,⟨⟨Z268,(R Z5401 u90 90),Z268,Z268⟩,⟨(R u96 Z1222 96),Z6976,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R (R Z2476 u46 46) u47 47),(R Z4144 u84 84)⟩,⟨⟨Z459,Z5777,Z459,Z459⟩,⟨Z1740,(R Z7557 u108 108),Z1740,Z1740⟩,(R u126 Z2815 126),Z4546⟩,⟨⟨(R Z703 u94 94),Z6118,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1931,Z3443,Z4931⟩⟩,⟨⟨⟨Z35,(R Z5201 u90 90),Z35,Z35⟩,⟨Z1058,(R Z6802 u108 108),Z1058,Z1058⟩,(R u12 Z2251 12),Z3778⟩,⟨⟨(R u7 Z317 7),(R Z5556 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z7084,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,(R u121 Z2548 121),Z4231⟩,⟨⟨(R u12 Z548 12),(R Z5814 u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1762,(R Z7663 u108 108),Z1762,Z1762⟩,(R u57 Z2947 57),(R Z4610 u120 120)⟩,⟨⟨(R Z782 u32 32),(R Z6334 u108 108),(R Z782 u32 32),(R Z782 u32 32)⟩,Z1972,Z3505,Z5017⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5289 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z6857,Z1103,Z1103⟩,(R (R Z2320 u46 46) u61 61),Z3837⟩,⟨⟨(R u7 Z339 7),Z5673,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z7188,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,Z2613,(R Z4299 u90 90)⟩,⟨⟨Z599,Z5855,Z599,Z599⟩,Z1820,(R (R Z3095 u52 52) u58 58),(R Z4662 u120 120)⟩,⟨⟨(R u65 Z847 65),Z6454,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2074,Z3564,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5361 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),Z6891,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2391 126),(R Z4060 u90 90)⟩,⟨⟨Z387,Z5736,Z387,Z387⟩,⟨(R u65 Z1689 65),Z7322,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4486⟩,⟨⟨Z652,Z5990,Z652,Z652⟩,(R Z1866 u108 108),Z3353,Z4704⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6713,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2126 121),Z3644,(R Z5129 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5176 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z984,Z6757,Z984,Z984⟩,(R u111 Z2228 111),Z3716⟩,⟨⟨Z287,(R Z5410 u90 90),Z287,Z287⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6993,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2495,(R Z4171 u84 84)⟩,⟨⟨(R Z488 u76 76),(R Z5793 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1746,(R Z7588 u95 95),Z1746,Z1746⟩,(R u127 (R u119 Z2862 119) 127),Z4562⟩,⟨⟨(R u7 Z713 7),Z6138,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1949 u46 46) u54 54),Z3454,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5233,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1074,Z6811,Z1074,Z1074⟩,(R u12 Z2255 12),Z3786⟩,⟨⟨(R u71 Z321 71),(R Z5569 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z7107,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,Z2560,(R Z4244 u120 120)⟩,⟨⟨(R u12 Z554 12),Z5826,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1787,Z7742,Z1787,Z1787⟩,(R u121 Z2953 121),Z4623⟩,⟨⟨(R u96 Z798 96),Z6374,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1976,Z3519,Z5023⟩⟩,⟨⟨⟨Z88,Z5296,Z88,Z88⟩,⟨Z1112,Z6864,Z1112,Z1112⟩,(R u111 Z2332 111),Z3859⟩,⟨⟨(R u7 Z343 7),(R Z5690 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1575 u27 27) u32 32) u63 63),(R Z7223 u108 108),(R (R (R Z1575 u27 27) u32 32) u63 63),(R (R (R Z1575 u27 27) u32 32) u63 63)⟩,(R u116 Z2643 116),(R Z4307 u90 90)⟩,⟨⟨Z625,Z5864,Z625,Z625⟩,Z1827,(R u126 Z3207 126),Z4667⟩,⟨⟨(R u65 Z854 65),Z6514,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2081 u103 103) u120 120),Z3570,(R (R Z5074 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5374 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z6895,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u111 Z2428 111),Z4088⟩,⟨⟨(R u65 Z421 65),(R Z5750 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1698 65),Z7461,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4502 u120 120)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6006,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1894,Z3375,Z4715⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6726,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2151,Z3651,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5187 u84 84) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z6785,Z1032,Z1032⟩,Z2243,Z3738⟩,⟨⟨Z293,(R Z5529 u120 120),Z293,Z293⟩,⟨(R u121 Z1280 121),(R Z7018 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2512 57),(R Z4182 u84 84)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5799 u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1753,Z7592,Z1753,Z1753⟩,(R (R u119 (R Z2874 u103 103) 119) u120 120),Z4575⟩,⟨⟨(R u71 Z733 71),Z6178,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1956,Z3469,(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5265 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z6829,Z1079,Z1079⟩,Z2259,Z3806⟩,⟨⟨(R u71 Z328 71),Z5579,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u12 Z1414 12),Z7146,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4271 u90 90)⟩,⟨⟨(R u12 Z561 12),(R Z5835 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1793,Z7754,Z1793,Z1793⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4639 u120 120)⟩,⟨⟨(R Z806 u76 76),Z6406,(R Z806 u76 76),(R Z806 u76 76)⟩,Z2030,Z3531,(R Z5033 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5308,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z6874 u108 108),Z1121,Z1121⟩,(R Z2346 u125 125),Z3863⟩,⟨⟨(R u71 Z363 71),Z5703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z7266,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,(R u119 Z2652 119),Z4408⟩,⟨⟨Z632,Z5958,Z632,Z632⟩,Z1836,(R u64 (R u62 Z3278 62) 64),(R Z4683 u120 120)⟩,⟨⟨Z875,Z6546,Z875,Z875⟩,(R u57 Z2095 57),Z3606,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5380 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z6911,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u127 (R u111 Z2439 111) 127),(R Z4111 u120 120)⟩,⟨⟨(R u65 Z428 65),Z5757,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1706,Z7491,Z1706,Z1706⟩,Z2755,Z4508⟩,⟨⟨Z680,Z6046,Z680,Z680⟩,Z1914,Z3384,(R Z4724 u120 120)⟩,⟨⟨(R Z942 u27 27),Z6733,(R Z942 u27 27),(R Z942 u27 27)⟩,(R (R Z2162 u46 46) u58 58),Z3675,(R Z5148 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5158 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,Z6741,Z972,Z972⟩,(R Z2186 u108 108),Z3691⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5395 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u32 32),(R Z6942 u108 108),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u64 Z2471 64),(R Z4124 u84 84)⟩,⟨⟨(R u12 Z453 12),(R Z5771 u120 120),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1729,Z7512,Z1729,Z1729⟩,(R u126 Z2803 126),Z4539⟩,⟨⟨(R Z699 u94 94),Z6082,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1924,Z3433,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5198 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1053,Z6795,Z1053,Z1053⟩,Z2248,Z3763⟩,⟨⟨Z298,(R Z5548 u120 120),Z298,Z298⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7064 u108 108),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u121 Z2542 121),Z4218⟩,⟨⟨(R u91 Z538 91),Z5809,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1758,(R Z7623 u108 108),Z1758,Z1758⟩,(R u57 Z2941 57),Z4583⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z6306,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,Z1968,Z3500,Z5013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5275,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6843,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3830⟩,⟨⟨(R u7 Z336 7),Z5665,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1490,Z7158,Z1490,Z1490⟩,(R u116 Z2599 116),(R Z4287 u90 90)⟩,⟨⟨(R u12 Z566 12),(R Z5847 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1817 u103 103),(R Z7808 u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z3021 57),Z4651⟩,⟨⟨(R u65 Z840 65),Z6430,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2052,Z3547,Z5045⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5337 u90 90) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1128 u94 94),Z6888,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2386 126),Z3881⟩,⟨⟨(R u71 Z368 71),Z5723,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1663 1),Z7278,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u116 Z2713 116) u120 120),Z4416⟩,⟨⟨Z649,Z5978,Z649,Z649⟩,Z1857,Z3335,(R Z4699 u120 120)⟩,⟨⟨Z889,(R Z6614 u108 108),Z889,Z889⟩,(R u121 Z2121 121),Z3633,(R Z5113 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5170 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,Z6749,Z978,Z978⟩,Z2198,Z3712⟩,⟨⟨Z269,(R (R Z5405 u90 90) u120 120),Z269,Z269⟩,⟨(R (R Z1231 u84 84) u120 120),Z6977,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u111 Z2482 111),(R Z4147 u84 84)⟩,⟨⟨Z473,Z5781,Z473,Z473⟩,⟨Z1741,Z7568,Z1741,Z1741⟩,(R u126 Z2816 126),Z4547⟩,⟨⟨(R Z704 u94 94),Z6122,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1937,Z3446,Z4935⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5205 u90 90) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,Z6806,Z1070,Z1070⟩,(R u12 Z2252 12),Z3780⟩,⟨⟨(R u71 Z318 71),Z5557,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z7091 u108 108),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,(R u121 Z2550 121),Z4235⟩,⟨⟨(R u12 Z550 12),(R Z5820 u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1763,(R Z7708 u108 108),Z1763,Z1763⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4612 u120 120)⟩,⟨⟨(R u96 Z787 96),Z6350,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1973,Z3506,(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5290,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6858,Z1105,Z1105⟩,(R (R Z2321 u47 47) u61 61),Z3841⟩,⟨⟨(R u7 Z340 7),(R Z5677 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7198 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2635 u52 52) u55 55),(R (R Z4303 u90 90) u120 120)⟩,⟨⟨Z609,(R Z5857 u120 120),Z609,Z609⟩,Z1822,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4663 u120 120)⟩,⟨⟨(R u65 Z849 65),Z6494,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2077 u103 103) u120 120),Z3566,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5370 u90 90) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R Z6892 u95 95),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 Z2393 126),Z4082⟩,⟨⟨(R u1 Z398 1),(R Z5740 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),Z7337,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),Z4488⟩,⟨⟨Z654,(R Z5994 u95 95),Z654,Z654⟩,Z1871,Z3357,(R Z4711 u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6723,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2128 121),Z3645,(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5180 u84 84) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z987,Z6759,Z987,Z987⟩,Z2230,Z3733⟩,⟨⟨Z288,(R (R Z5412 u90 90) u120 120),Z288,Z288⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6995,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R Z2506 u108 108) u128 128),(R Z4172 u84 84)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5794,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1749,Z7589,Z1749,Z1749⟩,(R u119 Z2864 119),Z4563⟩,⟨⟨(R u7 Z716 7),Z6142,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1950 u46 46) u54 54),Z3455,(R (R Z4949 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,(R Z6814 u108 108),Z1075,Z1075⟩,Z2256,Z3801⟩,⟨⟨(R u71 Z324 71),Z5570,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1394,(R Z7114 u108 108),Z1394,Z1394⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4247⟩,⟨⟨(R u12 Z555 12),Z5830,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1788,Z7743,Z1788,Z1788⟩,(R u121 Z2961 121),Z4627⟩,⟨⟨Z799,Z6382,Z799,Z799⟩,(R u7 Z1981 7),Z3524,Z5025⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5300 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z6865 u108 108),Z1114,Z1114⟩,(R u111 Z2334 111),Z3860⟩,⟨⟨(R u7 Z344 7),Z5691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z7234 u108 108),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,(R u119 (R u116 Z2645 116) 119),(R Z4308 u90 90)⟩,⟨⟨Z626,(R Z5866 u120 120),Z626,Z626⟩,Z1829,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4668⟩,⟨⟨(R u65 Z856 65),(R Z6518 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2083,Z3589,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5375 u90 90),Z194,Z194⟩,⟨(R u71 Z1158 71),Z6896,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u127 (R u111 Z2430 111) 127),Z4091⟩,⟨⟨(R u65 Z422 65),Z5753,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),(R Z7464 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4503 u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6010,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1902,Z3376,Z4716⟩,⟨⟨(R Z938 u27 27),(R Z6727 u108 108),(R Z938 u27 27),(R Z938 u27 27)⟩,(R (R Z2157 u46 46) u58 58),Z3663,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5188 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,Z6786,Z1044,Z1044⟩,Z2244,Z3739⟩,⟨⟨Z294,Z5530,Z294,Z294⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z7027 u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u57 Z2518 57),(R Z4184 u84 84)⟩,⟨⟨Z493,Z5800,Z493,Z493⟩,⟨Z1754,(R Z7593 u108 108),Z1754,Z1754⟩,(R u64 Z2898 64),(R Z4578 u120 120)⟩,⟨⟨(R u71 Z736 71),Z6182,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1957,Z3472,(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5266,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z6832,Z1082,Z1082⟩,(R u12 Z2260 12),Z3808⟩,⟨⟨(R u71 Z330 71),Z5582,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z7147,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,(R u116 Z2589 116),(R Z4274 u90 90)⟩,⟨⟨(R u12 Z562 12),(R Z5840 u120 120),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1799,(R Z7759 u108 108),Z1799,Z1799⟩,(R u126 (R u121 Z2992 121) 126),(R Z4640 u120 120)⟩,⟨⟨Z811,Z6410,Z811,Z811⟩,Z2041,Z3533,Z5034⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5310 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),Z6884,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2377 126),Z3864⟩,⟨⟨(R u71 Z364 71),(R Z5705 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z7267,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,(R u116 Z2694 116),(R Z4411 u120 120)⟩,⟨⟨Z635,Z5962,Z635,Z635⟩,(R u116 Z1847 116),Z3318,Z4686⟩,⟨⟨Z877,(R Z6554 u108 108),Z877,Z877⟩,(R u121 Z2112 121),Z3609,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5383 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6912,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R u127 (R u111 Z2443 111) 127),(R Z4112 u120 120)⟩,⟨⟨(R u65 Z430 65),(R Z5758 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,(R Z7497 u108 108),Z1712,Z1712⟩,(R u119 Z2757 119),Z4515⟩,⟨⟨Z683,Z6050,Z683,Z683⟩,(R Z1919 u103 103),Z3385,(R Z4904 u84 84)⟩,⟨⟨(R Z943 u27 27),Z6734,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2167,Z3677,(R Z5150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5162 u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z6742,Z973,Z973⟩,Z2187,Z3707⟩,⟨⟨Z247,(R Z5397 u90 90),Z247,Z247⟩,⟨(R Z1206 u32 32),(R Z6955 u108 108),(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2472,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u12 Z454 12),Z5772,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1734,(R Z7518 u108 108),Z1734,Z1734⟩,(R u126 Z2806 126),(R Z4543 u120 120)⟩,⟨⟨(R Z701 u94 94),Z6102,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1925,Z3439,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5199 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,Z6796,Z1054,Z1054⟩,(R u12 Z2249 12),Z3775⟩,⟨⟨(R u7 Z306 7),Z5549,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1370 91),(R Z7078 u108 108),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u121 Z2544 121),Z4223⟩,⟨⟨(R Z541 u76 76),(R Z5811 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1760,Z7638,Z1760,Z1760⟩,(R u57 Z2945 57),Z4584⟩,⟨⟨Z758,Z6310,Z758,Z758⟩,Z1969,Z3501,Z5014⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5282 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6844 u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3833⟩,⟨⟨(R u7 Z337 7),(R Z5669 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z7159 u108 108),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R u116 Z2602 116),(R Z4288 u90 90)⟩,⟨⟨(R u12 Z569 12),Z5848,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1818,(R Z7819 u108 108),Z1818,Z1818⟩,(R u57 Z3032 57),Z4655⟩,⟨⟨(R u65 Z843 65),(R Z6434 u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2067,Z3550,Z5049⟩⟩,⟨⟨⟨Z164,(R Z5338 u90 90),Z164,Z164⟩,⟨Z1129,Z6889,Z1129,Z1129⟩,(R u126 Z2388 126),(R Z3903 u84 84)⟩,⟨⟨(R u71 Z369 71),Z5730,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1666 1),(R Z7283 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z4471⟩,⟨⟨Z650,Z5982,Z650,Z650⟩,(R u116 Z1860 116),Z3351,Z4702⟩,⟨⟨Z897,(R Z6638 u108 108),Z897,Z897⟩,(R u121 Z2123 121),Z3635,(R Z5127 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5172 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,Z6750,Z981,Z981⟩,(R Z2210 u47 47),Z3713⟩,⟨⟨Z270,(R Z5406 u90 90),Z270,Z270⟩,⟨Z1235,(R Z6978 u108 108),Z1235,Z1235⟩,(R u111 Z2484 111),(R Z4163 u84 84)⟩,⟨⟨Z484,Z5784,Z484,Z484⟩,⟨Z1743,Z7578,Z1743,Z1743⟩,(R u126 Z2818 126),Z4548⟩,⟨⟨(R u7 Z707 7),Z6126,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1945 u46 46) u54 54),Z3447,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5206 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,Z6807,Z1072,Z1072⟩,Z2253,Z3782⟩,⟨⟨(R u71 Z319 71),(R Z5563 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7097,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u121 Z2551 121),Z4239⟩,⟨⟨(R u12 Z551 12),Z5821,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1771,(R Z7714 u108 108),Z1771,Z1771⟩,(R u121 Z2951 121),Z4614⟩,⟨⟨Z788,Z6358,Z788,Z788⟩,Z1974,Z3512,Z5019⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5292,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R Z6859 u108 108),Z1106,Z1106⟩,(R u111 Z2322 111),Z3854⟩,⟨⟨(R u7 Z341 7),Z5678,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z7211 u108 108),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u119 (R u116 Z2640 116) 119),(R (R Z4304 u90 90) u120 120)⟩,⟨⟨Z620,Z5858,Z620,Z620⟩,Z1823,(R u126 Z3204 126),(R Z4664 u120 120)⟩,⟨⟨(R u65 Z851 65),Z6502,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2079 u103 103) u120 120),Z3568,(R (R Z5070 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5371 u90 90),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),Z6893,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2394 126),Z4083⟩,⟨⟨(R u65 Z415 65),Z5741,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),(R Z7407 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2719,Z4495⟩,⟨⟨Z663,Z5998,Z663,Z663⟩,Z1879,Z3372,(R Z4712 u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6724,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2131,Z3647,(R (R Z5135 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5181 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z996 u52 52),(R Z6760 u108 108),(R Z996 u52 52),(R Z996 u52 52)⟩,(R u111 Z2233 111),Z3735⟩,⟨⟨Z289,(R Z5413 u90 90),Z289,Z289⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6996,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2507,(R (R Z4179 u84 84) u120 120)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5796,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1750,Z7590,Z1750,Z1750⟩,(R u127 (R u119 Z2866 119) 127),Z4564⟩,⟨⟨(R u7 Z719 7),Z6150,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1951,Z3456,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5249,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z6824,Z1076,Z1076⟩,(R u12 Z2257 12),Z3803⟩,⟨⟨(R u71 Z325 71),(R Z5574 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u12 Z1408 12),(R Z7124 u108 108),(R u12 Z1408 12),(R u12 Z1408 12)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4248⟩,⟨⟨(R u12 Z557 12),(R Z5832 u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1789,Z7749,Z1789,Z1789⟩,(R u121 Z2962 121),Z4631⟩,⟨⟨(R u96 Z800 96),(R Z6386 u108 108),(R u96 Z800 96),(R u96 Z800 96)⟩,(R u7 Z1984 7),Z3527,(R Z5026 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5301,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,Z6869,Z1115,Z1115⟩,(R u111 Z2336 111),Z3861⟩,⟨⟨(R u71 Z361 71),(R Z5695 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z7244 u108 108),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R u119 (R u116 Z2646 116) 119),Z4380⟩,⟨⟨Z628,(R Z5869 u120 120),Z628,Z628⟩,Z1831,(R u64 (R u62 Z3275 62) 64),Z4675⟩,⟨⟨Z859,Z6538,Z859,Z859⟩,(R u57 Z2086 57),Z3594,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5376 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6897 u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u127 (R u111 Z2433 111) 127),Z4107⟩,⟨⟨(R u65 Z424 65),Z5754,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1703 65),(R Z7470 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4504 u120 120)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6014 u108 108),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1903,Z3378,(R Z4722 u120 120)⟩,⟨⟨Z940,Z6731,Z940,Z940⟩,(R (R Z2159 u46 46) u58 58),Z3665,(R (R Z5145 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5190 u84 84) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z6789 u108 108),Z1046,Z1046⟩,Z2245,Z3741⟩,⟨⟨Z295,(R Z5539 u120 120),Z295,Z295⟩,⟨(R (R Z1311 u30 30) u58 58),Z7038,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R u121 Z2535 121),(R Z4191 u90 90)⟩,⟨⟨(R u12 Z500 12),(R Z5804 u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1755,(R Z7608 u108 108),Z1755,Z1755⟩,(R (R (R Z2901 u52 52) u54 54) u55 55),(R Z4579 u120 120)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z6218 u108 108),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z1962,Z3491,Z5000⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5268,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,Z6834,Z1088,Z1088⟩,(R u12 Z2261 12),Z3809⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5584 u120 120),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1447,(R Z7148 u108 108),Z1447,Z1447⟩,(R u116 Z2590 116),(R Z4275 u90 90)⟩,⟨⟨(R u12 Z563 12),Z5841,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R Z1813 u103 103),Z7798,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u126 (R u121 Z2996 121) 126),Z4642⟩,⟨⟨(R u1 Z814 1),Z6418,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2042,Z3534,(R Z5039 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5329 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),Z6885,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 Z2380 126),Z3866⟩,⟨⟨(R u71 Z365 71),Z5708,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R Z7268 u108 108),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,(R u116 Z2695 116),(R Z4412 u120 120)⟩,⟨⟨Z644,Z5966,Z644,Z644⟩,(R u116 Z1850 116),Z3319,Z4687⟩,⟨⟨Z879,(R (R Z6586 u95 95) u108 108),Z879,Z879⟩,(R u121 Z2115 121),Z3610,(R (R (R Z5085 u84 84) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5387 u90 90) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6918,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u127 (R u111 Z2446 111) 127),Z4115⟩,⟨⟨(R u65 Z431 65),Z5759,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1723,Z7506,Z1723,Z1723⟩,(R u119 Z2758 119),Z4523⟩,⟨⟨Z689,Z6054,Z689,Z689⟩,(R Z1920 u103 103),Z3386,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u91 Z958 91),Z6735,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2180,Z3679,(R Z5151 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20794 ok20794)
