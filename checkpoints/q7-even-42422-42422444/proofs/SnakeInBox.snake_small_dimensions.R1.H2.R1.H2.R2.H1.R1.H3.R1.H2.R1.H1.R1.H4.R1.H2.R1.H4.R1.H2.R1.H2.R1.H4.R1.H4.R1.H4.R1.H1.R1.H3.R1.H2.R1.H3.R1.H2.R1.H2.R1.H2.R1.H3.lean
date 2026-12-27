import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s34995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 7453277329477995986980) (lf 90117)) (node (lf 99517413499013) (lf 8634031075386093895708) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 918836587021303866) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 7453232278088559411208) (lf 16040911047) (lf 16040911047))) (node (node (lf 9664798852) (lf 116557561364520) (lf 7969903263730184568880) (lf 9664798852)) (node (lf 130304007577771) (lf 128649974579240) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 8634103159368411021388) (lf 5302214727) (lf 5302214727)) (node (lf 130857723101360) (lf 6493929530858903093260) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14027202705) (lf 100064887291958) (lf 14027202705) (lf 14027202705)) (node (lf 1387139475112869908) (lf 7822338316140471222316) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 103367511432038939215151174) (lf 1103473177566429196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 1117019160485757030) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 8486466143189543338036) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001951) (lf 1103512763877933126) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408183) (lf 8781397859094644441110) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3506547) (lf 7969930278730879074340) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 810742494416699432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1026932871938015304) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040037) (lf 7674638242969750470664) (lf 2040037) (lf 2040037))) (node (node (lf 112711552868493) (lf 810742500255236140) (lf 7305793463174249873470) (lf 112711552868493)) (node (lf 7449485359) (lf 1026938369496236072) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 8634103163766457532500) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6789140486433576091660) (lf 1859763) (lf 1859763))) (node (node (lf 3557007381) (lf 117656804573256) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 8486511174787770613804) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 1103500665894404116) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 8191102047635353419796) (lf 3227927) (lf 3227927))) (node (node (lf 10537312397) (lf 954848888546983964) (lf 10537312397) (lf 10537312397)) (node (lf 12819325103) (lf 1053941277307781172) (lf 12819325103) (lf 12819325103)) (node (lf 6510338129) (lf 7453115184498247565320) (lf 6510338129) (lf 6510338129)) (node (lf 3211591) (lf 7305766419586253045782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 123154362793995) (lf 8191183122324250886182) (lf 4630618117)) (node (lf 26940786647049) (lf 954862082686615592) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980291) (lf 1117010363385823304) (lf 13758980291) (lf 13758980291)) (node (lf 1071986469458493610) (lf 8191237149027105013768) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723245044590002182) (lf 819754097288069172) (lf 8191327255104513048646) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 136347898544168) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 8486529217773582450784) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 6789194529629104635916) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087519248516) (lf 1008922874092453972) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642742935) (lf 7896026217641687826484) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 1103503965503078436) (lf 5973401673) (lf 5973401673)) (node (lf 3195173) (lf 7231979442191768993812) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 7527082315773431414812) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 8781316786604770230280) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 8781623039076013375510) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 1116978477548142603) (lf 7969786166841337839658) (lf 319495)) (node (lf 129205167022243) (lf 1053942375476805672) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871749) (lf 8265096220299510841420) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584176538449985582) (lf 6051198665889813790732) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1187857) (lf 98964502642699) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1103463281693196296) (lf 119311307530437) (lf 119311307530437)) (node (lf 1999084) (lf 7969930265536739541004) (lf 1999084) (lf 1999084))) (node (node (lf 3825393673) (lf 1026943869403299936) (lf 3825393673) (lf 3825393673)) (node (lf 8120639543) (lf 1116991671688036404) (lf 8120639543) (lf 8120639543)) (node (lf 1117015867454570708) (lf 1103490772705525816) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3440941) (lf 6272586621870053474326) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 9150422815860589019164) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 8486511180285328752694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 6125057697579801018376) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 7010510435711887654948) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 7231952429390097743908) (lf 286731)) (node (lf 810742502000967812) (lf 9150548916650155622428) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044291) (lf 8412724206189379584058) (lf 127008023044291) (lf 127008023044291)) (node (lf 15503777959) (lf 8781397851398063046664) (lf 15503777959) (lf 15503777959))) (node (node (lf 614411) (lf 123154631229480) (lf 8781505964177399201848) (lf 614411)) (node (lf 130304007577765) (lf 1026932871938015272) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 1035940072937799756) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 7453160222693544607756) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 963872584167505978) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 8633995055385167888428) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 1103490769752735756) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195149) (lf 7305649324896429572116) (lf 3195149) (lf 3195149))) (node (node (lf 12550643867) (lf 1117021359509012586) (lf 12550643867) (lf 12550643867)) (node (lf 104466155454634) (lf 8412724202890844700724) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913288357932668928030) (lf 1103503968992739416) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506491) (lf 7674611229068567592982) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3408249) (lf 6789194543922755797030) (lf 1597579)) (node (lf 819750800901554310) (lf 918828887084204072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 112158642372680) (lf 48933703852041) (lf 48933703852041)) (node (lf 58830516477995) (lf 7305739390291907379208) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 954857688062918700) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 117656200593448) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 9150639019429028773972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007269) (lf 7453223273088327909388) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 126450682888203) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 8634103141776224976940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1103489670912180246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424537) (lf 7969759133148945661972) (lf 3424537) (lf 3424537))) (node (node (lf 4228112411) (lf 1035913683047612444) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 9150422830154240180278) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321433) (lf 6051198663690790535176) (lf 15101321433) (lf 15101321433)) (node (lf 3342663) (lf 7453367393773962166294) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 810733704162213916) (lf 7305793449980110340134) (lf 10000343173)) (node (lf 10920724719606218129416) (lf 1035926877187244072) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634004080183119200394) (lf 1053965465221333064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726117) (lf 7969885227341442498568) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433745) (lf 954862086109429812) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 7527082324569524437036) (lf 26941055115281) (lf 26941055115281)) (node (lf 1761491) (lf 9150621011627589025888) (lf 1761491) (lf 1761491)) (node (lf 16712130743) (lf 7969786150348663422988) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 1117009263874179083) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 9150404814656219037748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 1103490771497566246) (lf 6510288981) (lf 6510288981)) (node (lf 3227943) (lf 7674728321559367811092) (lf 3227943) (lf 3227943))) (node (node (lf 1843359) (lf 8486313007608072929308) (lf 1843359) (lf 1843359)) (node (lf 13624729795) (lf 7896161326730020814902) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 6272568599774962565128) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 6272640667264605274138) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1368199) (lf 94560953106443) (lf 7674728333653995716650) (lf 1368199)) (node (lf 8633913990596238000266) (lf 954865381221548072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 9150539935839179931724) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943823) (lf 6789068428839538032652) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473609) (lf 918834388602028086) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 819749698637578284) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109380) (lf 1103478674856214536) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826438225983) (lf 6272568606372032331796) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972860937) (lf 1117015861950873696) (lf 5972860937) (lf 5972860937)) (node (lf 8120639529) (lf 8486421107193269551156) (lf 8120639529) (lf 8120639529)) (node (lf 136354476007638) (lf 1103512762938409016) (lf 136354476007638) (lf 136354476007638)) (node (lf 3178801) (lf 6493992586751244533782) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 1026906483658915868) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 9150611981338590085174) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497435301) (lf 7010501413119470108680) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440993) (lf 7969741127546529169444) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3260783) (lf 7969822192339821985828) (lf 548899)) (node (lf 8412526040113556504708) (lf 1008892086894460956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9150611983537613340730) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941383) (lf 7305676339897124077576) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 128652189450280) (lf 7969876246530466807864) (lf 1663115)) (node (lf 1062946280693907620) (lf 112158642372648) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 8265105231896812109908) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 6125012663782550487052) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 1053944576715079738) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 8412670155297269645356) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610110881943) (lf 1103473178103300116) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 8781388850795878055956) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 136348502573176) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 1008905281033994292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025162959) (lf 6051162634893771505672) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 7674638250666331865110) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 8191147093527231856678) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 1026915279751708712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460473106039078920) (lf 1035944469373550664) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407546245291) (lf 8191183105831576469512) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7527046286980775231620) (lf 1026915279751708683) (lf 8191291225207982391364) (lf 7527046286980775231620)) (node (lf 11879702695) (lf 1117015860944044072) (lf 11879702695) (lf 11879702695)) (node (lf 14027448525) (lf 9150593984532266614870) (lf 14027448525) (lf 14027448525)) (node (lf 8523817079) (lf 8781388846397831544844) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108525670533) (lf 8456306699) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 9150620983040286703660) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1103503964563554326) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 7674638249566820237332) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 1515697) (lf 1008906378532159542) (lf 1515697) (lf 1515697)) (node (lf 1859683) (lf 6789068426640514777096) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 7674737329858134196246) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 85771235688476) (lf 7969885243834116915238) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 837769590141796392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1053967664244621384) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941709) (lf 7969903241739952013320) (lf 1941709) (lf 1941709))) (node (node (lf 1695883) (lf 1008905281637974068) (lf 1695883) (lf 1695883)) (node (lf 1369121227842846736) (lf 8412526040109193527340) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728659) (lf 1117015861346893920) (lf 1728659) (lf 1728659)) (node (lf 1117028512710705334) (lf 7231979437793722482700) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 819742003734659206) (lf 1008923973335646294) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 837768495193604148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1103500667370799146) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408169) (lf 7969885233938512265236) (lf 3408169) (lf 3408169))) (node (node (lf 1843345) (lf 7527091322972686172188) (lf 1843345) (lf 1843345)) (node (lf 15235375299) (lf 954863185017077814) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 7010528444612839030810) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2751602697) (lf 100064618266664) (lf 7969822198936891752496) (lf 2751602697)) (node (lf 26941055131661) (lf 1116994970222805032) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 9150548943038434689100) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1076488969238724782) (lf 7453151215494289850380) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187981) (lf 963870385144250422) (lf 1187981) (lf 1187981)) (node (lf 12550856883) (lf 954857684640268332) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070629994644) (lf 1103490769484300296) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 991329) (lf 7231799298206673846292) (lf 991329) (lf 991329))) (node (node (lf 1261056277933637652) (lf 123154631475296) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16711622837) (lf 7896161325630509187124) (lf 16711622837) (lf 16711622837)) (node (lf 14161633435) (lf 1103503967247908926) (lf 14161633435) (lf 14161633435)) (node (lf 3326257) (lf 7969732112650693017622) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 7822338307344378200092) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1053942376819408950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 7674584199774221926408) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 7231889378995314442276) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7674728330355460833316) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 9150620974244193681436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 1116994970625966138) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 6789194527430081380360) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 9060728872) (lf 7674755362948341383224) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1035944469373550632) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8412724220483030745172) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 102263037575179) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 8412679162496524402732) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631495) (lf 1103486372243030036) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 7305658332095684329492) (lf 3293455) (lf 3293455))) (node (node (lf 1279038238836817932) (lf 810733698323644444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732412989545260630046) (lf 1026919679543509044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008928926440472734) (lf 6789032397843495747592) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178821) (lf 7674674279463350894614) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 7305739406784581795878) (lf 2483101701)) (node (lf 31339370061863) (lf 94566456066088) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328513094859710474) (lf 1008923970718318664) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407411765419) (lf 7305793433487435923464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385035) (lf 1116987273641295883) (lf 8781560015069509140550) (lf 385035)) (node (lf 12819226795) (lf 125352782102568) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 8634112172065223917654) (lf 15101206673) (lf 15101206673)) (node (lf 8523800679) (lf 7010528436916257636364) (lf 8523800679) (lf 8523800679))) (node (node (lf 954848892909928580) (lf 1117004866834595916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 1116987274044571692) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401685) (lf 1103489671851704356) (lf 5973401685) (lf 5973401685)) (node (lf 3440925) (lf 7674674278363839266836) (lf 3440925) (lf 3440925))) (node (node (lf 1826975) (lf 9150359765465805717532) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 100064014434358) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 7453151213295266594824) (lf 6913024067) (lf 6913024067)) (node (lf 3293515) (lf 7969903249436533407766) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221798021) (lf 1026906486007955484) (lf 8191291208715307974694) (lf 13221798021)) (node (lf 102815948431523) (lf 963870381587218472) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 126452293746760) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 8191327221019652587528) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 1116991672695062580) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 810742499382820908) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 1053967665586847844) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130745) (lf 8191237151226128269324) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026205551422750854) (lf 1117010364661170262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 1008905279020531764) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 1103500667773452336) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 7969930269934786052116) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 8412535038512355262492) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 8634040096878999814198) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 8191029983444245594120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 7674728324857902694426) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79174032212100) (lf 9060286504) (lf 7674728336952530599984) (lf 79174032212100)) (node (lf 1351106279510458380) (lf 117653516124200) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 8634085144969901506636) (lf 5436465227) (lf 5436465227)) (node (lf 1958065) (lf 8781316788803793485836) (lf 1958065) (lf 1958065))) (node (node (lf 11879456905) (lf 1035927978913873974) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 1035922479140896812) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1103503963624030216) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163))) (node (node (lf 10404098780955983101962) (lf 1117018061242564708) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576050203) (lf 8634031088580233429044) (lf 34638576050203) (lf 34638576050203)) (node (lf 14094516378) (lf 1103503967650562116) (lf 14094516378) (lf 14094516378)) (node (lf 3473717) (lf 7305658333195195957270) (lf 3473717) (lf 3473717))) (node (node (lf 55528894341157) (lf 9150503880653881835548) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1026922976333332538) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 6494001586253917896712) (lf 16040911075) (lf 16040911075)) (node (lf 3359079) (lf 6789194542823244169252) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 7674638258362913259556) (lf 286725)) (node (lf 125906229502117) (lf 9150539909450900865052) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 8265096210403906191418) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 7674593206973476683784) (lf 16040911015) (lf 16040911015))) (node (node (lf 106507) (lf 117656804573224) (lf 7969930285327948841008) (lf 106507)) (node (lf 95119232770189) (lf 136347495497768) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 9150611993433217990732) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 6789077436038792790028) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 102263910105146) (lf 1204243) (lf 1204243)) (node (lf 11363446580124630417428) (lf 7896125292435443646508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 103367511432038939215151126) (lf 1103475376589717516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 6789140490831622602772) (lf 3293449) (lf 3293449))) (node (node (lf 10671595675) (lf 1117019159478976523) (lf 10671595675) (lf 10671595675)) (node (lf 105015911276699) (lf 8634040095779488186420) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701855) (lf 1103500669518282826) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359035) (lf 6494019608349008805910) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3539315) (lf 6494019617145101828134) (lf 1597575)) (node (lf 127005338427555) (lf 819749693805658152) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852101) (lf 1035940071326974024) (lf 48933703852101) (lf 48933703852101)) (node (lf 16644882660) (lf 7969786148149640167432) (lf 16644882660) (lf 16644882660))) (node (node (lf 95118293049477) (lf 819749699241558060) (lf 7969876249829001691198) (lf 95118293049477)) (node (lf 3154468903) (lf 1035945568885194792) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 9150611997831264501844) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691))) (node (node (lf 5704491029) (lf 123154362794056) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 9150593961442522431532) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 1103503964429336596) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 6494019607249497178132) (lf 3277079) (lf 3277079))) (node (node (lf 86321998758028) (lf 963856087935942684) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819325087) (lf 1116991672091082804) (lf 12819325087) (lf 12819325087)) (node (lf 6510288977) (lf 7674476113383164837896) (lf 6510288977) (lf 6510288977)) (node (lf 3227975) (lf 7969849206241004863510) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 85771235426332) (lf 8781478932684030279718) (lf 2483200005)) (node (lf 31338833158153) (lf 963869282075574312) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 117656200593480) (lf 15772262603) (lf 15772262603)) (node (lf 1062978719843958954) (lf 8781532959386884407304) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187979) (lf 819754097556504628) (lf 8191327260602071187536) (lf 1187979)) (node (lf 8781505959783715651750) (lf 6715425585324827770924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1745107) (lf 9150612004428334268512) (lf 1745107) (lf 1745107)) (node (lf 7986667575) (lf 7010555458514021908492) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1026937272333533268) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 1103478676869480486) (lf 8120901719) (lf 8120901719)) (node (lf 3227941) (lf 7969849205141493235732) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 7822230220953321111580) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8633995060882726027318) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 5682272789415183171592) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 6272631660065350516762) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 1116978478823964700) (lf 7010591503803715354666) (lf 581639)) (node (lf 6862972516324592599178) (lf 1116992771199516712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 8412670172889455689804) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 6124985642184786214924) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 837769595309211702) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 8486322023603420708908) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1103464381204840456) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735135) (lf 5682272796012252938260) (lf 8523735135) (lf 8523735135))) (node (node (lf 5972877321) (lf 1026943869671735392) (lf 5972877321) (lf 5972877321)) (node (lf 3825639465) (lf 98964502806580) (lf 3825639465) (lf 3825639465)) (node (lf 123159866687700) (lf 1103496270263746616) (lf 123159866687700) (lf 123159866687700)) (node (lf 3457325) (lf 7305604289999667413014) (lf 3457325) (lf 3457325))) (node (node (lf 15235063971) (lf 837755301054070812) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 8634085132875273601078) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676933) (lf 6272631650169745866760) (lf 15906676933) (lf 15906676933)) (node (lf 3277151) (lf 7231871364596804927524) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 7305739405685070168100) (lf 548875)) (node (lf 1026919682631049378) (lf 963856090620674076) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023109831) (lf 8486511182484352008250) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 6494019600652427411464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155211) (lf 125353386082344) (lf 7305793459875714990136) (lf 1155211)) (node (lf 130304007577741) (lf 1035940071326973992) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 9150639015030982262860) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7674521151578461880332) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1008908580441292858) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 9150503889449974857772) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 1103496267310956556) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 7674584206371291693076) (lf 3244301) (lf 3244301))) (node (node (lf 12550660251) (lf 1117021358502264843) (lf 12550660251) (lf 12550660251)) (node (lf 104466155454618) (lf 8486511179185817124916) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424395685918) (lf 1103512765085892696) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162431) (lf 7969759134248457289750) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3424633) (lf 7305703377987562766374) (lf 1335443)) (node (lf 1035923583015338118) (lf 954857684640038952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039095364) (lf 963886874261880904) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630363545429098570) (lf 7453313342881852227592) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 954857688331354156) (lf 8191246189211708604484) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 1026943867054456872) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 1053958869493825620) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 7674584201973245181964) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 136348502523976) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 9150611975841031946284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1103490770423824406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490073) (lf 6789194534027151147028) (lf 3490073) (lf 3490073))) (node (node (lf 6375596059) (lf 1116978477548240924) (lf 6375596059) (lf 6375596059)) (node (lf 12819308721) (lf 918834384642572342) (lf 12819308721) (lf 12819308721)) (node (lf 15101321425) (lf 6124985639985762959368) (lf 15101321425) (lf 15101321425)) (node (lf 3408201) (lf 7674728322658879438870) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074084997) (lf 819740903148535836) (lf 7674728331454972461094) (lf 11074084997)) (node (lf 1400875) (lf 1053941275965161512) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1117015860944044104) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 8191246156226359771144) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695889) (lf 954862086377865268) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 7822230229749414133804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134467) (lf 1035951068054077536) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 7231952416195958210572) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546408279781031942) (lf 1117009265149542484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 819754096684089396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1103496269055787046) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 7969876226739257507860) (lf 3260711) (lf 3260711))) (node (node (lf 1286289) (lf 8633886960198017777692) (lf 1286289) (lf 1286289)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 6493929528659879837704) (lf 15772442819) (lf 15772442819)) (node (lf 3244369) (lf 6789149501329412243482) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1630343) (lf 98965106622504) (lf 7674737340853250474026) (lf 1630343)) (node (lf 8633913991695749628042) (lf 1008908577555300392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062963875027697860) (lf 954875279644983372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943791) (lf 7010429357724455305228) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 954863185621057590) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 837764093523214380) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109332) (lf 1103483072902791176) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14093884494345342271550) (lf 6493929535256949604372) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5973155861) (lf 1117015860944044043) (lf 5973155861) (lf 5973155861)) (node (lf 12416639157) (lf 8633995059783214399540) (lf 12416639157) (lf 12416639157)) (node (lf 136354476007636) (lf 1103490773108179006) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211569) (lf 6789140491931134230550) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 1053928081825792028) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 1026920779055136822) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074083391570215076) (lf 7231862342004387381256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 6494019616045590200356) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 8191183121224739258404) (lf 77978150488493595035746308)) (node (lf 1026919682631049348) (lf 8634103132980131954716) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1035945575865442438) (lf 1026922978078392378) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941351) (lf 7453250292487068925960) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 136348502523944) (lf 7674737348549831868472) (lf 1155085)) (node (lf 1062946280693907596) (lf 963886874261880872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 8486466160781729382484) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 1116994971229945914) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 8634031084182186917932) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415303) (lf 1103475377126588436) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 6494001592850987663380) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 136347898544139) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8486529193584326639668) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 6124949611188743929864) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309887) (lf 7969786155846221561878) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3187075) (lf 8781442903887011250214) (lf 1089541)) (node (lf 26940786663461) (lf 1035922479140667432) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 1053958868151468104) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 8781478916191355863048) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 139275) (lf 1035922481624170540) (lf 8191327254005001420868) (lf 139275)) (node (lf 12819243183) (lf 123153758814248) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 8486529212276024311894) (lf 15101206735) (lf 15101206735)) (node (lf 8121147495) (lf 6789149493632830849036) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136348821) (lf 1026932871938015243) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091735) (lf 1035922480751755308) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 1103473179177041956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293467) (lf 7969786154746709934100) (lf 3293467) (lf 3293467))) (node (node (lf 1302683) (lf 8412490002516081475612) (lf 1302683) (lf 1302683)) (node (lf 12752191664) (lf 1026920777310076982) (lf 12752191664) (lf 12752191664)) (node (lf 6913040483) (lf 7010429355525432049672) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 7969885235038023893014) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 954848891969896476) (lf 8191246172719034187814) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 100060390408232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 1117018059967332424) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 7969930263337716285448) (lf 1941677) (lf 1941677))) (node (node (lf 1302663) (lf 1026919677798285323) (lf 1302663) (lf 1302663)) (node (lf 1369121227708629008) (lf 8486313016404165951532) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1744981) (lf 9150621013826612281444) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 963857191810515078) (lf 1035945571099918422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 918833285130944564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1103489672657010736) (lf 6510288969) (lf 6510288969)) (node (lf 3457321) (lf 8191246162823429537812) (lf 3457321) (lf 3457321))) (node (node (lf 123155906789520) (lf 7822239228152575868956) (lf 123155906789520) (lf 123155906789520)) (node (lf 8338874188302428700867) (lf 8265105215404137693238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848542276) (lf 7305586267904576503816) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375445) (lf 7453250302382673575962) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899086345) (lf 100059182333963) (lf 8781478938181588418608) (lf 4899086345)) (node (lf 24741897609229) (lf 102263037575208) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 963882478899740748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958125) (lf 7674512144379207122956) (lf 1958125) (lf 1958125))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 963864884029227052) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1103492968507588616) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 7305586274501646270484) (lf 3162371) (lf 3162371))) (node (node (lf 1261056277933621256) (lf 1035953265466703883) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 136351858475188) (lf 8265096207105371308084) (lf 136351858475188) (lf 136351858475188)) (node (lf 14899888330) (lf 1103490773510832196) (lf 14899888330) (lf 14899888330)) (node (lf 3375413) (lf 6494001593950499291158) (lf 3375413) (lf 3375413))) (node (node (lf 29140078370853) (lf 7896125283639350624284) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 1116992771602710582) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 7969732104954111623176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 7453250307880231714852) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7969876235535350530084) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 9150638988642703196188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 954875276826345544) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 7231916385199915925512) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 8456044555) (lf 7969930289725995352120) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1117009263874179112) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 8486511196778003169364) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 6125057699778824273932) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 102263910547514) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8486466138791496826924) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 1103489670777962516) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326223) (lf 7453232284685629177876) (lf 3326223) (lf 3326223))) (node (node (lf 156132597465100) (lf 819740897712603164) (lf 156132597465100) (lf 156132597465100)) (node (lf 11732696719070564040734) (lf 8634112153373526245428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 7010393326728413020168) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 7969822184643240591382) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 7453313359374526644262) (lf 4630585349)) (node (lf 26940786663433) (lf 819754091852234792) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094792527882) (lf 1026938369496236104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 129207851638955) (lf 7453367386077380771848) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647179) (lf 1116987274916986924) (lf 7969930297422576746566) (lf 647179)) (node (lf 16040452267) (lf 126452293746728) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1035945570495938646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800663) (lf 7231889365801174908940) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087519248530) (lf 1117004867103031372) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642841255) (lf 819754093060210740) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348809) (lf 1103490771363348516) (lf 53332287348809) (lf 53332287348809)) (node (lf 3473693) (lf 7969822183543728963604) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 774704906270769180) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 7822338321638029361206) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 7674512142180183867400) (lf 6913024035) (lf 6913024035)) (node (lf 3342667) (lf 7969930271034297679894) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 1026906486276390940) (lf 8191327237512327004198) (lf 1105927)) (node (lf 129205167038635) (lf 1008906378532012072) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920055308) (lf 1117021358502264904) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1957999) (lf 8781623031379431981064) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 1116991671687872523) (lf 1695903) (lf 1695903)) (node (lf 1450157) (lf 819749695013699628) (lf 1450157) (lf 1450157)) (node (lf 12544182333624451366932) (lf 1117018060370149476) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16711884985) (lf 8781532961585907662860) (lf 16711884985) (lf 16711884985))) (node (node (lf 1543675913) (lf 117656804900950) (lf 1543675913) (lf 1543675913)) (node (lf 66524279136309) (lf 1026919677798449204) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762043093) (lf 1103503966308384816) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309867) (lf 8191291198819703324692) (lf 3309867) (lf 3309867))) (node (node (lf 2886000675) (lf 8633895967397272535068) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 9150548930943806783542) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848296484) (lf 6272586614173472079880) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 6272640672762163413028) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 9328721960) (lf 7969876242132420296752) (lf 79174032212100)) (node (lf 1351104630041640972) (lf 123151745351720) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 9150593979034708475980) (lf 5436465223) (lf 5436465223)) (node (lf 1941713) (lf 6051207673089068548108) (lf 1941713) (lf 1941713))) (node (node (lf 14026940553) (lf 1116992772206690358) (lf 14026940553) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 1053936877918814252) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641470535) (lf 1103463281961631756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 8781325800401094754324) (lf 3350935) (lf 3350935))) (node (node (lf 10404224882845128286218) (lf 125353386295396) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1414164371814629418) (lf 9150539922645040398388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122059885199514) (lf 1103496271203270726) (lf 122059885199514) (lf 122059885199514)) (node (lf 3506485) (lf 7674593214670058078230) (lf 3506485) (lf 3506485))) (node (node (lf 88253503491431971867082756) (lf 918820094346887196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56629748359235) (lf 1035930175722291258) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007367) (lf 6789149491433807593480) (lf 15504007367) (lf 15504007367)) (node (lf 3408231) (lf 7010555471708161441828) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 7969786163542802956324) (lf 548869)) (node (lf 125905692565637) (lf 954848891365916700) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 954865384040333370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781959) (lf 7969741112153366380552) (lf 16577781959) (lf 16577781959))) (node (node (lf 221195) (lf 117657073008680) (lf 8191327243009885143088) (lf 221195)) (node (lf 130303739125925) (lf 8456306728) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 1026932873683042380) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7231799293808627335180) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 918836587893719098) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 8412634126500250615852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511405016791359471638) (lf 1103486371706159116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 7010501419716539875348) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 1117019160754192486) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 9150548929844295155764) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 1103500669920936016) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 7010528442413815775254) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3252619) (lf 6789167522324991524902) (lf 1204363)) (node (lf 127005875298467) (lf 837764092583575592) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 1053954470104891464) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 8781442887394336833544) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 837764098019508268) (lf 7453376426261984362564) (lf 112711552835717)) (node (lf 4228243499) (lf 1053959967663112232) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 1026937271729553492) (lf 53331750395977) (lf 53331750395977)) (node (lf 1108019663920054450) (lf 7231862344203410636812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5704687637) (lf 125353386082376) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 1008900882987483180) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1103512760522489876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 7305676346494193844244) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1008892084880736284) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 837769591081353270) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 7969624018563054534664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 8781505945485701529622) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 7969849215037097885734) (lf 4630683653)) (node (lf 31339370061833) (lf 1008905279020367912) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 1026943867054456904) (lf 15772278987) (lf 15772278987)) (node (lf 1071985919098699946) (lf 7453376393276635529224) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 837768496066019380) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1026943868799320160) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7453277316283856453644) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 1053958870366240852) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322647) (lf 8412535051706494795828) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 1103483074916057126) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 7896017197248293535772) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9150503894947532996662) (lf 14161584323) (lf 14161584323)) (node (lf 15772475619) (lf 6051207670890045292552) (lf 15772475619) (lf 15772475619)) (node (lf 3539277) (lf 6493992588950267789338) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122439) (lf 85770967695388) (lf 7969822195638356869162) (lf 1122439)) (node (lf 8633859947400709554314) (lf 100064014286888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 8486457149184428113996) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361574202983892762670) (lf 6272559594774731063308) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473613) (lf 837769595577647158) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 8633895976193365557292) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1103472077786349576) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523735103) (lf 6051207677487115059220) (lf 8523735103) (lf 8523735103))) (node (node (lf 5973155863) (lf 1035951068658057312) (lf 5973155863) (lf 5973155863)) (node (lf 66524279119913) (lf 7822338320538517733428) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454570708) (lf 1103500668310323256) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506477) (lf 6125057705276382412822) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 918820090991411228) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 9150593966940080570422) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 7453313358275015016484) (lf 286739)) (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 963883583311200390) (lf 9150593969139103825978) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526567) (lf 6789167505832317108232) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 125351036780555) (lf 7453367412465659838520) (lf 1269899)) (node (lf 130303739076749) (lf 1053954470104891432) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1053954471447314508) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7969669056758351577100) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 918828890439909420) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1103500665357533196) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260685) (lf 7969732111551181389844) (lf 3260685) (lf 3260685))) (node (node (lf 12550627475) (lf 1117021359777448042) (lf 12550627475) (lf 12550627475)) (node (lf 104466155389082) (lf 8634085131775761973300) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321431) (lf 5460866824533992112136) (lf 15101321431) (lf 15101321431)) (node (lf 3211583) (lf 6789194535126662774806) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7453277330577507614758) (lf 1597587)) (node (lf 1035927981061849222) (lf 963864884028997672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 1008922871206674504) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1630363545429098538) (lf 7674674271766769500168) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 963864887586111532) (lf 8781541999571487998020) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 1035951066443415592) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 1117009264277127252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007221) (lf 7969732107153134878732) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 136348770959432) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 1026915281496997932) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1103496267982045206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195163) (lf 7231916391796985692180) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 85770363011100) (lf 4228112407) (lf 4228112407)) (node (lf 1564857) (lf 954863182198407222) (lf 1564857) (lf 1564857)) (node (lf 15101272273) (lf 6272559592575707807752) (lf 15101272273) (lf 15101272273)) (node (lf 3457353) (lf 7969876227838769135638) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 837755301926486044) (lf 7969876236634862157862) (lf 13221568645)) (node (lf 58827831877675) (lf 1116991671687872552) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 123153758814280) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 8781541966586139164680) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 963869285364187188) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 7896017206044386557996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 9150639026026098540640) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7453313345080875483148) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 116557293273172) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8264979113515059462196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 1103500667102363686) (lf 5973385289) (lf 5973385289)) (node (lf 3309863) (lf 8191237155624174780436) (lf 3309863) (lf 3309863))) (node (node (lf 15100780689) (lf 9150395794262824747036) (lf 15100780689) (lf 15100780689)) (node (lf 15235342531) (lf 8412670160794827784246) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 6789077433839769534472) (lf 15772442787) (lf 15772442787)) (node (lf 3260753) (lf 7453232287984164061210) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 98959536488459) (lf 7453313364872084783152) (lf 1122313)) (node (lf 1417261) (lf 1035930175722176552) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 8412679180088710447180) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911055) (lf 7231790286609372577804) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 954863185889493046) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 7896044227642150830124) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 1103486371437723656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040505) (lf 6789077440436839301140) (lf 1040505) (lf 1040505))) (node (node (lf 5973155849) (lf 1117015862219309152) (lf 5973155849) (lf 5973155849)) (node (lf 136901614297269) (lf 9150503893848021368884) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967005387) (lf 1103496270666399806) (lf 14967005387) (lf 14967005387)) (node (lf 3244337) (lf 7231862349700968775702) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 1116978477548503068) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 1035927978309894198) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 6789167521225479897124) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 8781478931584518651940) (lf 1106053)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 9150639005135377612858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7674611221371986198536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 136347495235595) (lf 7969885253729721565240) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 1008922871206674472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 9150548947436481200212) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 6493947545257412608012) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 1116994970222805003) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 9150539918246993887276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1103478675661520916) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 6789149498030877360148) (lf 3244303) (lf 3244303))) (node (node (lf 156132597514260) (lf 136348771008632) (lf 156132597514260) (lf 156132597514260)) (node (lf 34638576148511) (lf 8634103146174271488052) (lf 34638576148511) (lf 34638576148511)) (node (lf 14967038159) (lf 6272523563778688778248) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 7231952421693516349462) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3219847) (lf 7010591501604692099110) (lf 872488965)) (node (lf 31338833174565) (lf 1053936877918584872) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175202411205714526218) (lf 1117009263874179144) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407411962059) (lf 7305766411889671651336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 1053936880133685292) (lf 8781623064364780814404) (lf 253969)) (node (lf 16040468655) (lf 1035953265466703912) (lf 16040468655) (lf 16040468655)) (node (lf 15101206733) (lf 9150611998930776129622) (lf 15101206733) (lf 15101206733)) (node (lf 8121147479) (lf 7453232280287582666764) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283269) (lf 1035940071326973963) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 9150638997438796218412) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 1103478676735262756) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326235) (lf 7231952420594004721684) (lf 3326235) (lf 3326235))) (node (node (lf 1302679) (lf 8486276978811053899804) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 1035927976699035702) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 7231790284410349322248) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 8191246163922941165590) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 954848892238331932) (lf 7969903258232626429990) (lf 11074183301)) (node (lf 102816082665643) (lf 918834384642424872) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 125352782102600) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 8191291192222633558024) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 1026919680415924276) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 8633886968994110799916) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369477) (lf 1035953267077333092) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693419988264353848) (lf 7453367388276404027404) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 963870385950048390) (lf 1053959969877868630) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 954862082686779444) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 1103490772168654896) (lf 8120967257) (lf 8120967257)) (node (lf 3522857) (lf 7674755343157132083220) (lf 3522857) (lf 3522857))) (node (node (lf 1335331) (lf 7896026204447548293148) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8412679167994082541622) (lf 1613893) (lf 1613893)) (node (lf 195719848542244) (lf 7674521149379438624776) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391829) (lf 7674674281662374150170) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899282953) (lf 100064886702120) (lf 7969849220534656024624) (lf 4899282953)) (node (lf 26941055082509) (lf 112155286896680) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 8412724216084984234060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040960177) (lf 7969660049559096819724) (lf 16040960177) (lf 16040960177))) (node (node (lf 14026940557) (lf 1008906381418037302) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1008900880974020652) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1103496267042521096) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 7453160227091591118868) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1117018060974129252) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8412670159695316156468) (lf 1531963) (lf 1531963)) (node (lf 14899888282) (lf 1103496271069052996) (lf 14899888282) (lf 14899888282)) (node (lf 3391797) (lf 6789149499130388987926) (lf 3391797) (lf 3391797))) (node (node (lf 55528357437477) (lf 8265060165114212745244) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 963872580610621498) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 8781388844198808289288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 7674611236765148987428) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 7674737337554715590692) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1053928083168247836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 963882476215304264) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999717) (lf 7305703361494888349704) (lf 16711999717) (lf 16711999717))) (node (node (lf 112709673787525) (lf 9329164328) (lf 8191291218610912624696) (lf 112709673787525)) (node (lf 3288719399) (lf 116556688949288) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 6272631652368769122316) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 112159514787912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 9150548925446248644652) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 1103490770289606676) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 7674593213570546450452) (lf 3162391) (lf 3162391))) (node (node (lf 10537361557) (lf 837755296490520604) (lf 10537361557) (lf 10537361557)) (node (lf 96114251522628260181950494) (lf 1035926878798266420) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018385) (lf 7231754255613330292744) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 8191183113528157863958) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 100064618266635) (lf 7674674288259443916838) (lf 1409392645)) (node (lf 31338833174537) (lf 98960878764072) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893214411) (lf 1035945568885194824) (lf 13893214411) (lf 13893214411)) (node (lf 1071986469458690250) (lf 7674728314962298044424) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385055) (lf 94567060717612) (lf 8191291226307494019142) (lf 385055)) (node (lf 12819226791) (lf 1117021358502264872) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 9150639020528540401750) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7453250294686092181516) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087049461892) (lf 963886877818667092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642841239) (lf 7527091336166825705524) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288983) (lf 1103496268921569316) (lf 6510288983) (lf 6510288983)) (node (lf 3490077) (lf 8191183112428646236180) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 6715425576528734748700) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 7896125297933001785398) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 7969660047360073564168) (lf 15504023779) (lf 15504023779)) (node (lf 3375437) (lf 8191291199919214952470) (lf 3375437) (lf 3375437)))) (node (node (node (lf 73735) (lf 1053928084040663068) (lf 6789194546121779052586) (lf 73735)) (node (lf 102816082649251) (lf 1026920777309929512) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 128651317035080) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 5534689831825006821388) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695919) (lf 1116991672963498036) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 7822239236948668891180) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 1117021358905032810) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 7674737324360576057356) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825393685) (lf 117656200593419) (lf 3825393685) (lf 3825393685)) (node (lf 3825655849) (lf 1035926877187407924) (lf 3825655849) (lf 3825655849)) (node (lf 136904298930391) (lf 1103486374658949176) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326251) (lf 8191327227616722354196) (lf 3326251) (lf 3326251))) (node (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 963870384271835190) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789637) (lf 7305604282303086018568) (lf 15369789637) (lf 15369789637)) (node (lf 3539285) (lf 6494001601647080685604) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79174032212100) (lf 112159246352424) (lf 7674737344151785357360) (lf 79174032212100)) (node (lf 1351106279510409228) (lf 125351037042728) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 1008918475173527628) (lf 6376005711) (lf 6376005711)) (node (lf 1941681) (lf 6124994649384040972300) (lf 1941681) (lf 1941681))) (node (node (lf 1450129) (lf 1116992772475125814) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 1116987273641525292) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 1103464381473275916) (lf 65427317907527) (lf 65427317907527)) (node (lf 3514795) (lf 6125057704176870785044) (lf 3514795) (lf 3514795))) (node (node (lf 10404224882845061103626) (lf 125352782102539) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814629402) (lf 954862085505450036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826911) (lf 1103500669249847366) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7969741119849947774998) (lf 3522869) (lf 3522869))) (node (node (lf 99517413499043) (lf 8412670146501176623132) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 1116994970222919738) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007335) (lf 7231871349203642138632) (lf 15504007335) (lf 15504007335)) (node (lf 3424615) (lf 7231916400593078714404) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155659) (lf 3457387) (lf 7010591500505180471332) (lf 155659)) (node (lf 125906229436549) (lf 8486466129995403804700) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 8265105217603160948794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 8191102041038283653128) (lf 16577781927) (lf 16577781927))) (node (node (lf 352267) (lf 123154362794024) (lf 8781623053369664536624) (lf 352267)) (node (lf 130303739125901) (lf 954875276826345512) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 9150621000632472748108) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7305586270103599759372) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 954865384912748602) (lf 1812111379) (lf 1812111379)) (node (lf 1387139475112755220) (lf 8486421102795223040044) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110882003) (lf 1103489670241091596) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178765) (lf 7231862348601457147924) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 126452293746699) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 963869284760207412) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393488019486) (lf 1103503968455868496) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3473723) (lf 7305676347593705472022) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3375481) (lf 7010528451209908797478) (lf 1335435)) (node (lf 127005875364007) (lf 94562832187432) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 1117004865827602504) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 7231952413996934955016) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 918828887084204043) (lf 7674737355146901635140) (lf 112711552966797)) (node (lf 7449468971) (lf 1117010363385823272) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 1035944470984310868) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040053) (lf 7305649320498383061004) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 126452897726536) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 8486529189186280128556) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1103483073842315286) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408153) (lf 7674611227969055965204) (lf 3408153) (lf 3408153))) (node (node (lf 2080595991) (lf 1026906483658653724) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 8264979114614571089974) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179345) (lf 5534689829625983565832) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 7305793441184017317910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 810733703893778460) (lf 8781505954281794551846) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 1026919677798285352) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15772246211) (lf 1035951066443415624) (lf 15772246211) (lf 15772246211)) (node (lf 1941739) (lf 7674737322161552801800) (lf 1941739) (lf 1941739))) (node (node (lf 1302673) (lf 98965106786356) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 810742495758942252) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 8634112177562782056544) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 7674638245168773726220) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838725143) (lf 1117009264881107028) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 8486322028001467220020) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 1103489671985922086) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 7453367392674450538516) (lf 3211559) (lf 3211559))) (node (node (lf 1302685) (lf 8412526031313100505116) (lf 1302685) (lf 1302685)) (node (lf 15235326147) (lf 918834387998048310) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 6124994647185017716744) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 7453223280784909303834) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1237127) (lf 85771236130844) (lf 7305793452179133595690) (lf 1237127)) (node (lf 8633913991695816810634) (lf 102259413696552) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724033677) (lf 8634031101774372962380) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943847) (lf 6493920523659648335884) (lf 16040943847) (lf 16040943847))) (node (node (lf 5435957261) (lf 100064618414134) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 9150404810258172526636) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 1103473177297993736) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523604031) (lf 6124994653782087483412) (lf 8523604031) (lf 8523604031))) (node (node (lf 3825377289) (lf 1053965467436007520) (lf 3825377289) (lf 3825377289)) (node (lf 8120639541) (lf 8412634130898297126964) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221012) (lf 1103503966845255736) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522861) (lf 6272631657866327261206) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 954848888547246108) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 1008906380545622070) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845)) (node (lf 3342687) (lf 7674593222366639472676) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 7674674287159932289060) (lf 548883)) (node (lf 1026919682161262724) (lf 9150593952646429409308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035941177349128326) (lf 1008908579568877626) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 7231889363602151653384) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 126452897726504) (lf 7674728341350577111096) (lf 1400971)) (node (lf 792728653582860428) (lf 1117004865827602472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 1117004866230616140) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 6051225687487578062860) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013707411) (lf 1035930178205564986) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8265096202707324796972) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1103472078591655956) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326221) (lf 8191093040436098662420) (lf 3326221) (lf 3326221))) (node (node (lf 6862900449933387776138) (lf 128651317035019) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816283967642) (lf 9150593965840568942644) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321423) (lf 5682227753418909384712) (lf 15101321423) (lf 15101321423)) (node (lf 3244351) (lf 7305703369191469744150) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597603) (lf 3473785) (lf 7969786164642314584102) (lf 1597603)) (node (lf 1035927981531652230) (lf 1008900880973791272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101460473106039095304) (lf 1026937269984591944) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1630361895557480490) (lf 7969822176946659196936) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980976582794) (lf 1008900883859898412) (lf 7969930296323065118788) (lf 7527046286980976582794)) (node (lf 11879702699) (lf 1053965465221333032) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502259728) (lf 8486511197877514797142) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 8191093036038052151308) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 9060728904) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 8634112148975479734316) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1103500666028621846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244315) (lf 7305703368091958116372) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 6641602571436743295004) (lf 6375596055) (lf 6375596055)) (node (lf 1564849) (lf 963870381587365942) (lf 1564849) (lf 1564849)) (node (lf 123709958062288) (lf 6493920521460625080328) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490121) (lf 7453376400973216923670) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000375941) (lf 85770967253020) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 98964502642728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1035953265466703944) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941733) (lf 7674755336560062316552) (lf 1941733) (lf 1941733))) (node (node (lf 1433739) (lf 963869285632622644) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 8264952087519248678956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728707) (lf 1053965466563592288) (lf 1728707) (lf 1728707)) (node (lf 16577650871) (lf 7674674273965792755724) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 116557561708628) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 9150422829054728552500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 1103503965637296166) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 7674737328758622568468) (lf 3326247) (lf 3326247))) (node (node (lf 1843357) (lf 810733703289798684) (lf 1843357) (lf 1843357)) (node (lf 14161633475) (lf 8486457137089800208438) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 7010438362724686807048) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293521) (lf 6494019610548032061466) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4899020805) (lf 98965375057960) (lf 7674674293757002055728) (lf 4899020805)) (node (lf 26941055131685) (lf 1053944574500093992) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 8486466156383682871372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 7305577262904345001996) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 963870384875814966) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 918828887084433452) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 1103489669972656136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040481) (lf 7010438369321756573716) (lf 1040481) (lf 1040481))) (node (node (lf 1261038683465875464) (lf 123154363039840) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16711622839) (lf 918833288486420532) (lf 16711622839) (lf 16711622839)) (node (lf 14966939803) (lf 1103500668712976446) (lf 14966939803) (lf 14966939803)) (node (lf 3309873) (lf 7305649325995941199894) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 85770363273244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 9150639002936354357302) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 56631493189671) (lf 7453223270889304653832) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391845) (lf 7010528450110397169700) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 7305793448880598712356) (lf 1138821)) (node (lf 56628540153895) (lf 1026906485403975708) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1053944575842664506) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 7969759126551875895304) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 8191246182614638837816) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 1026937269984591912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 963886876946251860) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 7305604284502109274124) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 1116994971498381370) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 954857687458938924) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 1103483073708097556) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 7231871355800711905300) (lf 3260687) (lf 3260687))) (node (node (lf 156132597514252) (lf 774704900767809564) (lf 156132597514252) (lf 156132597514252)) (node (lf 69823216705591) (lf 9150611980239078457396) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038111) (lf 6493884492663606050824) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 7305739397988488773654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 7231952430489609371686) (lf 1409359877)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 116556688949320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962027) (lf 7969849198544423469064) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1116987274648551468) (lf 7674755370644922777670) (lf 647185)) (node (lf 11745452199) (lf 1117018059967332392) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 1026938371241181270) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 6789167508031340363788) (lf 8121147447) (lf 8121147447))) (node (node (lf 810733704834072708) (lf 1053954470104891403) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 1053936879261270060) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1103483074781839396) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391773) (lf 7305739396888977145876) (lf 3391773) (lf 3391773))) (node (node (lf 1564831) (lf 8633850931400998748188) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 1116992771199664182) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323)) (node (lf 3260747) (lf 7674755344256643710998) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 963856091493089308) (lf 7969930279830390702118) (lf 13221666949)) (node (lf 129204361732267) (lf 954863182198259752) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495239061920104460) (lf 1117019159478976584) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676909) (lf 8781587002582412951560) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 1053941275965161483) (lf 1695879) (lf 1695879)) (node (lf 1450159) (lf 9150395803058917769260) (lf 1450159) (lf 1450159)) (node (lf 1531272257522516036) (lf 9150639028225121796196) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130777) (lf 7674728317161321299980) (lf 16712130777) (lf 16712130777))) (node (node (lf 963870386419851398) (lf 1117010364392734806) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339772813353) (lf 963869282075738164) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901705) (lf 1103496269726875696) (lf 8120901705) (lf 8120901705)) (node (lf 3195179) (lf 7969903248337021779988) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 8264961085922410414108) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 8486466144289054965814) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 7969669054559328321544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 7305793443383040573466) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605864921497911300) (lf 102263909990440) (lf 7305793455477668479024) (lf 79791760605864921497911300)) (node (lf 1351106279510458404) (lf 116553870278696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 8486511192379956658252) (lf 1695823) (lf 1695823)) (node (lf 1958097) (lf 8191020978444014092300) (lf 1958097) (lf 1958097))) (node (node (lf 1187977) (lf 1026920779659116598) (lf 1187977) (lf 1187977)) (node (lf 12550824099) (lf 1026915279751938092) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1103500665089097736) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 85231410240267290920763402) (lf 1117018059967332363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115755) (lf 8486457135990288580660) (lf 34638576115755) (lf 34638576115755)) (node (lf 14899822746) (lf 1103500669115629636) (lf 14899822746) (lf 14899822746)) (node (lf 3424565) (lf 7231871356900223533078) (lf 3424565) (lf 3424565))) (node (node (lf 55528894308389) (lf 8412634117704157593628) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276964839556) (lf 1008908577555415098) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400238163494748198) (lf 6272640657369000624136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539301) (lf 7969759141945038684196) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 7969885242734605287460) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1116978477951549468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 1008918473160097864) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040039) (lf 7453277314084833198088) (lf 2040039) (lf 2040039))) (node (node (lf 95118293082253) (lf 810742494416699403) (lf 8191327247407931654200) (lf 95118293082253)) (node (lf 4228259887) (lf 1008923970718318632) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1008922873220038740) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 6493992581253686394892) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 116557292929096) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 8412724198492798189612) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068487) (lf 1103496267847827476) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211543) (lf 7969741118750436147220) (lf 3211543) (lf 3211543))) (node (node (lf 10537361549) (lf 85766739132444) (lf 10537361549) (lf 10537361549)) (node (lf 12819325111) (lf 9150639001836842729524) (lf 12819325111) (lf 12819325111)) (node (lf 6510338137) (lf 7305541231908302716936) (lf 6510338137) (lf 6510338137)) (node (lf 3162439) (lf 8781478923887937257494) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 117656804573195) (lf 7969822193439333613606) (lf 2483134469)) (node (lf 31339370061861) (lf 918833285130780712) (lf 31339370061861) (lf 31339370061861)) (node (lf 129206509478091) (lf 1053959967663112264) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458690218) (lf 7969876220142187741192) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647199) (lf 94567329153068) (lf 8781587036667273412678) (lf 647199)) (node (lf 16040452263) (lf 128651317035048) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1053959969005453398) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7969759128750899150860) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230220957683957892) (lf 1008922873824018516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 7822239241346715402292) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 1103500666968145956) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 8781478922788425629716) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 810733699665920028) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 8265060179407863906358) (lf 6644359235) (lf 6644359235)) (node (lf 15772459235) (lf 8191020976244990836744) (lf 15772459235) (lf 15772459235)) (node (lf 3440973) (lf 8191327228716233981974) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 1116978477548142599) (lf 7453277332776530870314) (lf 188423)) (node (lf 129205167055019) (lf 1035927976698888232) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082829) (lf 136347898544200) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 5682263784414951669772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 98965107228724) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450129) (lf 7896026213243641315372) (lf 1450129) (lf 1450129)) (node (lf 1531272257522401300) (lf 1103458883646619656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007277) (lf 7969885229540465754124) (lf 2007277) (lf 2007277))) (node (node (lf 5972877333) (lf 117657073336406) (lf 5972877333) (lf 5972877333)) (node (lf 66524279136297) (lf 1053941275965325364) (lf 66524279136297) (lf 66524279136297)) (node (lf 136904298930389) (lf 1103489673193881656) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375405) (lf 8781623037976501747732) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 819740902544556060) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 8412724203990356328502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789605) (lf 7969687068957837836296) (lf 15369789605) (lf 15369789605)) (node (lf 3359063) (lf 6789149506826970382372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9664798854) (lf 116557292929064) (lf 7969885249331675054128) (lf 9664798854)) (node (lf 97318390292645) (lf 126450682888232) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8486529206778466173004) (lf 7449747535) (lf 7449747535)) (node (lf 1712305) (lf 6272568601973985820684) (lf 1712305) (lf 1712305))) (node (node (lf 1712273) (lf 100064618856502) (lf 1712273) (lf 1712273)) (node (lf 1387139475112869924) (lf 94566456295468) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232641372183) (lf 1103472078054785036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 6272631656766815633428) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 1053968763756265483) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414162721943142426) (lf 8412679166894570913844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 1103503967784779846) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 8191102048734865047574) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436579) (lf 8486457122796149047324) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 8265060181606887161914) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 7305658325498614562824) (lf 16577847527) (lf 16577847527)) (node (lf 3457383) (lf 7305703376888051138596) (lf 3457383) (lf 3457383)))))))
set_option maxRecDepth 524288 in
private def p34995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab487950ed879243b28c2c0fb230948be02690e4a18f01a48635229834248a2916c2c123391d2e033874a8b97172c018476390321d8a915c6550dc148a6078808b0156432c05451af80ce46ba913c659052148963e384ac9f7305a47dc5223837216a40e9441580d61052910d18104a1487e36d8568a43b166490dc4c90af11e4e3f287928f1f08e490d47498e9220943c7521b847a387a3ddc7950f75486650e86ed1435485e04180e504ea00fc04b5215811a06fc906521380d206d419a8150a423077415f920580d24812907c1b501bd1d5e0ee820c84a71d5c12950d3811e434a38bc27501ca4562060c717018101e6023806500f1438602590e0a41b040424880dea4171d1404d520981f201fe032807e810301340405207883e12aa902c6030455480e2d4852aa2d71e7c37f4711818245ac38846f980ba022437c91e4a3c701748f151dd80d2477240ec81d0ff548063e385a1095d47fe1dd91d4a2eb45d4060515b8546456a8fec7a10f6720d43d951fb811e0abc06f51f980ba030438888330dfe01dc00191cca3ef0b7406f51f581fa074a8f9c0690562037a8f8c425095147b60d4808523d947be07e80dea3db04248f5c32522f547a601a809a8e33030438c87e5102a198a8f1c23b23c5479623c805d077647928f3c05d23cb107c20051e3a1fe456a38ac7150181478601180dea3bf03c406f47158e2a1c0403b51dd8c12104a38dc71b0181476e374839ca3b3139c2b151d789ce15aa8eac6270875474e13782caa3a31c4406051cf84da0b328e6d15d043543fe87f82d0903b20dc40e868ea2eb45d410f479190261e423adc7e50eb5472e03381c30a22054a8e3c1a9010a471a3cec8250f3947260ef82928f531e543d451c7873205dc3c987e50e651d163a280c08e271c4c060516986f203048b48176a2e307748b851c58e021c2a127c379049d470e3788c4ca29701a48a551c1810e093a8dfc61b041d46f61d8834aa3771f443ca870ea3731bb45d051b580ca46d28dbc121024a28028dac0f700fd1bde3ad80130fca1bda8d9c2b104511d4e40c8752a33f467c66e51b180ce042c8d7c1b502a1452e158914a905720b441551ad8e3203023eac8370fa946ae3778aaea3530b9418051a7896a1a028d2c2e505fd468e3768b9ea34306f41d4519f8de2333a1bec2e7072e0df28aac0f122a9467624980de8df703bc37d519b93761bb44dc515f80ce07048af5167861e08223abc0c122ce1d5a8ccc04b21c9465e03280fb00fd46563b482d0a327076c2f88220a32320943a44701904a1c028bdc05f018245ec0a5478390761e0a8c7c0db075146063ab918105991c2641a8708a2c71a3c8b187eca2f320d43ab5175a2f21d223a6c0c101321d1638888330e0d1bee045804701511be63d480c10df61c6a37ac7450e9a1bd437c86ff0f4e45d28c6c715018145d68ba8076a3170edc06084010e2a1e8e41287a2a3131d343f287a6a30f0eec27f8406a30b012c86f5183812e0b2c3849181906a1daa024c04921c945fe048917d891a037a390c8250e4145ee3909179904a1c528bbc0c10e320b3c3b7c6f90edd45d60028400a2e719745695155811606848aa471d90661c728b8c2bd00d20cc4114473190261cc28b7c1b701bd45968b28744a2db20cc3a2472d906a1cb28b5c6f50f8e12aa3cfc8330f3d45a63969167906a1c4a03cc0ef00f11d2e08581508e471c8c409874aa2cb20cc37f51639076206a109c08f0425458637c874c900720dc401515f866605428aec74d01821be438c42138572099a105c20b0036084a8adc1db04314566165915781821da44198710a2ab013c0545153946e1bb451c5151818e453e06483a8a29b01a415e914b83ba08a28a4c069057a07741155147803a00bc1045145893616ba89bd1370f05450e355855b0db945060f381e90d491dd641b8774a27f1ab489f45018d7e0ff4280513f85d20c4a89ec6c90d4e0dbc36e513ba1de00c289cc6a70982156c09984ea8eff20ec3bf513790761dca89ac1490655207e40f868e8f031e041955133896e1a02898c7390faf20b43eb512f829205c2395c49101fe037a37ec6fd0e5544b603a85411bad44ae30f8b2a8fbf1f4c41d87dea2530484180512787160e3417b8264a24b074406f51238602448639c8777905a1dda88fc2df05ae037a88ec6730dc1446e015802d0b9d446634986e0a22f0ae41315115856e0992889c64b088611aa888c535221f12fc26b510d803200b41f7510b83c2077c1c7510987160e3c04781df05720992883c5210a320472882c10b026d440e09b802b041d440616690ff8e8a20cc3b4478b90661e2a87ec0cb01b6074a87dc06b081e1b2c20647a58f4a204c39150f980d6125487bc40f21eb17ec30286a4a1e70bac18850f181a2035c01850ef83c2078c35245278d96149c0358495081d43b60358495081943ae36d856aa1d3127c06f50e78d321a7c29450e581ee437a871c10b0271438603280f900f9437e032807c8a5b14b434d8526a1bb14a429386cb091e436e03583c1081d4366032848f081d01ee03280fb00f5435e26584cd0d461a54188820703fe00c286ac6950dc1434e15d8266a1a3079413150cf90521fbe41b87eea19b1a54865c6590dc120e641d8838a19313142638030a18f079415b8230a18b14ec25283fd0855) (ReplayFast.packedGroup 6 0xd44149530d873e0bc41c449878b6617524c1c4bf0a6613624bfc7f90fd925ce3f785d4926b13242ba4141821a063a09dc141003204ea494c98713061a9c04480830dc2193c4bf865112e6202449a87c308b20f64494530b8abe4bda984c3c9081d4c1e32b86e0a60b1a9c9485303898613a2980c5d325ff1fc440252dd8c9a1b821fbd2dd08b10fb61f6801d07ed4bf63be82fea5f71f0422b52f98f82116297bc4c309d54bd6175838e8d131f543f785d30d12135a979c4c309dd4bc61758316a5df1b3c29752ed8d9e0d32975c4c109d94ba626084ea8ebf20043af52e787ce17aa972c25b071d4b8e25085310b5d4b862df863ca5bf110c2b952dd90021ef296dc1890ae94b663cd87c8a5af170c2e08030a3ef130c2b942d585aa47da96ac133062d4b4e39e92d1824e0662967c76704f54b3612d863ea5970b6c34052c985ca0dfa963c1df04c94b1604480872585261e376898692ff0224043864f0c8e25cc4bf92c38b6a18ba960c13309d5468615c838523411cee3e0873aa57f01843d387a322c24634004821aa57b022424287eaa3bf022c8ef52bb8032082295cc3c10819207640e85f4a56f014c055439d86f20e7295ac30f00aa083a959c7090f413b1e07580e301d23b1a958c40122d745ac03b472b83721caa3d2c05f09fe207c3d2814aa55f1ab4354820ea55b171431e52aba55641fc2139076a557106c210907aa553011c05552a7822646ba952c595099215ca951c1bb0226063a950c11905d6063a94fc5e707e14a76264858d0ae54a6e08681b3033a063a94cc20b041a0bb418952558782148492a529781ce0104229809aa52b063c08d85728b9717342e54611805a043c08884150c17182c30886a49f7319d43704f578d561b8277acef502b63ee277acef502c63d5a949c08b03454a4632986e0a51f0f341e586a4a51b1ea41ff5169810e0a948b44253810e0a941bc8252a5171f8c2c55289891e103a8b2d16504314a1e1748310a50b126c20a528386360dd41d45281804a054293fc02b026d49f638287d1095d49ee33e86e0a4f3070c0a852778c96190a93ac6470dc149663239258a4e7006486f520f80ce483a938c5b30bb149be06e84baa4db16b4875526b86f206a40bb52698746037a906c2b3038a4832874c1c521d1499e09c8141021e0c42932c3b707fd19a633480dea4c713cc0a952618ca21b8292fc74f24bb1e5432f522d8382019c916525b82a600b420650e9858243a292cc5bf0c85495e3238642a4ab126c20652538bbe1a92928c2e506f5493e2298098a49b00bc107524b891e1032924c6010829491e184820ea48b19ec37052438c42082a920c02f07e148f63f5871b0dfe1ea491e523fa1de083291ec077000a0ffa91dc6a70dc148e627f814aa46f1f9433052358a22055a919c3c1082946060749180a4531c0403b52258fd64892910c3b708014606138829b2301482e1e083f2a307021c13781d9230547368e68702a30346041285207878e0f14352428d80a20a3423480aca3ff06ac3f551f18ca202b28f6c4690dc147a63bf8772a3cf0a74119917581ca00fc13a9174a3c703fc25d51d58bca1b828e8d18702a547363b782cca327013c91451878d9e0d2a1a8c28d0dc10d261a4869d06a1460e14d9220a2eb020c8c151678106482a881c061239943e60309174a1ef01ac87b483b81da481a37cc4810df120de14e91e28deb018c37a45278a4e14a241ac3c921f1093e043824e906703ac8f8482d81124752412c08923fd208e15491ec9043018c8c9481f8906461a40cc055220501f6035807c902f11ec8f34815810647a2409c05522cd01de02e807682ef02140bb421980c2086204dc08301350946043825082f302140bc417d810a05f2201c063080510060318400812f020c04b4437811210da1ffc06307fd101e0318406880b018c202417b810a05ea10ec0610439088603082208437018410d421f80c2087a0a5c05f029510d604484348873022421c40998106026221dc08908752036416881e8ffb20b43fe4729905a1ca23f8c82d0fe11cde41b87368e8720943a147eb90664742009c83300251ec6419880c8f2f20cc3d8477d8f2e1df23b3c7970ecd1d563cb87548e7f1e5c39f47db8fd61f6a3e1c7eb0f851ebe3f587ae8e7b1fac39e48079032201a3ffc8190ffd1f0640c87c08f5b20643d647f390321fca379c83b0de5200641d88008ff320ec3fc47958f2a205a3f3c7950fcd1f463ca87d08fcb1f9440a47e390261f8a3cdc8350f351d0641a87408d1f208c347481b90421a3a379c81b0d1d004e3798012a4630de40d482a50731456e030915aa3bb123c8ee51b380d246ca8a1c6c7228544560479114a22f023c88b40b1811602c2056c08b01590c563568314862f1ab418b422980d208a2224c091089108c60348230845b01a4116422b80d208aa117c069045d09ae047826a84c7023c1314265811e0992133c08f04cd434604790d084d3023c13444eb8d5613aa207c06b081d0546033815082af019c0ab415980ce0562055c08b015502a604580a8815f022c057415580ce05520a9c06702a517ae35485ea89e31aac27844ed8d5613b2274c6ab09d113be35584ee86271ab418943198d5a0c62188c6ad06211b7635386dc831f02340c7441180d61042209c06b08251036035840ca1e7)) (q (ReplayFast.packedGroup 6 0x19dc320898d049a08a40618017011e225c86f892d0c36261410b9025204609146fb492d912e24b44a588bb0052005c047802712f20fcc4a04fcfa50205bc42188cb1dc624ec4a5896d01a2033c0618029002e009c49683ef097608a47e4c4a507ae412c7d58321211d3f168048f6d06423f8a7b0c1f50bb53b8e35386e102de033c066867d07520eca761c091011a15da742cec31d1611347424ec3889e11447d54e95819e009c11448fd8122022c01480170c420fcc236867b08e5232e47e88ca928308341ed81f51fe123f6421894111f925c62ae9370928305bc06880cd0122023494e85770af21a6c9ad86dc90874dcc424816f1d2a1bc442193770dda25044b886ed0122023494e85770af2257c4b3c57d097a1f7a4a0c6ed129d210e424884291eb1f6c26b4843839e25042a788f506c21b4c0458025002e02340d1813d0d5a210c047824d20ca486c2b2495989b2206e3ed881a90871b84323896682df05bc4ac8843127a3a5637688be915f19444574ddb8baa258e3f98778927b022c04782db27012406171912891e30b8c180484382de256442186ed123523562ac92e8918b121438c48758fca46b2437c54f0da9210e940816f12b209b400b802707620eb4872884310de23547e292af127921be06780270452023c0468f611f923f3c7e88ddb064a258a421c01721ca0eb41d8886f019e009c114808f272e0dcc35688c5120223c44218e951bee09048114843812202344218875253a15e42bb8849110a12f42be87df11013a5611b82331c1523c606780270452023c7ed8feb11e2378c4b1c23b10e924063708017004e09b448048c5875a0ec4136808b06f2258c49e88c492c709cc1378ec2927b1b8400b80271203193c10648d581160234139826f1d29231675182711ff522be048808b096a11c2450c1f526f521be0e783730186005c86f86ad019e009c114938707620eb437086f111ea222448081f50c9e258a0b7d281019e030c00b80270d4e0dc486f822902de0ec41d681cf119622bc462886f127a0824450890103ea23546f4c64f0dc124060478900927b0ec40478de9261d22be1b883ad039e0ec4061801721be1a9c370893d1bd222bc37788be9bd3005c01393850cae083a49ec017004e09b41048de90dde246c44e808f127937a6047890b111224f60f989019f8a23c41bc8fe11bd208ec7fd48f19fde3d9c1928fda91db16d4126862c919f04f40d148cb91ea1bbc48048c38ab64ba2424c091011a4e220b7c0c3019a074c0b78025002e0dc409b930a82df0dc41aa832b02de239446188ed05ca0c043bd87db019a030c048808d03a64a742bc88f1097a4e42195c32b02460484465432b9092049442a416f82de009400b8371026e0d5494080cd01860244047808d120e232c17383010ee61dfc0e9929d127a1b0c0a48ee3065505be06780270452233c42682e706aa0dc442483010ef61bf44218025002e04dc06190df075a05bc03a8850919f009400b8371026e033c01382290186437c1aa88cf118a21dc17183010ef61bf41d6816f00ea240a774cee902c60c9478f416f82de36cc1928daaa72f033406181d29dd336cc0b18f429dc73ba41bc8ee2a72b1b0c89a48cf804a005c1b88137019e030c86f835525020334048808d243615dc2bc857d097a0ea417387df119e257c18083970ef63bbc6d987db02c613629c9c4bf272314e426c4959a5024e4443188fd0122023490d85770af225642be84bd0986252c3efc6c3029214e409185030fbe13629c8d38711fa4e1445d808b011a068c0e783730266486c4b6894b0a92022c04789590aca05247468f7104e63e2a9c7c4d9271b0c049c5c77d0fb93f16045808f011a3a3c7e182711f894e262618578a70f022c04681a3061e0dca9c2c08b011e0ec41475281819a4a029c1c5f90d494e063298292a6ff1fcc2e9537d83ea261a9bdc5b50ba94de6013820ca6ef1bb443353758d5a1b8290dc091011a486a8f4d1e906554dce3768900a6e31b1c36e536f856e0794115536da6d6077430d820ca6d70ac49af536980a602b29b3ca97150e0f6453b536583d607b435253638d4a07b41c75361810e0a6c8d6535f83ba08aa9aec4810776101c8fe843aa6b716a42cc5359890a0eec2f88406a6af17c420253558112120c3f55353855206c48c65351846e075c0fd458b8b3a162a9a7c1bd070a063a9a6c0fd22dd118623086e0a69703f49a4c1b901bd4d1e848842521354d1624e8412a6870abc13f934183be098a99cc06726714b0626492da9f8313049604f5f8b6a1762492c3dd07ae249277dc44f089a39b277acef51df6056c0b48fc10c4e3e2a77dcf5f02c63ba43138efa9ebf3ca43138f5ea67f39d40b18e5ca67b1a942fd83cd081d4cee6e58daf02be388a6e4c15f1b914ce6035852ca66f03fc0788e72a2d711ec20f916b08094cd601a844f01314cce21484251f594cc602a813ca65f1c1c04b532d8e1a0262995c4850c4e039c22780990e0e1e5c21c46618c4e1982994c08f0572037a993c1050212397a992c65301594c8e02c8030a643171c36686a4a63f0a940ed832504421d241cd42d985b219640508292a63b0a6c0ec826f04a14c6e28a93198376044c0ac53178936104a984c49526114c561c29116a6271b241b686dc8e771cec0cc5311851603cc056530f8522) (q (ReplayFast.packedGroup 6 0x19c03586c71f3b13242954f7f911e0dc4475806b00ce007c00a8f7f1f763e74363852b098204f40ad8f589f3b019c7dd836f206608ec1d890829eff1a9c9224e07911e23ac035806900ce14b47038f9d1efe430c7df905b06de40cc11d867f21093dfe034806720623dfc703888f06de187c29e88f312ca085c44350319c0e23ac0b18f9d80d6019c0328e591bb213e47254e0780ce23ac035852d12b5223e475806b00d2019c0328fd10a5a223c72c8e311bb2381c725832109f223bc36486dc911f23ac36e88eb1fa23e74033806b0a5a1b143649031110621e4438888f07fa414a818c069047a091482c867f20613e76033806b0a5a01a484f90971f3a410427c86dd0d8a1b247eac95311de085c4414fd181ae034c7e84fbd81ae034c0338fbd1faa44c40b18fd11f3944c67ea80d701a63f4484f4fd59f7a035c069806702c205b47df8fd1a6e216627dec0d701a6019c03293710b32396471881651bb123ae4758fbc924b0884391814a91d7035c06985990ab6143c35380c500d6019c011801f002a074c0c886e10cf61b6c9149131027a06840ce8fe10c420fcc4758fd121263e647678fd5211e00d40718109034e106c0bc891f0e6224949964fd180d601a403381611ef63eac7d8823d1fa123ae03288eb1c5948a6033806523b638b40ae8dd4a3b7059c0ad8f98a263019c0328f391b76058477b4fbd80ca1a9c03386db248a3ef284ece311f3a056c79e4fbda13a3ef40b08e5492b7256c3778950a25324bc3778922a0a701ac0348067212e3ed41909052a11304948d4877b0fb64e4a832c2f106a5418e06980c5004600540e981330dc20c6418985e50d464a64277865907e1411e32c820ca04f019443c8927204e17c48038e32a067220c0a48870a04f01a40328dfb205209047ef5007847608dc7fc4ffb91ce085c4934fef82720c627f5cfeb06b20d744354feb90e20d8c4604fe180d2019c174834e91d7008c00a83f300d2019c0328dd51c0638f419088e711d60f6c47b4fdb8c42083a7e8c41b10f13f3e14e91028deb1bd410d4fc984d60bc41c54fa5837614540a94f9f876e10641ff4f9583ae3e16155821a9f0313a409e4ee3895248a43e544ed803a008c014802f219213b275cc49d081d3a56304935e932b032c0648670930b0a84072918c92f3450411447b9886e197c3f287b892cf06c415691da92bf017c0d791ac92ab0eb41c4494f89960f44352494b821e006c176813692770a8c1104875835a052a3aec43d2549094603185f10112189c0ed82510593497c10d42518592094492e875c85930b2443a865e925b126431a83d10891246e403862a90a7214c090812513f9214e4e3812316e9211e48d8847024a214a48dc12302422322488cf091e1a13e4772490f80d208ac01380de921b16d42db8c7e90af025442b490b8982242636786a4920f0f6c26f87d90fba1fcc3be85d90d160c0a481c3db11fb16d42e948e58d0a1a1c9c748cb899215cc984852e917f0f642e948b5836e4ca2459c3db0d1122b6221847291571f0c3fa48a58d9e149243bd3010c55219e177812d062d218e2da87ed10bb2004315485b8cb2029c1494857833644c426e485580a602c2428d0252076189c821484d8b6a21162ea8843a5fa1fda237c03522cd0c7e0b78843063e245c45288e52502033c00b8027045221dc1af846f042e243c30d890d041a07d47b588e5019e033419283a9200d11be45280910116005c0478027204a3acc81d827104e640a47ef867d0cfe08342f3846f207a40dc2268904863f033c06683a9063d140e3139032863f210c472816f1d2a140c30f890f114a005c0138621121a083443b81f5042e3f7c18f8fe08a0705bc74a884311ca4a0406880cf019a140c36e86c512aa243c1d4891b122219c432e88448a07210c426890b02de3a54472928101a2030c01480170a0624248a18907120623f448283ef09763f22281c53110862394361885110aa140c424890690ab15f47614503897e022c04685030fc21f5426c811f034521464219397109b23940b78091011a073c4b8884d121221442af8857120d21460b7897112123a54472928101a2033c06686dd0d8a255448786710752246c488865d029221167d28f9f063a3e02421c16f119624b40e7884312e23a5442888ad108a1b744aa8855116921164228091011a157c4558857897e1f7c2be857690ab189494080d1019e033436288b30ce20ea445f865d072e3e948448321208d21460b78e95039e4a0406780cd011e24ec428885d049a0ea4433839710c521464b88857018602440148025002e023c92c895510b61b742af88550272214486f83f302920f6c7788dd1128b059c7ca493b82de252c49d824d128a25544a786dc92ab0244047869924ad253e048808d0b5215da4a2c971012202344aa88490aee15e44b3894492970e5c4248971012202342bb857912be259c4a7493b9d2a4a0406780cd011e0ea443148bb82464e4a431d0271f0a0c848314843925a073c465884302de22ec43188af0122023c49d8095130a09344c6925912f224ec06780cd011600a400b884912960fd41d4899507ba0e5c7684985a502033c066808b011e3adc73f831f07523ae2496c849125925063559260925b210c7718fcf119605bc048808b0ca211c432888bb019e024404780270cfe) (ReplayFast.packedGroup 6 0x3d3c33f8f2f1f2f08ec7cb486b8946008c00a80210836497c9228f4925fa0fc47eb886b1e153f5e0348f1d046e3f5a97ec0691e3a168c2f38f0b046e3e5a92fc023002a1aac35483f31a354976251925d1e72345c922525d8946154c92e8d65248a426a92ec5a300d615ac27386ab248a428684990278836423a7ebc5a31f2f1bc444944a38b4601ac0329027094638a4214887f212a3e5c8eb8f369f2f409c032806b094638a403384a782b63e5a251c4a324ba10942149027094a168c03585691afa42a4370865100d601a48288023002a0fc42f3901f046e21f2251d25d084a10a481384a3094e13cc97e85a301a60314035806900ce008c00a81d3033a0eb46f4925f0d561b8432883f11f4e412485088231fad37a63548de8a5fb49742128429204e168c0358067261e056c6958fb31f4e15ac27092fca61f409c92e84290b4601ac47c8f531a3a3d44283856b25fb4bf42f186e0a5fb1aac011801509de4a06370865107e1497e0358023002a15ac1f990a8a4bb154c035902700ca39240348dff00ce374c25184a70b46034c062856909e6074c1d68e35035a0c9415488231bba067c0ce8d9f1b6e020c082917aa23b19640538474a08f13842b05027882e107c20e84a3094a168c0328fdb1c7e409c0328cef1c82168c261856909e6411c2bc90638dc2414e06b80231bb1411e0328cef00d237f42b78e3b077610d43da87a326b24474721502780ca105c20f841d0ad638fa7fdc3bb08693f6e01180151fb60fcc3548e309fb7381c7ab4fd583f2176a718c6e11c0f008c00a86510bc60fc26ecc6510c8e11226c9c87f1c5125860088003256124fe2d985d2911f10947d3487f883e1094845486ba08e1b822d1c5a3111e1a9c035806700ca007c00a86db10fe4964435813d22521b847de88f9127e251420b8e2902ba374a4a2c06700ca389c0ae8dd0927f10940ad894491f301ac47c841f084a3d1247cc06b00ca23de6db84171b6921ae2d186db111e035c069855b0b3244a4435806700ca107c20b8e311bb239040ae84e71b7d21fe2d186db111e01ac033887f11ee23e420f8425127e059c0b08ef309ce3e9a49fc06b00ce3e5c845815b09ce3cda47cc5a310fe156c36d86a700d6019c00a802111ce24840a486211c0e3e5c37090630c3e19cc33e820f204d23de2d1887f0db6223c06980c500d601a4033806511ee37fc6fd8dc702ba36ac27381d31bfa04cc20b88c706b2239a47bc5a310fe156c47b88e7127e248247bc5a310fe156c36d888f00d6019447b84a512c224fc474861f0ca223e41fe8e2926ea3faa49fc149127d258630f8fd4927f168c2ad80d701a6019c03285991bb123de47989511fb6221a43fc5a30db6019c0328023002a23dc3108d9307e621fc4798923127e414c4b0487f8b46008c00a888f0c420fcc36d8ffb10f2019c032887110fe222c829c3db1c4e0c846e84ffb8c421a9c30f8023002a0fcc03580651ff60d7410b8e271c52105c4934ffb91ce129493088e89fb7019c032814906ba37326c9c88f11ee18842d186db004600541f98d9311ce21e410b861f124d364e035841f084a422c6c9816100d6019c7d3841f1c0d364e01180151ff523de2d186db111e1a9c034806711ee13cc6c98fdb20a605847bb90979f7a1b82829c0690046005481b8ffb8c420fca7edc0eb01a60314035806900ce109401d88e71fb63dd481c815b08f60edc78a83ff03a606843d081911d661c249274fdb80761094075806b00d2019c0b0835d1ef201dc23d83b71fa31bfc3cf83fe9b2701a4032806b00ce007c00a8dff1bf6371c23d815d1b5604f409c81a10322364c9ba80e71f7a37f420b83b70082114c1ff8fbfa56602627dec023002a178c1f94e0791ce0d7443c48f78ac6168a435c06b00ce019484b8e4b02c23ed22d1c62111ee21ac2d18069002a00847de8371041e381c7f483b1048240ba703c23704760ec480248f79c0e21e2460c12509bd21ae70385a300ca39647e88fbf00ce01946eb801f002a44f41b888c1206621ac829813d10fe04946de48c186e244f403480651c0a019c6eb801500423fec1078df30466388c1d58e37064a23040fb88f69c0f168c4478e071f7e3f6a703c06b00ca396420f90c08b47168c443853d1c0e1b1c44145a38b460dc47de52598d920db47f045a3a4b2223c353806b00ca00540108621041e168c20e84291bda08cc93d8e1ca4b349644474f6589f23d9292cd2290b47168c491502b80d601a40328dff1fcb3f94120902aa45301ac0348065083a10a46ff5163860244c64b185d29ff718747fd50c3846608dc71150859086261a7edc0d701a601ac0338f9d0b313dfe11d81691e01381e4438fdb0a7a414c44148eb9b96057c6d7488f9c0e3efc44788eb00d2019c032801f002a00841b783711efe42147028f7d0c42083c7f4815b1e3e04f41d89053205e09048195085803e005482c9053027a416e034806700ca416c6e381691dcd416e034806502c6057c6d5503185c607dc2d989870d82458a7bfc8eb1c0e3efc7bf903120a6416682c89510aa6248282cc53d0a82248a829c06b00ce13042955031a06215342a48922a06324fc2a9891e9fb7221c2a4887e9f7f035c06986c70b313dfe447837106de23ac0338065002a00847bf8dd71ca63efc819867f1c4608cc7ed8df29f7f)))) (q (q (ReplayFast.packedGroup 6 0x1fa67ed841b083e34ac85880670fd249147d547e980ea1fa484d83268fd3107c20d8fdb0fd234ae92f92451e911fa620f841b1fb6008485887e9211e34ac9b986e12032194c4094d2b864e107c20d8fdb00ce3eac0d780692096423c8588487077a016c00f80150ab204e409e830f203208dc370819d034219f47ec8ed71d8e41e40428275053a45624b7c1d70431254e03580670d3e1a6429749518fba1df418343bf877e38a4213908a877f108420c8e26877b0c9c2be933900d2019c0328021217a254c84b932d077a0efc24389511c46394c6eb8e0501da0a7420b84ff1c7e20fc9c0895f1be645840eb823304320c941d68e3692a315f499c85af20b10efe03580650afa4ce40338e471c92374c2ce84f70b5e25421ded0970afa4ce403580671a560efc1de84291f6241f427b9388877b01ac1df857d004242ec83f842521524e041de85af12dd34ae84b857d0042106c210841f215e420c9c090210b5e3b824a9cd2b12a610848ea4d2b80d601a469593879a924912695c06b00ce4e1c6959244a70f42f44a9806b270e4aac6aa8e30a70f254c11d83270afa4ce49c3806b1afa49128eac41b23aa49129c4c23b11054e1e27b8882a6ef019467b86e092a71fa4193857d267201ac03380651b6e369c6de84ff083236d482c806500d236ac0358db70046005425a867707e2370430d8952a17b42f433f932d80d64cb49bb8f5108523d3a9bbc421083e3d62996c06b00ca4cb46db509b89fe220a4a9c5f112a5425e035909726ee108420f909aa6ef42542149092a17b42c493d4f5d9afa109c6b944a39af610946b943279eba128c19390bca4bb076c881522b83f248a618391e792c6176a85ec41b0842475492290bca3ab383c6bb50bd8842106c20f8d851c6242ba251c3271eba01ac03384a3217a10a40b18fb0a17b01ac85d8d7d084a38c485444a39eba0c9c25185ab21794306162823b205542f603590c11afe10a492290bc9ebb0c9c03580651eba47547248e47084638e4032806b19e238c28eac06523aa33dc72984171c6238fa8eac065083a106471e806519ea38c284bc06b00ca38a4717841d1c593d761938f5d1c1e49127e7c7410ed53d76922806b00ca33dc678841919dd3d6e1198fce9c1f008c00a86ab0d520fca193c4a31eba0c9c2d3806519f24912193cf5d064e01940118015212e383c72a84171eb63902707c5a90945094623d806523aa383c151867320a619f47218e3b04a2386a8eac0d50042194c3238264a163007c00a86ad0d5604f2855ce4f08a2368a84bc0651eba01ac25185a91c953d762518f5d0836109403590970b4e35fc922509780d616a485e4f5d864e3d742514f5b89ce3d6a7aec023002a3d7427383f307de4196354922a9ebb01ac7ae841f0b5242aa7aec5ad0b5242c27adc3f307de19548ea4f538d9e41924b7c0d3018a01ac0e981910342479c76f44a38946168c4b2c96910831bb44b743bf80d601a48289229209d0ef680f842920390c9e1de832700d601946db84a310810ef6193806b00ca36dc1de8f4f085201ac7a985a91ea10ef603583271a3a4912193c3270836128c1de83bf24be49121dfc41b24be107c1df8f48908301d444343bf8046005401083bf1e16179c10690cb07e10efe0348f1d046e221a1dec3270842107c1de8f5d0b5a3d6a1dec5ab0b523d62193c065077a0c9c2d1855d1b7a10641df8db4864f0ef40328dbf0946019419384191b6a0efc2ab8968877f019467088d5212d0c9e279806519c236f4283850f064e23542d38dbb212e23e2193c06500d236ac0338da71b62016c420896924ba36ec47c847b077e4ddc9c38dc1064e17b433c8daf00ca01a46d588870c4608cc2f38da8864f21041938964a6ef019407683b11b5d0efe03380651b4e06b41d68db2864f019419380691b56019c6d38ce100b64e1c0078dc105c24e0a1dec0651b7e0ef42d190590ad236f21dec06526ed0c9e03280691b560aac14e8dc10cf236ba007d18d0f46101c00783bf077a45ec1939384a70f17c4155918d0f46101c00783bf077a45ec1938323270b1b543798826a6ef16a42d5932d9b7a10746dd525d8cf6019467086e08947166c251486ba48a391a3a9c7790ea6091a3f4c67b24b91ca667585a5a48a38b2251c86b0946154c2d287e90e5205ca95ac69f0d3214aa92ed2b523ab007c00a937502793e5e3d7883090d7128c92e886b1f2e4754996841b0b4615ac35591d7248a4dce06980c500d2412c0e983b10342064483c91e71dad4cb62d1856b0d56035c06980c500d64cb485e81d30dc20674829921ca65b168c2b592b58d5649128eac86b1f2e168c92e856b0d56128c01092b5083647542d1856b0d5601ac922901ca56b21ac7cb85a30ad61aac8eb84a3265a21ac7cb85a324ba15ac35592b4a65b491480c52b5804247568ea92b49f2f1bc47cb52fd8f661d1a770c06920ae0a7411b80d3018a074c0c881a122ea3b827cbcf970842106c435925d0946168c034802126e6260497e9377265a4e062f392b4a6ef42bc33b90b4a6e701a4010861b256a4cb6449930fa61e08dc12090570cfe40ba987cfe9204208ec33f9004a5fb108403485f11a9a491482b4f978aa63e5a7ebc6ef13213e5e25185a300d601a485d90510cfe3e5c83f4f2f8eea0c1a435c4a30b4621ac034806b1e32) (ReplayFast.packedGroup 6 0x2586175838a8deb258437a4f6383ae08d410c493b83b624ea7aec3dd1ebd05ae0b58da69eb70f741ed8a749ea731641ec8c889da703bc9544eb584fe3a1e2f38e5583be0832726c4c30ae9392e0df81409c8b1a949038e438b9200c2720c3c1249538d61dc844d086938c61c783a89c23180475c4e0f83ca44526eec2a9063a43e2151cfe504760a8a4d3c9a71bba26bc0fb89b29bbb07cc0fa89c6934f265c4d381f91331253e00e83c3129e0ba47c04d2782160cbc0a8496784b60a424a9c6990d261a7c8a08945856208aa447c05301511fa66de81611df11e6e21184530082039c23d83b70fd23e7c3d087a30f361f2c1ef854909511fa621184530082039c29c853d07be4b6425447438a7214f433ac5431939169603f90e50196007420641778be23e12007c00f02ee169433a841b248a019c7078d288ceb019c032800f02ee338c3708e071da5169600781770b4a381c0bb800f0b4a383c37045a580ce41fc20d841f1f550c9e2d682858d560946353856a801f09440ad8fdb0b4a094414283270b5a094408f82850b4a3f6c193888f00d6019c2d4800f06471a54348852e801f01940bb8fdb0b4a094414283270b52003c72084171ca9003e12882850b4a3f6c9308327023e223c46a86db0dc2003c34e86cb039e211c18b85e50c45003e0bb8fdb0cea019433e87e9053a251484b808301ca19cc0bb8fdb0cea06bc1288105090e047c14285a5064e223c279917b064616a44a980650db614c4035806900b61d0c30c85f1001e26024a2c0c5002a4c92447c6db25e6159a193c6db0ad2047c36d83270ad521ae0eb8f5a907f08242f5483da3821d6c9b047439cae105c721467580d2019484d8dfc8c63020c0448eb48b4b09440ad825102be019467b81770b4a38fc20b92451ca516967039376850b0944032817700ce0a146e68d27083e49148ed428584a2056c142806519d609440bb8945082e1692142c06504a2056c6758e3082ef09440358067050a129c0bb8251050a056c035806702d23eca0bbc83d1c1e0944142867500d6019c922883f0c62056c0398fb11f1e3dbc1d68fa10e863a1c4358177033e041c7b1474380ce01ac034815b1ef200dc062805b010609d444781910242488c9a88fb50e8611f49a9488f853a45d20bbc06700d601a47bc829d1c1e49147d880c500b60054435819f02ee3d8c3998731010a06a43b780c108f20b347d7826d08c602b2435c0c5002a47b4055417780ce01ac06a80210322067c7b181a924d605dc7c3837504c60a1c370483f9c1e008c00a85e7250120f61428251107a056c0358067111e3ec241ec06b248a1aac9368f5c8ceb01ac93d8e0f0cfe128a318d0c100d640ac151c2371ffd0a16032806b04a238a4142806b00ca0a8c72480671ba60414678886b00ca01ac0338dd3075a38d40d680691bfe0ec470e829d064a18c4076867522f6208c0418ddd033e367a33ac06500d633c423c90631c8918c6034806b00ca37fc0338dd301a6031400f922303a6392c1d883ad0b5a06bc70e8e351c8e0a74076832508fa208c8bd8ddd107a20fc7a9818e85470194035806702be374a142c25100ca01ac82c8e47050a39242118e3900d60194678811f0dc24bdc7de428580ca01ac82c8e47050a09440338dd3020a38a46788149028e16a472586db0dc2194c23e806900d601946ff90a105460a741558e1d0cea3932151d0a500d201ac0328dff01aa016c01080c1231a1cc43c8919105463844131826506ea18c4726817d12ce37741c28e34a14b035403580650042021c0448e111c8a18cc13250a1818a01ac032801501ce47c46cf42a383b60a8c11085ed0c9e188a82cc28500ca01ac0338dd30b5616b472584f71c910a16032806b050a38a27ecc6b5105e1b527a7c6d51f2e10b2142c4f300ca01ac82c921f1c91094614282510cf63d3c37043bd8ad615a4193c4c109dd09461428fdb00d601941288e291c4e105c7164251864e15f403382851fb63f641de80d304a203140e9806b0db643ac2b484e3026614bc3678372a137105c70150979b46105c6ce47e99c36105c7104251850a3f6c1de832700d6019c032805b0b361fa47a782511c72374c6db85ad0dc206bc723919308fa367c04180e708a619f470e829d244909467a7806700ca425c6e881af0b5a1b841288e3ca12f16b41db8417090e3d3c032805b1fb241fc0d784ff0dc2464c6d1867d1c42425c3d484070be219cc72b509781060a74072871aa0ff019c0328dd12033105c6ea4fd980ca23e46dd4f4f80ca007c00a86ad0d5604f46704ed380ce01946718dd1082e49146ea47e9850a3f6c035806900ca37fc6fe84171c0601940348ce724890a1603580690fd23b4c2128285270e413a142c7e9050a01ac7a78d1d0dc13d3e85886e09dc343542774d2b8d9614ba142ced3084a1fa403580211dc23d3c69581db03ae19ec835828520393d3e035867b1e9d3b8676984251fb601ac33d90a09a573b4c21287e900d619f433d907d047634aa76bc275013534ae06a80c500d60054010867b0c8e1944329867320a6099405690b7217e41ac6958edc9da71fa47ed806b1ae61b840358069209219f483b823b1da50a1614288129da701ac034904901aa031400a80210cfa191c32886530ce6414c83b8265015a42b485290671da6076c695c6272301)) (q (ReplayFast.packedGroup 6 0x12c1028059223a12d4053829703e21b8488c83b30d4e1a441aa862321d618641fc8f4f226e305c8588d251825305e60b8d25824a349289bd2c9226e46927a7c6a71e9e45a4858c5b5216145ae97f862ea2d31a9c5c48d05148e2d6c03a8cf69e9f2e845258b5f171a2e7c5ca83db0a8a01d43588f4ea22b00840ef82d5052d43460c490cda19a15d2860c3fd0be542f61ed911080b7016c7e950b784d60354018506b87fa3d42834c6ef17413f4e86a85749a230d6c478405b80b610f47e98d109a4b348c68c86e91a493f4e37086910d4e15c421e809103a241ac033806b0a5e3f4a406c80d10093f4e25a85670b5d344668884b50366063c015801f04d647ec4154d1da3462e8202dcfd300b6416468e906892cb33143768cc288df303c3768c0c80b71b8402d843d012211bc4b284b720d511be12c818d00b63f4c21e8441012211d44b2906b08de00c24b2c6a712c942c631790ada5fe1752682c5450a8e314a67ed121060d25464a884de80b7016c6888cfd1fa6416468e867f1a0941a616d8d04a0c7079415b826a9a3b006c00c826b01b2063a688c0c9018e09ac015818e8a6715142a38533188133f621e805b19f9341614b8d0183be083a67ec09120c60abc834405b9fa610f4220809104da06341c3838504b21b8402d906b006212dc23a846f80b20b7616e829680b71a44353844b002a019c034813f06a611bc22e90ad216201ac034806500b633f44238d231a32346c6888d1d19c206c402082a9090e038c8b34cfd80d2019c6828cfb19fa34040938325109542b646f86ed11b111be034806700ca016c22590ad108e11ba858c6f1128d11be6918d1f1a323444670847d01ce06c4154846ea15b337c67d815b19f93f4e0508fd2a14b3274850c6ed193d426e3768a10a12f2e3c83fc6ed172141ae12a818b01bd41a604886810576418e135802120bf06cc06f50598d521b82815c68d060120ae15d86808e7320ac39c50078366063a800c6b10d6e2d2a7f9c5450a8e2d827e9c1b303a53b8e0758ee28f7312143dc4fcd80b24a7a7e3c1a922d1094e0d482529f3f193c7cf4985810626127e1c0ed05a13e9603093529f4306b498f458b88fa162a76bc0eb22d51e960d787a4873b0a941ce4611893a184241dc47f10751be607586f8906f03a441b49678c9a259a01fc03f1dad3b1611e90069d7b06ac0be490b8d56242a75ac03926a13abe24493569d53039c9274ea785664d323efc4bf0fbd3a8e0dc935a849f0a94127482d890a20b2412c481104920861538820903f018c40f4e9f83ce3e8274ec0591d6938d623c8e349d3306d40a94e9782263e9240ac0e310293a3e175838892a7192497049318bfa254a458c2b721a121b63198465050e18c2434d06b20d2106c70a475f8ca6191c32886310ebe032c70980ae8ebf194c32386510c621124709801d016118c631880b90159011e32388b1008e020c04486530c9e21b43af820b1d511d7e327865310d102ee22484c3078613ba023c86d0ca622c43af844b0106021c3278047019618c4224802f003a24c2023c0471162020c043886d0ca6193c10580ba9263084405dc8691d39011e43686530ebe112c36f80b9248a011a05cc01b003a02ce13280dd0891011e86f886d0ca61d7c22580b3005e011c22480dd04cd02ce43686531c1e193c458875f089602cc05d80b90106099410880dd05760abc22483c910d23aac7538eb11b223a6c74f841f0be208ec37a404790da011c32988b10ebe112c0428083005e077c2248499092a3a5c7558ea71d6236447578e8f083e0e1475186e912613a5e327886910d93a4e2f886f4916321b445880f10ca61d7c327844b015a01440578869010a02240cf8fc69c3f06242bb48b190da1d7c2258e1f01961124017801d0ca618c4436875f089602c432782111161387e3af844b0ca602bc056801b003a014422480dd04ca22c2709c189125315d4351838e91630214043864f10d2067c7e1486990d207dc0f988b0911b021404392c88c6303240658265005e1122023c86d0ca6193c4948047041619f404380891fe6020c75e864f0ebe194c225905f0c6203bc709824110d118c6041808701123af40428fd3033e02ba023c92910da194c70780470192099400d81df0cfa193c0448083111a18c470f8ea8911b193c3af844b010a0224077888d0161011e43686531c1e24a432780470cfa082c04180891d5218c43278e1f9d8a08cc4344def893e0aec06f40479c1e193c3af844b010a022405780ad0036011c0288265055e22360cf8fcd1f8e37bc434c88d03f221a26f7ce1f1bde08ec8004e1f846608dc70f492990da1d7c329844b010a020c0438497089200bc00e83d1079215bc4948e931d2303c40564929810a020c707826904ca032415c82bb015a0e2c74c8e971d221a742f8861912513f9624d850d25713f6e0fc827a926f0624726493383ba08a23afc64f0ebe1944499475f8ca21d7a453d2cf10151d7e3298083010e229c32381f9126e09ec3af92c491af0bc41a548d3824a4e4a452c7f10ba9227e45291b090db194c44f864f11a6191c46b92c5100a1fc42da85d503ea21b27dec2b1045d1d460fa8247130e1fbc3a84fb5805600641074faf8216006401692e907e53e86196822c9f3f194497483ec9f0f07741164f8581d21bd27b7c6a3069d) (q (ReplayFast.packedGroup 6 0xfde1fb8e13107e115c50286ed2701115e41f845719561bb49c34457a0b220fc1fb804b08662fc44e093470b6a4e640fc93a7012a22943b087bf100a09f422b862b058a128432d8680a753014405853a7a47631a29ccd23b16292fc6376930d16fa2c5c6528bd10b6a07e4422c2e306b6211241fc3f71c2620fc5f88a1d0dda4be25f8d05900960fdc709883f17e210cc9cc93a1274e4ea49d585b503f23d743f688010c561b8c1058d410dc14eae91d8a14a7534c3450b89df03f20b8c7ae87f70efa049418253a7a47627e29d2c6e30c554e8691d89b8a733384c376930d137627ec50b89df03f20b8c1ad938f90863d72964c6ed13992fc64e786ed216120fe82c804b07ee20fc5d0843317e24b249968095271e48ec66b538f87ba4e42996d23b16694b2691d8c8a97e3049c3768c8d19b24c341ee8bf097432e84376932c907f416441f4b3196721bbc5914929967249ac598483f80960fdc41f939908664e3c09380912742025496486e1247624a434b935712ea062c1c483a103a20ebc02d80dea7430fdc9d085b503f24c3491d8bc527470b8c6ed8304a74348ec641539f87b630a29cec1f7145d4e6e1ab8a38a733012c1fb883f08664e3c093930d24762b9c49482e302ea4e4c18093978ef61cf40ca539386ae28da9c8c12708b21efc3e287d70e7e137496884bd02ea15d29c7c1270dda4e249c7809527224b260fc83dd25914e46093930d17d624a468892d382ea4b4c3bd538f990a4c342da81f91bb64dda9c4c6ed024e2cb4586930d0b6a0f7457491311a2120fe82c883ea4d716dc32e862a907f20fc025843324762e5c5b68ad707ba025422c87bf0fe23d748dfc1f5149941fe04a8458919f1bc483f483f809610cc31885b50dda2b645b7809507ba116493587be8c631bb45cc40b3816602e431888ce87ef0fdc41f91bf05b24e0691d8a02a37f1bb416c8a04907f0fdc02580b3107e092c21988a7237e4e049c3d23b19514e061258433268e4b0c405876724762c54634937383f2025413d5347a476328a8dfc4330096092c059883f07ee229c4e0d23b16f5229e4e088a70dda32aa453c6ed18d62c5c4538ca493831bb45be43f7809602cc41f824b08660fdc16c89c1237e4be691d8a1aa37f0b64858923b237d4a064d38f5c93eb27ec37789f4a37f27e450a91bf137142c691d89cc93830b641fb804b016620fc4e086ed1439270612584332162270284dc6f1213542c637086950aea062437689bb13f646fc50b49c184961b8434a8575031227021fbc04b016620fc05c86310496064409f90b107ee049c940934697e32cdc5f8809525f21de29a3d23b0dc22cd49a38c8a97e32cdc9b98bf0a503049c2199280a6ef2c345e3937383f20b8c182535b98f61bbc647535799b61bbc661535398ea1bbc642528184961b849a98695258615d4405817525014d4e91d86e11656320c9a3c09519f50fde1fb932da4762e7a1fbc43324762b5c5cb83f716d942c6318824b086642c409393470dda2cdc9968c8ca6a30bc41cf838aa68f049c12586ed268e4b0c405873f0dc21a542ba934d82ea06529a3cb2d190a4cb604a932599f61b82858d1b921621bb45b78b9907ef02541ee83f7258542c656890b11591233e0c488cea37f16d41ee92c303f24bfc2ec48a783f2025445392c2816700ac01680b2907f02e48df802f07a20f0c41f51bf889243c40f681df07de17aa2cfc0510155012e02582d90b3e46fa990c96306094c7e3fa87f70efa1f6c96cd2d906094b8624685aea37f0b6c02d829105261124028802f0156032407a92cb237e19c296cc68d09b94b3e3ed84dea5933d748f0c8ab08b1167e025859f2476095416d805b08920f3c8f090a5a14a1bbc3788cac8b3f48ec82c859ea4bf1bbc666459f80960b642cf82db00b61124016801d078604fc9648cd7173e322c92f8a1aa5931bb466c8ba1191a497c50e459f84aa012c2cf86e10d2a47862ba818b23c14aa626f92e308a94a7e961880b25031cfc0ca51e181220b6c02d81d123c21122935c7f10ba5167e02582d905b6016c224802d003a0f0c09f926b24da167c0938f41943e1bbc507459f88920f0c12584330b3e330c63d8cd107ba3d343738f41070a0f3c2ba459f8dde336c64792c307ba20147a687d70b3e137a936cba30dde2e3a935c6f10dda2e4463e8a11198a497e1ee81271a361b8202dc48d00b5493e268818d0ae9443e1ee910e938327044e390b187ba42c290fc2f1264147c61e4849508910b660c48fd2814b1a5c370404b80961b84354843d01221b8416d82d90d2a1a5c14882930aea0e24052818b0742037c010820ea3db1174981489f913e14b28edc6cb0c31470600e83c32381475640287f111f94706277810d026d468e016801d0279460640392c2a2d700741075169899600c2896c55d223b1b1c29251158fb61fd2875c82921a31dd43ea83010d1a1362866c149225942de26686a4a16316d47a7d16b0ba5349609189cc982f13340a692ee982703b43884205a68e38ba0c1c4b100b71264340404b80b6029c21e84410496024486890cd02ea061c0c1804b222a09ac85b82b9055e0a5c0f88059223a12d41d98355040a44dc60286ef180508165be86ef16e5012e0488441087a434483180a7049610cc0ba81870306445413590b705720abc15d829700aa) (ReplayFast.packedGroup 6 0x25361ac854d120d20fe328864f190202549c883d718a1203609386510c9e194c5848b29166e0f743768b3511522b9457d83590a9a23c49c584de88af1944327865316d62e5456a809507ba0fb409d81231cd9115622b8455101a20fc0fc83dd1eba1fd43fb87db0efa049496c483f901a115c02586530ca202cc327883f142e1bb450a88a913b227a417183d710a615341ac890da71a137a41fc80d08ae115402586530866049c04a939107ae2434376894d1152187c327883f03e629f241fc64f189e20fc5d9494d8c9e314a486c04b08ae11544068433012a4e441eb864f18a9203622a84570096194c32880b323e2193c40689f713f616d40fc86ed13ea27e445489e513a20f6c17186bd1ebe1fb437984bd097e44b44f9480d88ae115402586530ca202cc3278433024e253440685b503f221dc1ed890d136a1b149d7820b0ef204ec40393a51e1d26d63768c26936712fc379490d8ca2194c48688a91756308c41fc2e3107e49aa486c6ed0ca2309a406d1f108664d4c3768c8311522f0417186bd1366187c486880d18fd26ce25e84bf225a31b24a6c6510c9e32140fc939f10ef049c98f8f5e8faf17543dfc7ed0fee20043be92c323f64dda22ac4570096194c32880b308aa1efc4dd86ed0c3e26e23e0d2cf0fe91efe3df87d707ba012c32986510166115c22a924f20a61b7c21988770dda250c30f81270ca62cc4573939311e21de43bd87c10fb64aa248dc6e3123521de219804b0f7e115c329865101661154927864f20a61b7c4a18ae910ee049c9c48d11049646043bc48778c3e2ce23ebc04b0ca61944059845708aa2c34376861f16151efe02586530ca202cc22b84550c9e2cb4376912a88ab19448f8864f0ca610cc3df87d708aa26d44a689ba88ab0f743298433024e21dc377897b0fda1fd440087c30fb649ac22a84df25c62c824bdc3dd11f921de09386510c9e194c2198877167222a4574897b0fee1df49cd88f092f73d744a3c1f7147122a6178930d073e1b241b78e0f069521de1ee85b52712092c7a747d78ca2194c5838b0d24d620143f8890315dd1efe328864f0ca62c1459689b3164e049c93588050fae1bb45958af707ae444426f84dd163214c425e911c88af012c3298651016610cc43b87bf08ae273c376861f1399115e219804b0ca6193c32880b310ee1efc454845708661efc3288b6f0dda187c5b648a997321bb430f8b968f7f193c32988a9128e1efc4e789c9129b49ac40287f125011efe1ee809508b21efc3de87f110023d740fa8a4f24d629224a3c8a90ca22dbc5b4926b100a1fc44818b52915319443278b6717322e4c4e3926b012a20243e188a892871b340489351261a15c405c9365243e00c243bc877009502ce0598e12923f1b241b7834a91930f742e948bd96de1bb45b648a988b20f5c5ad48778ca2193c329843315a22b2456c83dd10ee187c3768ad690ef194c3278ad10b6a45cc43b48a5900a1ff42f948658ef21fcc4c3404ba0b2012a1fbc5b70cba430216cc00f123d012e16c83f7087a012c91d89430122219445e88a911921bb40fc88a51951250e91d90a4914b12d404884330b6a4dec3f688010c56196c34086ed128e2292464c4b512864eaa454c4b511524eaa45ec4b511924eaa432c4b5012210cc5be8cab129a2c5c65288a503f216d4856868090b30b8c17f482b92c60c1a406c80d24d50b6682c83f7087a1104025809110560b644bd885910ca4e8445e90b090cb25ec25a86ed0dc207440e48865274d25ee91d8951a1363d0245ec1f925f212d404884330b6a4dec3f687f710021d9c315865b0d020b1413e809308ea0fcc00a88a490b312d442c93aa914b072488f482b87ee10f402580911ae2049c4528951268e4cb40fc882b24762fbc37082e30d2a22f4182482ba476262466e86ef261a4d444158ccc92a31bb4378897b166e333c0fc84b50b5e14c41b38950a53f383c46b51258276343a452c04b07ee35c4093843d012222949a3929f276207e49d184b50b5e14c489284df09b20f5425e868d08ea15d4182809325a54e8e91d85b5024e4ecc37793a317c94ece2da93a317e54ec69d8923b096a22dc9d5d3ab0dc14e9e34b93a6a76348ec598529f88664a7a9d7c307060a0d5434686dd0a62136488a85d4a75b16d46ed51258fb21f743f9873f224a3d7a4a8c127060e25443bd83d50e7a11d49ccc09303354a7e093930d26a2092c0ba929ea68f10f4048923b268d4d369c688d2a68f4d5c4ba93ac914b049c21e80910dda1bc44bd88a5268e07e49a650ad8cb642b4315534d8b6a049c6ed8d11060e0d94532534795d21b846888695117b1dec2ba873d269922962da86f10dda10f404888bd03f222942198805258647ee125930c917b22f48fd8b2492f725ec9d68cc4a24b066c1ea809308e935c65d0843d012210cc9a385b5275e35c4315880b0e7e0644370923b0d2a15d40ba8d25032935c69d793990dc61b94370923b1ae2236493683a1074644929d7c6ed0de2237c5c893ad8dc212d49d5c1d10d2e07249d3c0df223e0e8434082bb07114e6691d8ba2a70f12d42d753818d460e428fdd30d26a220ae25a81d1031647ec41580dea68f2e6491d86ed172d45ce8b98ad89087210c2ec4bf188b222ac2ec49c187ba02549c8483f900a1ddc1824457812a0f7422c88ab11f9))))) (q (q (q (ReplayFast.packedGroup 6 0x154c61a4f4181b612ea787c54d16b13b6608b81549d23132c3524e1388660f542354d71a2120c42688c13d193d211617181f31089336e2be85a299b3327c02981a299a7383c1988388999304949a64cc5892e1122009c0130f320f82650c61b1995327e74881a287df006c01783ee990f15242a68c4a9903155464f47498e920e62631d1b121b915462a88b61171e15145bd455198c63fcc2a88b5498c72d642a58b728f7f03343df4743892e166233ac00f118d07be01081ef04ba037a299c6750a6615543a18c948ceb19d46408c628ceb19d46484c818a6e152c61c4c6d896e11c2633c08d004e24a2631cc4b0a6a32c25f8cf9b1c5e056c79d4bd382a60d225e0c38b071a023c5b44b93811a023c1c64b8d8a86155c61c4b6985ee0be40184b37811a4a4a599c6b50d6e2f4a49bc3c308911f5e260855b09d11efe06c81c5224d1166986839f253d012e02586ab0fae11642af873ba48a16ba22cc04b0d564a44261857502ea24dc3188d1d2432116459b86ed166911664a086ab0dc2193c599843303f21efc3768c5b19160f6409080950e7611623dfccdd191a025409083670f7e0c1a599ccd90dda335a594d069171918c602586310fae157c2d7848d23da112426183c309d11f5e02584c30aea062c49b91c10fae112406581d295cb07e49ce4add805a007409b4a198d9a17243524a0b9c1e0e22112c69f0d3608924a1c9290d3a18644a68e0f057a0e32494c38f07160ae413248a586b60d9452e4225844a18623ebc94100951d7e35083888c63012c3558433126e1b84329864f0ca218c43af8b97139a2db456b85b5012a1f5c1ec8b608faf46fc5f8475f8c62012c49b875f12a21aac370864f126e28542da8653137207e450f865113f2414c927843313da2ca41ec85590bb228243fb87d70efa28644a189dd0f030b8c1ac82fe8ebf18c402586ab0dc219443278653249e1d7c50587810d561b843298651161616d4829843315fa0f64452894315ce4e4c090913111e122961ec85b5260224a23c0c04b0c62493c35586e10ca6193c32884c30aea1d7c505817503f216d435586e10ca2193c8298653098610cc59488a512861e0404a8bf107b2246c5db47818b6a130c5e282e30d7a2b24402862b26b61b942ac8c7106b20524572878095931ddc3f8830515921762452c5b515ba02544528bf124d60f6462b4add984e321c9ad87d70ab231c2505c4c30aea1aac37086510c9e414c3298175249e10cc5958c83012a22949358cd312862fa448dc2e302420d648918198914b202c404873f0f862b723ebc6bb0b6a197493583fd11491d7e2198b39191e336c0fc80950b6a2fc439cc3d918bd18c602589370e7218c437689ce8c631ce402586ab0dc2193c21986310dda16d4328865316de2b6404a8b6307b2478445f473980961ce437686ab0dc219443278937142e27ec2da909b165227bc2988559117e282c3f983671fb11ce602584c30aea062c35586e10ca2193c3af90530ca605d4927893708661bb448d8b290a6215640a9873912862ccc2da87d716d22bfc57488bf0242258c6884b69898602540fc8bf107aa0f642778c43177204dc0a489f71cf51f5e2da8b0d03f204843eb4b33990a2cb45f58095024234443dfd12103311ce639c85b50f7e2da45998aff0d6622fc1b390cf0da92da62da809503f22fc47a986b306ce1b5457288288f7f322458681f902421efc4c34739990a335459686b3012a04841b387390da9246e35586e10ca2193c3298433123616d43788c7d164a02540fc8bf116cf0f646264b29898613a497b83c3160f015c1f84aef8d961a92572c4c315c920ae4158f5e95cb1fbc3ba8f5f15920c1a56ec09508b20664564c3d5023e13ba509cddb060d1ce639c8198940333449358cc893fb1b3472247fd900a1ff42fa49f78986016402a84ee93eb194491d49f38db640224f5cc99161e4df454a49db83f227660f98a96938f194c96549c18fe64df24dbc4bf11eb0f6c48188f50fe921de1ee8876936b0eb4734494d8452186248dccdb114f1bc4662485d824a1362422c35705fd210e2a283db09ad20fe96489ce901b317c3dec6ef18951b8e467926c8d1301641f9445787ba1a2222ad19f0dda497a059c0f101510296052838e8097115402586510c9e1d7c32980b308ae1b8c5898c671402328404a83ed186604ec8db83d91cd91b8e22b804b0ca6194405984550c9e1b8c4f88a05136227f40fc85b50dda280c45489d313ce0b8c1ec835910851b8e22b804b0ca61944059845523e2193c3af84330dc61ef440681f9107e025409d81210416398241fc80d03f216d4328865318d222a45dd82e302420d646ed8300901b16d4328864f0ca62c5c5808b1507da2bc445483d915ba04ec171812106b20c047a6891b0ef11ef6328864f0ca6318c5888ca3012a22a45e683ed185e04ec42982e306b239b47378301082e4bec3bc46e388ae115402586510c9e194c21986ed194a2c5c2da81f90dc64c344228bd08dc7092c45344578096194c32880b308aa193c3af843315962d945bc89c316fa2dd404a85b507da2d541ec84591db21ef4371885c88ab012c328864f0ebe194c21980b308aa115c50e8a13139626dc0fc86ed143622a48db89db129a27aa22bc6510ca6115c093880d107e07e44e08c8d0dda322c4548bc3184a) (ReplayFast.packedGroup 6 0x4ece0a6834ea59349b496453b18d361a7408e46138c261a929d7c05702794eae26583d29d231b3c7484277849a09da9d3c58d1269082602a8208a74b01d421653a3948228f41eb8a3ea7430f9426284eea713199c31f50b78d9642da859c08d011e0e3a830d0b321453ade82e8fed04ea3ada7fbc09127113b260e2838a9d7f3afc8308ec904e6401275fcff704de09d475f4ff79d5a09c47fb539da4da24228dbc4910b3142ce85986e92169061e0c391b692131324484539b855e098a9c9c24d06f53d060638f40a72306ec0a94ea980823aa29c7c1df04d12fc63f48bf0a70b1bb49c2538d86ba0d8c5a452bb85d60c4a3f4c7e902ce05746eb508180564aea82ad0551ca208ec8405389878600c29c2c36706d2293a9bbc2db052d4d8e52786ed14994d4e65686ed190d4d369678ad6a68f0d3c1a581c102a541c67179071047640fa39cc2a50e714cb615e822a8e871d0c2bc473986f21ce2980c2c10ce14b2e24d840e82ff05fc0da811c96734b2c59c52fb85d224228e8d1d1069141f67109079083641f2971c4d1030e4b8c97cccc50af14b8e2b985750892061c878521f8dde29ea7a1d21f1e854876366926d0d492f960f98be49d8b48746f38ec51fbd2e362aa8b8ca5b707cc8d252d9869e4b4e08b86a4a59f2d3c1268b9ea59733741268c188a0f141c28790eea5931b3c85b52c18c8619ac13152a9825200c294fc2ed05de00c2936c2f324d94a4e4ca8680a5030cbc352454595fa2c8c2a28b14a4f3036c207525f8a161a9290ed25f243949b617a80309e9f124425d4c9d801e21e25d2c2bf04551a168d28ba489af1a1426b4c87990e3d3c64e526990ce0c5c1768030a4bf09041198dfaa49f04cc18c4cd18d9e133417a86a4995b32b4640d24f19012b26564908c995b317c656854519a1493e2a585471899487e7d1815b1c6d3f662a48fd8a43b40a47628e18a4331bb449751ed8d92471a8f0c10f02221a928e3c2f5069546fe36d908e84a7076c1295123894a448a8dbc4d10ae9448e1eb8545215d44261d09268992b32542a6853918813eae2a7855715e1325664a854118693e9e8f382fe9ebf0d845a54dd19f56374420f8fa69c8714ac93c85249c3f16d445f4d71831215e2633c05907e12d9e0fc81f7146d2b26227908e94030f04208462b8b6a18aa4d9c00f125525b60a48f9a92cb20a436a43a387ba0e8a4a1c0751be5241e0928906914b06b49124805839e04c23dfc3572021165e3d987c8839b319c09881891252073401080df087a163c70f43a387b6309a0f7c3d91ec104c60988de903de165c4b242f7914a0d845a241ef8de204c42cb8de926ad04c62cb845502620e8c17b81ef05e20b844a186ed164a2f9c4a081f906b631f45b385959ebe0bfa098c2f70b2e07bc1758b8f0d460e8c59182e10b6a07e4564880512d225b40c492db0f7e15e42ca8433136618ac500865b02610e8e4a183a305ee07bc178869705c2165c37690a5164a2f9c93081f906b64e3c63e494383de0bac2cb86e28e73041c8e342f78de21ce2098c2f105f20bdc3508131006210240ce89428e730e8c0f782f105d6165c39c49b389de068c23180ba83df26cc0f74bf386e60eca599c6cb0d4a1d762e38e4283df165c22a83a30b2e07bc2a790a483df16d41d1875d17e606240f793510f7e2ccc25e86ed1ae22f9a3aec75d0dda44224d9c1ef136544265f991bf172141661f184ee8ebb2fcc2cb83a30eba2e3a7aec4c109de323e02c83f118f700bc1064bf38de231ea39cc6ef0d562fcc5d18cdd16720b8c1ac85b503f20bfc3bc87f324c2176439c8c8e999b1fc43bb830705fe047c345912309dd31ee63d81ef98ce06248848929071e383c0f74c7b93660e8a5f2c0751bcd26ce26187be8ebb04cc18b818922110e8e2cb8de926ae165c8db91bf074633345918b8f0b6a07e43ae86a30d2e1a8417b82f124c231ec7ae81890af21fb421991f110022804315865b12851d762cb83a3237e2e3c8db8597164607e466685b512da33440c4875d26a20e3c884892918f62f9470781ef1eba0b8c35e8cb113661fb21d1c59720b22cc20f7c189071e07b41c583a3258216540e581eea0b346dc8df859720b20b8434b82f10dc6115437781f917e649849ad8f5d0fee1df417f8357158141668df8189125241643aec189071e24a40f68e0f07160e8c8848c67039649840f786950eba1efa8eac2c504ed47063288474a37f0bac0c4896122120eb487951b78b2e42928cfd1bb095146063cb8706a2e7475488e483d853620f2898c0ed054245626b8c2e306b64e124a3c1f9128d165e6b889f50b2d4456171835919913d7e4b18f5e9a230f741ed8c1e8b2f22a4353818922621b1c96084c90b2a165c90e911505f20544688424980ea092240dc81b09b9282e1788a0b11ad44c60c487bf0d4624a426189f520b144b63d787f49a231b1c8f884490a5600742ad8d109ae30bac1b88d71033a0c4a4a3c94715b144ae0ad8f92a2470f542ec511d8b6a18b288ad36312511efe0c492db0af21efc3a1511183f23f5413d87670fed43760fc884c8e4f1dd439350cf842e17d2860c4dd222a23f2858c1f910b142b690383f0a0d344542ed5059803600ac6884d7185d60dc46b85053809e04f27f9c62121493f662a9853d185530e62a6853918713d4e06585989e9f)) (q (ReplayFast.packedGroup 6 0x14542f68e771cea1ba40d886630b161f8c40854898be20edc2448406a407480c29753838bfe4e0aa43d4871c7e107c8575487882e106c7295485862244fca41c0550271520628985090d49147e28c851f228133fe69e8d3908a633fa598cb3128ff1bb46e4c6f1164936b66e48dac9d0351fc139826f1d0151fe73d82711ed126c693692ec935f51fc4d88125135d51fe090812315953d2677d8f489eab51fc7aa84511ce551fe229844d1ce1185624e8ba50c2a00bc20a547d8c32188aa3dc01d081d515ea2b8d84a8f31bc4555547787724f5a09fc04f027d51d6a3a84aa87eb014c35486ab07e94f5e22693d70c4e51d63e487b3086d51ce02b813e87eb0f0c1fa53d7889a4f5aa38c08b28ce0a52a23d1bb095519860299446854f0a9c33049ff93fe04944e4546f824a048c4e7546d8d4218dc718546b8232063a577c4c115dd2cde0998b36a8d30254093819aa8cf005c013820ea8c709cc1388f0088b7025422d4d97a8c6519c6c8826f1b2d519e13882731bc93826048808f24ad37de6fb86271c11519627383f2a5eb023c04692f4a8c736546f182751c151d4e3a9830285f700bc01682fa899f00b426794018af250042b95461806206345e0545f887a163c2b9545d8dda32da21fc43f0c79516e35394598d56159aa2bc41f1af951560c88fbea8a70b6c105545181d603a46ab544f9a7a19fc69a421d83ae08dc10e5445942e07dc4d6524d948a2e240fa8ace963f016492683f295cb2b9458f81f3155522ae22d88ab0bb5428634582fe93b7276c35486ab214228aa4edc6a90d56276a850c1f7162134960fa8aca990f321c2a785550d5634940e790a09a4b321c2a785570d561ab4692812116a9349635589e6990f1a9c3558d25039e321a692d4450d4e1ab42a781251a49513621384291ae9512e14e821aa8930aaca148f948f331e7c3cc43f588c60fd27dfc0e712ae113c7df4d05824e27b22a8c3d916c9151635686a70d561544354854503f2328c6828cc2a88f1aa4355920aa88b1a9c35586ad16f604845015443940604944e65441824a2d828abc0ed22ad1d2615483250e92087aa1fc6cd06a50dfe172824d06fd098612d82610419433e36090cea87b07dc1ab82e3109950ee15e914d0452079c18854398a1a43b24bcc2bd12f10706355834b069e070496c890b02a5392e2bc8e4b0ae550de6f884212039490600d9240a86b013c058412b809e00c409580b0a86703dc0e95431884a41ea964c3e709d13f3e964803085bb127c16e4ec9837e3b22165c21705ce0ca20fdc05d00be018c6e941d981d20a6c0ec803904de09041658fcf03f550be46a8559285b015c274437b872e0b9c1bd542b80ae04da9acc5c526b150a613a80e52201509e25a846aa84b199c9565423857a08a2749c4891d25038e0718076a8430aec135541f891e104aa0ec0ff0b5d506e00e90dea8332adc52681f9146d505e0f981f5172d2b86a0b8b4503e62b82a0bc1f703ea2b0aa0ac22f04560cdc8a04f8f9f26372c2108f8ea82700a41f85411821205e2a07d36504c54a560de8385252950360f29204a8171bb4554540987e200b409b540785521faa49bc48d126d5016329865115fa02546135403831e4ff600c93fca80306fc0c753ff8386055a545ca8b012a28ca8abc2a122ae3f0a9fec02d07e14fee017802d05f6481a9fcc47f04ea44c29fbc087053609bc8ac5321a6423f529fac29b05a12836326923a93af275c4d2821714194fce0f282b704514fc636286c7045e03640ab539182264e429f7c495079210529f6c20b0eae4fae174836b00aa0c4a9f4c00b0022440a9f3c4c10a514f961e18cc4924719244914665891619929f1c65305214f862218578a7bf042c0aa53dd857e08ba970c58f25c215ca9edc12711e14f6607491cd00ed4f5e23c84aa8423016410843d18d3e15d42bc83d119894f56351869d0a514f4e86484e88b0b161406053d1899a14aa9e7c36b227d4f361b59286a78716d43f98807278617529e5c0591fed4f260338bc1022600c27c2c29d1f094f1e12f8255026145f60d9808d01fe45f29e2c0ed09551c5602e8714a47345041164fd78c12436a4b4c0ed059a12ac3e8877092b7023c15b80de92af12041dd83fe83db099c13181ed0c7924be0d79238924716fc31f48ff81d201da46fc8410de2237a479c5c52599237e4ad884112d215fc46f892f001e0d8c44c48cd90821bc446648d98c721122466c923108223cc46c88cd0b4615fc46f48f39246210447f800f11e6168c497c9210afe24ba47fc923108223fc4ab86c911de0d5c441857f1131255e4c8857f12ad25a642088ff8b463f5a477c8ef0afe23fa491c6c711a32344479cfd7108123463788840910f25fc2fb4841910e21040078922908323cc420896924b223429e1d11d03e2092c14853c18d561a94271831691a30d8c4684fe18d9a3f82479c35d11e54e26966825b0ebd4b3632692cc974b18545d24fc385423f0a1cec1a907394d663239388a5cf1954973403f81ca00fa456c64b1159253e0858e98879f0f3c4a748c581122312774c15b1dd13dfe11b8f7ea31317c49ac9189043d443602b910d02714efe09391a8a77b0bbc189519d81fe467216ec2b52695027e04f82dca77718fc4588618a773022c0488472a76f02340488578a76b053429592cb0a51) (q (ReplayFast.packedGroup 6 0x1840428117022a184c081802b19f61a942e2860d1cca0de49939205a40a0302993c115022600b4245847f091239dc7398e6f220e492a902c73102f918361c5826a868f044c72f8085022e04543098cfb264e0c6c1a38341066a1a947358e690352538c737806329c218342e28e79240a418c2448e6506f25274a72d1ad0f2648c2a4ed0631cca006400f80250e22038477d80df21be39cc2468d8d1ce252743138a6ea9c74c9c08a811719f60d1c352802b0c1e08aa30bc60f0c2e1a9286cc43b06ea4362a70c02b04554c9e01582288c274c9c14c802b04524c9c3098e79055a39ac1a083311cba39a4a6fc16129a1481617a811306820e2a309d327053200ac902460d8c1a184aa6eccfb2705529e26894a6a64f398c14e8e67055247e61d78e6a918b1c440a9451f82a639720f3c8c519f6147c73b81e703d2520473a81e5005e006c2078e791cca032c24a8e710c8a189ca59859d08524a7462448c5805e1042112c2f3044a2862153c089118a46b42f687e526de0a9c73248ff847623fa3c8c5ed0f21462e8c58e630cfe5264733518b876e122420c85ed08021e8c03185310762399c07482411cc24cfc8b883351cd64fcca4794a11cc92e9620b918a8f2317c49b78e628e23538438894dd1ce64c9c73780db084a39b486d86010f2239e2388d4dd1ce61c4423e81b91ced1c46a6e8e731df61c445d28e63034a46d40d981b71b1a397c7358085055247e411d87911cce19e473c4efb81d65342388c5ed264e39bca6e8e73174a398c03081a501b6537c2079309078239c40448efb0e21537e5d28e630552537a993d4e3264d499620b9264a9c75374739847b174a398c8da81b3037206dc6c68e5f1cee39ac07584ff10455376a6e94e19b1a031c03f54df836e39aaa6ec79129b719dc73c54d981d219fc73354d7a6ca09aaa6ac0e929a346d46c64ba5a36a2e92a5ec60904552e965d28e790f2236325d2d4d103ba079473281e7174a06cc0db8e5f072239ac1bc8679144b39947308e67051e09bc5124ba5974a4c9e0da8e5c974b0364a6a831b236a36343c880751cf252f40d981b903ba4d7c9938e77174a17b4737892f09fe121c39287a90809535606380d90452006c0ee90df1b1a1e44a5e8e78a9a71ba473b54d181b24812a5ece61048252f2a67c3cb09dd1e46a68805d036a06cc0dc81b71cba397c73b8e6b0f22398ca6782ad0dd202140d280db0e36208c3ca84f309fe198c73785ed0825534624594391cee070c99f54398912122c2428e6f1cee50e4738479180be1e44a67c0e901d6530c7334791836e39ac15681b91cee1ba424581b31cbe02140d280d901821c6c3c887950cc617b4117936f06360e7473254cd8016399420385ed26dd532e9f980871cc9532618d8228a98f03ac38a54c5893a1052a61c67f1ce5483e07e920e886f11e41dc8436a98311ec33b8e72a97f143475154bd8cf2399a9b0c5ed297239cc15b8e650562399c15f8e7900be0a649b087e50cc652ee06e80d90dd239dc2d58598a9730adc73280870562399c15f8e7900be0a64076847f0e361c4c3ca872d0cbe198c31386e91ce239dc2b78e5f264e52d61bc817ca91739e423f80ed0bda0a6406e84f32916397402f81ad296e398c15b8e6526c21f9433186e91cee1434a5a54b7835a017c1928925231a45ec8c8800d0441249600380091249522e204948aa96b163497b8e750c3e4d4aa59d0df1b1952c672e94af868239aa969c11525a552b60a88e5c901f13cc27f880ea95706bc0d58e5d254e397aa54ce5d02c239a2a53c6390af14366312826a80f701ec86c40f980ca03e406f54a5883e108473985a71ce9528e15f81e50c724a4413254a1810e0a948c6549f88f611e423f8e6f1ce239e430093eea93b09144988e66a647481c991549782da472c73a540d85320a6c14e82a11cca398ca068e78859b399c12080ed05424dbc166826f1cc916062c084aea7eb03dc99b8d8d0ee2090401c87b0901f056472e47b181d601da3b8c41f082e36349178e6c8b43525c73181dd01da1ec43e387950ee2203c3d187e50912018c20f84af0b0217b49b7935f1cca0af49b08e6b035a39742d0822d066a39a22d0c24527e9160620f8489102e479420285a11ce216041648e768ed7189c14d931d04de45e43b582cea9370ee40408e6ca4bb021c92e5499846608ec7308d8d230b525c8c28e72a92f5244a4ad1991b19524e2f884890f464644200801102ed524607682ab0476107c749493788ba24da98ac45d1cd9460e14e8061220646b48ac81d503b61f941368e650cbe4c5488b8625070224a2230c1b1035239dc2b78e5e859311ec230880f0f621e8c3e38401278a0ed400883b708960b247364461834a0a8423d865f0c4a118420087a30f964f142258cc50ade00b472f81a9034e39ac72e834102a1118667d83b5076e33142308e6c8593125c04882a108f633142b786251cbe3f340d481a71cc239ac72e91831cc617c411982c8a307019c0d280ed057a0d0406f948f01ee39a46c6824523064fcc73245a1876e39b400583b5054203b423d80630e3646b438887d10f2a1d6c22584af0b42197c2f685f11cc63f34730931d26de39922d0c44b077639c41da8625198a168473b548fa35e044c72f81a9291b0eb4735407b803a01eaa45c2ad08fe103420784f30a42) (ReplayFast.packedGroup 6 0x184c1298d8d00ba12249024253816e0324939407d816e032400c8253047652646c6807d1cdd094ea6a82531cee122c1a34589a9aa17c443591851cc10d1e07c80610226397c0428613231a1e8c8d691610e220d1c73785f102ee43e4008831b080e13cc0ab4347816e037408b8115005a33ec87b4253805a094c23f84891ce620447374253a9aa534407c80610226397c0428613231a02dc06e802d0e22094c73785f1292643e4210831b246a39d2129c521081903e605b80dd0192044c72f8117022a184c016801f004a02d40d581a91cee39ac87491b51d4e0af473c8d8d1cce398c11d80f91cde3a4ca48841b294a39cc7368f4f08ba15e207cccfb01f102de0898e5f022e04540168cfb04a6182c73780b7035639dc07cc52121ea105205bc025003e1c4412980df266e162473c920f1cce11fc07c80e1016e39ac1a38e630226397c042863723052046290924a8c6f182c7378253005a17b4207460b8b1239e407c8025003e1c4412980df068e398c30980e1236a4cdc3b88e931b19162607c8025003e1c4412980df016e39ac1a38e630226045c08a802d19f63d8c86c8e710c16162440886a50c6e51b4732831b029a456c3a387b312a516263888113022a02dc7358f63294e1622305ccfb0e22044c08a8117016e39ac7b190d91ce217b43058ebd1cdd436631a86390b121a927b1c253016e39ac08b811519f64e0c9804ebd81f2009400f871104a6037c07083471cc6184c24091b5266e1dc437a8d8c92a718942e2843b298a0eec73740f984a6045c08a802d19f603e487b8e6e81f300943888253016e39ac1a38e631d7a39e4a4c8e6701f2254a75ec3471cc619e4733823b29a116261a28e3084a702dc73583471cc601840898e5f0c2600940658477087216241298e6f1d7a39e4916849f093239cc73b8e7103561dc49aa92009d7b5264733920912a7363411e882d875639a2129c589068e398c21c82531cca11dc06580b71cd601840898e5f010a184c24d8495093a39dc7388e7903561c6c3dd882d2936363411e823b1cd20eac73345898226045c2c48e6f093612542bd458992a639cc1a38e630872094c7328477016e39ac03081131cbe021430981030e22162473c849f1cee06ac06091ad0e62458475e928322b516260ed84770226397c309801902ee17c43a7925d0f5206ac2c48e770776125c73849538872094c7328477019602dc73583471cc6044c72f8613004a123c91684911cde39e473b85f10356497221ccefb1ce646d4a6c8d8c84a711dc05b8e6b068e398c0898e5f0c26094c0d58e77093e126c24891b51cf239bc7398d8d0be21dc437a823d1cd20ccca47425388ee0d1c73180610226397c0428613018246b438d87310fca1eec1298e790872125473785f112a63abe312865e92a7040c015826b0b170dd40be45898196205ca5944398226397c042861308ee0d1c731806101821cc438d87bb04a639e48c687a30196040c00c802b1ce210e413583751d7a39dc24d84911cde39cc2f891e5296510e67388477010a184c030871b0f7618944a98477005a006421d84390772112c1f88e6c84a711dc081802b093a127c24c8e6f1cee39c475e83bb21b102de1a38e6300c2044c72f8085022a184c081802b072606a405b82610b161cc41298477093a127c24c871b1cde39dc73887bb1d7a0eec1bc85890875094e05b8117022a33ec9c18025003e1c4406f858b0e6202dc13081131cbe06a41c983471cc6045c08a8103005a00ac4088eaf1ce2094c30694b51cc93abe01680b71d5e1edc73782610226397c042861303520d1c7318061022a045c012801f0e22037c408871b0f760eec338862508753abe08981170ae9094e03086250c72094c7324811902239dc2438e6f1bbb24d4a6248118e2233ec3db8e6f08f639cc40884811ce1204625b84b9125a1a9429185988f6f1484a62458b816e09840898e5f03520d1c7318061010a045c08a8613005a33ec060858b1cee1edc23d84791cde39c4290860b27dd1ede05b81131cbe06a40428613068e398c03082610182009400f871108ee199699b80de8b1733ec2438e6f0c163ae2130c01f004a1c440708efb01be124c73940b78226397c0d48393068e398c08a86130206007c012802b0e2239e413080e11df6037c739848f092212347378e771ce217c437480b710221edc33288250b1318943068e64816f3bec73984911cee02dc39887e302f216240c8859b21f9098673c81131cbe06a41a38e6300c202143099327220e03048c687e30f460984279858b1cde17c4a448eaf080e39b40089103245e01d46c6458b89e6044c72f81a9005a148428a8e771cea1ba42c592891ce509860898e5f010a184c0d483471cc6018488391ad0fca458401682611cee37742f884111cdd37763748393068e398c08a81130c2600ac38886650c4a1834732893b0636055a130c3471cc601840898e5f010a184c0d49107235a458401692851cde17c41308e69063a37747b19499047a39847338339a1c23632130d3ff068e398c2f880610226397c0428613035246b48b08393022e045400c802b19f60c6c19c893b044243e43528e6503ae52647e48e611cce16fc1309342a20f0454089848b0912121473b8e6f1ce2441c9f753278e224c9c36586cd02ad4c9e73c81131cbe06a41c983471cc6)))) (q (q (ReplayFast.packedGroup 6 0x1c472e81af09fe184c0818331124a45ea159c1771cce01c472e83211059076e10e8e6f00e2397408182af05663994735832503b624ba130c1771cce01c472e81af043a39bc27f861302060ad4130817d087245ea0bec07d1cbe00ac04380891cca05f4738417782ee5342135c6392841094e2f89499016d05dea6a80711cba06bc10e8e6f09fe01f472f8613005608ec05b85f11cf205dc04380891cca39c415d817d8c720634135417780e2397430981af02c239a410e8e6f09fe040c391917a816f4afc9f4840680fb05dc73c821d1cde53041298e6b0732399c03e871129aa01c472e81a7010a017c30981030e261cb405b831b0b160ea205bc085016e398c0388e5d034e0e6473394d502fa17b44358e610c2643e411d949484a70e6473380b71cc601c472e832504a50e660bb8e79003e009438882b504c247bc0bb8e7900e239740d38085043a39bc02f861308ee126424f84930e3639c473b8e730f5210ea0bec1771cf201c472e81a7010a0874737805f0c26399ca6a83990e361ea40be8499093e124c7388e771ce610ee1dd84ff0ee20ffa0bec0711cba1c440ba81771cf201f40be831b016e398c1928e6b004a007c06f802d003226541d48b69294e0e3a1ccc0711cba02dc731817d064a39ac18d807d02ee39e40ba821d1cde00b400c801f004a1c4423b848101be39c44ca863907522da4718417d80fa0874737801f004a1c440be8e6729aa05dc73c80711cba069c042821d1cde184c081917b09e613fc27c8e771cea0e4624f8ea284a701f4a6a81771cf201c472e81a7010a0874737805f0c2600ac12987130f6e0e643d98e6506ea09ac31286391ce20eec21d4253843a39bc00f80250e2205f623b847b0cc901f60bb8e79016e398c0388e5d034e040c16082bb1cd639941bc807d02f905de05b8e6300e239740d38085043a39bc30985f1091205dc1298e6729aa16241c88d8d064a1ccc735425382ee087473780b71cc601c472e81a702060abc1598e651cd60de41928253104105de10e8e6f016e398c2f880711cba05dca6a83310872399a0bbc21d1cde122405b8e630be201c472e81a7010a017c30991ad0e3645843d48391091a399ca4c817700220524203448d80e2397405b8e63072210e61908e69064a0eac7354391843a39bc24480711cba069c309808500be1c6c3d491ad22c202dc73185f121f20884a4c801103ae399c2008e6100ea0ce2198c21d1cde01c472e8103003e009438880e11df6037c7398491091a39dc3d28e70816f00ac19880b729aa251473340b782ea0cc41c8802b08720adc15e8e651cd602dc3db4439866253821c8c21d1cde01c401584891cf20afc11882f509a20472198c02b07220af411483311cd201c4a6f8e5c872310e473585fd0c060e4410e8e6f1cf212240388175276239740d380850c26040c0168019003e00940158cfb22f613cc27c8e7509ee399c8d982f5243a0d3486486db0acd13de0388e5d0bda39ac3018e790722017c10e8e6f0912069c3098085235a1e4c081917b09e613dc01587b71cca0e641ba826304da0874737848900e239740d3808500be184c8bb439980e2397404281a70c26017c8d6879307311ede0388e5d010a069c309805f29c913de0d382b72972399473994bb07390e4610e8e6f1cf212240388e5d034e021402f861302060c6c07c8e6729aa4fcc3898e650e5a52d210ec4f71cc601c472e839104391cce15982b91cce3994a6a823b24b913de30484f68e470c94a46410180e2397400f80250e2248340808e6b23e60c9473144f7805a103c10e831b00e2397401580dd0462398c1c8c325064226d4735421d80e239743098103005a0e4423b849b092a123c73b8e711ce606bc0448efb22f613cc2088391093639dc0388e5d08ee06bc2478e731df6040c30984951ce202248bd84f71cea13cc02f91ad22c2032c00c85ed21be36340b08e690c121b6c73185671276087c10e84c71cca08ec73084ef1d3a399a1c8c3910c6f39cc30bccfb24890e46016840d0c2e39dc8da83911b19185e77d802d081e17b420684cd09e601c472e8613020633ec0d7847d22f602144928e5f1cc6046430b460b847623fc0018218872301c41a3c50d267d076e391893a81f30ac401594c8816f0c6c116407d8e661e4c192923080e300b408980711cf201f405b8e6f0f6e377205bc0b700e239e415f8e63068e0aec732801901920ad4733841522b60c6c3888157016e01c473c82bf1cc60aec73281db0c26006406482b51cce105403081131cbe0b04735837929aa04541c880f9010a045c081802b19f628940be87330e621d6c060824f090e09b473b820d0a46494a20ac23b29650d1e05b80711cf2044c72f82c11cd60aec732837901f2040c129c2530e8d01f60388e79022e0454a6e407181f202dc0898e5f010a045c08a861319f601f473382b1068e01c420a90f51cdd1056731806109121c4c77d94c280e30d1c3a380b700fa399c1588e6300c2044c72f82af1cca076c07c80850c26441c38984151cde05dc90480711b19105605b80dd005a103a1a3c1131cbe02dc03e8e67056639ac1578e6506f203e408182538e5a05f203ec0b701ba045c08a802d005633ec03e8e6304a639bc30b8415029a08b2129c1030226397c05b807d1cc60af473582b71cca0de407c94d5010a) (ReplayFast.packedGroup 6 0x5de0ee80590bce3e1c311820f05d20db4189407d8202079c15f8e7909120af4735829909a253548da8d8d00ba39b401d841b044639c403e86ff00ee09041228e611cd23e1c19a81770db6397420381ad29a60a9a111d1b51b1a39b420d803b0202079c15f8e7909120adc7328087057a39ac14c84d1044609041228e611cd205dc36d85ad0779088ea6a91b51b1a118438a410183ce0afc73c8489056e399404382bd1cd60a64067806909a253548da8d8d0bda181c2fe822704460e5473885811cda00ec1db841b02024ac22c0d359126d0e5673c84891cca021c16291b51b1a10cc31383bb0c8a04045308a81083639b41ca8e61051e13f61378a34872b53548da8d8d00ba002c67d80590bce4c8c107820d05d609b4537839522b104062f6848929aa46d46c6805d00161c4467d8241048a398473482b51cda106c8c584011cea1e8c080918d035a3972203c5a707790ad602c85e7248e4c8a0f3c06909a253548da8d8d00ba1c4467d81e71ce645fc738808909fa39bc15a84810776090412286771cc239a473c935f22e224cc19a832d066e0a842f685fd1cd6397435281ad231a1e8c2008407103e108420d84f31cee39d473694a50db6411a27ec1e71ce601a4388848f01be00a43049288856b079c73980690e2210cc15a8e770922256c06f8e650cee39e431386770cf6190444842b583ce39cc268800b0e2219dc73c82b5054253548da8d8d00ba4af43b482a105a10ad615981af2959079e26891b51b1a33ec0f38e6f08f60ad42f686030c0e17f473c82a1059a00cc12082451cc239a42d0917112660cd43318e6b065a397437486a5035a39dc37c856d1ce100cea6a91b51b1a10ec0198005007600e440b8e6d1cc21e9c2f381dd0ede473c10642cd88f646d46c6841f29aa1bfc382879f0fa2160215ac1e71cde134416291b51b1a1c449af8e610072090421d87030ede0b3411582b5121d13ee14d91d283cf18240f386090e22127448744f79cd60c94a5644d188ee399a249d48f1cd112369b5914b0c364fb223bccfb24f510ee20f87b0887349f43d84415890a1094a3b4399a28208aa1bbc00b11890ce63d1926307fd0cc623d841724410ad673c84991ce2127c73b8771077602240ea80631df611dc0058711042a07740f28e611cca0a6c13782b5235a463441e875b0f464c741ff84010c52203c27e84fb09fe207472e8377295d0ad6a5582b3835e06c4a5841e783ce52f2158c03901c201dc120822181fa399a10ec29d00161c4438091910c164cfc0edc31b02a105f6a6a84ae82ef39d415094d50842052c73194991d25052e7c38335267d046e2df85ea8203054c0a8850b0a2e4a0207cc3c11c2101f63cb807d104a399203ec3bb090a1e7c3c8840080170874737807d1cbe002c243848103b639da005c00b00e339e43399324801704040058e770296399c0be80711cba046c73180f90c26087473785f1296e47e20a5c21d1cde046c731800b1cee040400f8025236a1cac6c694911ce504060be811b1cc6002c73b807d1cbe01c472e8613020615bc73880890202052c73c82c11cd606b48f5414b820201f472f800b1cee15bc738817d0236398c10e8e6f00e2397430985f1296e4d74735862705723992080c0dd02fa002c73b80711cba040c05a8efb29aa39cc7338101056a0abc0a58e791cca1c7c3d9817682fb046c731800b1cee0874737817d1df6535407c8e731cce037408082b5055e39e473285f112764bf40bb417d843a39bc0388e5d09f239d4279811b1cc6002c73b801f004a05f40d68e6b236a0e446c68e7904421cac7399491075e399a110c0dd1d4505f60388e5d0292087473780711cba13e473a84f3001639dc0be83911cf105f60be811b1cc6002c73b807d1cbe087473780711cba017c309801f0be20ac48c690f90f464644a4c82211cce00440eb921508023984739841f06710ac60058e7700fa098472f417d801639dc03e8e5f02fa098604481db8ade39c20bec17d1cce032408d8e6300e2397402f8613003246348c881db1cf20aec732841522b5076e10e8e6f0c2617c4a4c821e82fb046c731821d1cde01c472e805f0c260ad41578e791cca17c4043915d1275046e0058e7702360adc73282bf1cf2021c30982b11cce53540388e5d00be0af473581ad0e361eec0bbc07d1cbe0874737856f104a39c208dc07d1cbe046c0168019003e00940158cfb045208ac2fe921c81f3007c012871101c23bec06f84911ce5002e01581771cc603e415e94c902ee398c07c82bd00e239740d7821d1cde13fc03e8e5f023604643098103005633ec49787250f5205f48bd80870112002c7328e71080e0e142f69063046218ec1a186a482fb00ac0ed40f982ee398c0158e6b01f205f4a6a8e670562076e19885ed045505f673581db043a39bc08180711cba03e449787250f521c840bb8e63035e13fc03e8e5f0232017c309802b22f652840058e65080e0adc2f6817d046239e497686e912b9076e10e8e6f020601c472e80f9125e1c943d4872102ee398c0d784ff00be184c0ed917b294253320edc07d1cbe046c67d94d51cce0ac4a0a85ed066103e60bb8e6301f2399ca6a831b00e239740d7821d0afa01f472f811b005608b41148d2b26c105de0388e5d02ee0c941598e6a82ef05dc733821d1cde098473c85f103b6)) (q (ReplayFast.packedGroup 6 0x2c0438e6503ca02247388033018a4f2c73080851cbe001c18d80111cba032c23b8e6700761bfc38e887509e64ae4737892f0ade39da01dc033019600ea038c0330442000c0428e5f011239c40438e6500664cdc03e879f03ca00cc064936f297a01c203ed1b51b1a33ec37f81e7048a4dbc73485fd0d9a0cb42b886a48007004472e81ad0066038406491b51b1a01743f5918d0dfe1e8c31b84770006399c73681e70482398474a935f00e339bc2f683308007004472e81ad236a363402e803301c21fac37f80cb018a030c0058cfb08ee399c0b08e69065a0cdc0018e6100774fd47eb8e6e8007077499140018636004472e8e6b035a00cc07080cb236a363499b80fd1cce08ec038803b1cda4ae4737841f00060004004916511fd00ee01d81e7084a1c5437f800922da0862038d1b51b1a00cc0088e5d267e085473581ad01c213cc3678823296e0d4c72f85ed0d4601c428688ca80e346d46c6803301fa399c11d9337002239740708e6f25de107c1308002802300cc07e8377002239bc28a8e75236a363403884290c6d01c61bb80111cde148473b85151cea46d46c68e6700fa398c01980e1043a1f2c30b8e7308fa167425740119cce01f4731829d236a363411d837709e6051437f879f22da01c40a5817704360044201414b86ee13cc0a286ff0f3e01c4733807d1cc60a748da8d8d047645b400587111ce611ec1ff801103b60862038c1450dfe01f4731837709e646d46c6841f084239cc73a81770a2201c473b414580161c440a891b51b1a399c03e8e6304760ddc279803301c20314061800b19f60c6c36781451cee146c2888e7508420ac403b8e610076052c87793231cd9051614e91b51b1a08ec0198487266e1dc421d860b000a4a343a7407d9cce0ddc279803301c246d46c6805d00161c440a88341066a39ac734829f048a01f473781450dfe525c73b848705664cdc3b8923d000210ea0a2c07d1cde399c388800b02a20cfc1bb86cf09e633ec0a285ed0bfa01c4352851b1ced05163c591b51b1a1c440058151066a39a412283411cd60a7c18d803301c2032402e8cfb26be39840a28e75239639dc24382b327ee4d541cd8e651ce21ba4a518e78828b46d40b68d8c80fb46d46c687110016054419a8e6906ee14540b68e7480e3121c3cf8033236a3634202841f266d00ce005871100e239bc10f8033093639dc0d78e5d00fa054a019c21f00e239bc03580331cc613448da8d8d0e2205f472e81ad1cd64ca47328145106d05f61bb807d843e01c473791b51b1a01f472e81af068e39da03ec6171ce601f40388e6f0066398c26891b51b1a14542908e751cee10a42ce821d0f9605f210fc6171ce601f40388e6f00d613440198e63053a46d46c6823b29aa002c388821f1cca088c736803b084a079c38a86ff011200248b68e710432125418d932909ed088e0388e6f0782087c732808f0c2e39cc0388e6f00d613443888223081e4ca406f840d1cd60aeca454223a36a363402e84d129aa00cc731829d00e239bc24a8e710476126c73b93552329087e30b8e7300fa01c473784d10066398c14e91b51b1a08eca6a805d010e49748c685ed0e02079c73683c11d72455c73c41e7807610943d8414ba36a3634005871102da05441978e6880fb46d46c6807d267e01c4737806b0e2250e473c814b1cee11f42418e731ce245fc3379308829750e473c80711cde040628680bf8c024d1203ec0711cde002c38881530a4239dc23e848b29b639ca038c00b0e2201c405f810080e3002c3888071063652b40a5807100fa39ac0198e63064226d20a2c31b00161c440a294ac80e3052c0388e73236a363426894d50066398c14e823b02ee19dc73c86f5083639b410f874f0f2a079c8c48e711d5e24da0f3c00b0e2213cc0a3851e8297002c38881018202498c0a541778be2536a0a5c1770902121c738814b1ced05de0388e7309a200cc731829d29aa094ca6d414b80e239cc24891b51b1a052c20d94a5262a12ea0a5c0711ce613440198e63053a46d46c6823b29aa3a4ca6d410180e239cca6d91b51b1a13440198e631cba01c4739829d047653543888e930912094c21084f309fe39d473b85a7236d000e02e918d0e2a48f48c8800302920862038c0331cc646d46c684d1292201c203ec1ad1cba00cc731831b063a124a019c4d129aa46d46c6805d001633ec03481e7019e0a6415f82b7057a39e47328e6b010e01f4739847f044e39bc20f81011cc207742d0814b0bda181c01986630cbe091437486271cd239dc73882b505922e94736414ba36a363426894d503ce0afc73c82b71cca01f473982271cde107c0808e61058a05dc736803b04460914734814b0db6188c3278680844746d41118d8c844f01f473981e7056e399415f8e7901ba1344a6a91b51b1a3f5c3048e6d26121054738422388761c0c3b78fc280670b3401941018072090403b87030ede13ea03ec1e7056e399415f8e7909a246d46c68cfb00fa39bc30491dd25124c241e68e710c8a189c0808f871d223a7c19f94a88203399416291b51b1a3984147824109f901f60f382b71cca021c15e8e6b057e39e414c84d129aa46d46c6805d091201f40808e71126e0f0c22e862512460fc42308059235a39843ad931c8203079c15b8e65057e39e403e810109a253540bb876b1cc1) (q (ReplayFast.packedGroup 6 0x1c7e9df91210e3d26d65a889e3024e30124cac0590bce482a4aec44f12b925b626084e892bb11e48b3495b8bf6436a4acd443024604845bd4925924a23524a9c6a10c2d251e1728260854b0aa41529024928b2b043778ab09277137c9c585fc92634e2c182492fa00e4e9a492d29b274d248e34e86970d46535a358c6b70d622f7235ccb93224d1a3e35c868e921f1aac57744cf8882133a47fc6c927e123ce23f93c4903f00ac40f448189023fea465c47b24c9231632c9374913f126ca5f48918ca2509a43ac2db27c5038e01a80e290e701a44ad48658ca64dda027c1a1009d215e3239424907b1304a1743cf8d9e0f3a416c2f525b1209632392c0904711fc898482180da3ba240fc01925c5207617e8946902f1ab497d46658cca3252408c2f3143118c63128630830719440c1480f8782533a3fed0ed1c8211c23f4c0f1256d1eee02a913a8f6f04dc09d805726051e9e02983c308c60fc23d2c2bb0c724b1a3cfc69b1edd1c660d886e90e3105960b294870842107420c8e3c82cb05943cf84270846391a3cfd0a7085238e20b2c16521511e566c990928f270af41174791a25a43123c5c55b0b42450a2ddc6c307fa16cc10b85f6802716cc2dd801285971b04165477183be508210ec1b9043902be0578b288ed7157c27547338cb23d5a393c5b3219d1c8e2a1896c8c7715347a545018c7613a2057c72716d62d7c28091b9173e073c4e58ba10c9e194c5ca8ad5012a1ccc2af941d1496082c057807f0e451d3e0fa8d908e672d7c3938b6b172a0f644e591b9173e2de409d83ed024615347a587330aba12fc5c147358c420fb2399c72716d62d7c1eb89cb23722e7c353929110ae2b52393c9f51a391c961ee8725221d140668e858d0a011c969bf87d88a03187c5c187250abe2de425f8b5f0a6215f45cd85010fc21f5431090bd17291c965af861f17362e0c1fe93171496150403a91b51c911c8e0fa80751b2105960b290ba8e43130c4fb923e8e3f049c0ca471d87da0fcc02984708e2317544b185fc8dff0bc408c90068df308cca1446f5a3a20542347c5b70cba17d2334c4c90d4919962ab85430a9e30aa331cfd9187230b42a08c908c8b015ca32448989123a0473f45278986212435588d50ab216349d3929d285e043499c83c30a4e46c4951889f05e227f4984463b98c616ba31bc52b0216390a314c22f057a0e222fec2e506090db6513836d158e188430f8af703ee2be41b1811f10ca0c1a1b6c36d0bf9185e1a6834f057a0e622fec3710c2e2bcc4b885fc8c2f2b6c8798aeb05ce185c578811f097e1b0c188869d0dba14c4310861f15ee2be42d9895886db0db494346178bfa157c309c3710c2517f62fe8af48c270c4434e86dc8c1716cc46445fd8dde2bfa2d0c4c125d213a402b83f1005a0f1c1e085250a56070c0a88d271215046e324811a8b1711ec255458983f21fbc3ba90a10ba91606019869f27c115c60928b108a3f130c66644fd8416083c32991c889f7172c92b44f78b661afc34744d185ca3e9a249c49509262b2224ace3d089e38ea249c243047a3f8a203ce851f510fa61f48407151112260498e811ece09d47c14483812609c475b4477a51e1032230c01b005604e220acb5307ba2d52203d36707d20f5c53e4405861e4cc2201c27504e23fc21f4cf5b26cd0ef64ff812302422dda1cdc0f1015d0e5621d847b1fa1068e02a805103450dfe1ee90c0822304448b443778ca63d5a027c0f1009e02aa0b8c12106b205c439388f0868f4a3c208433f83ee284a19bc6f118f90cb6125930d181d0c76356929f0d490b362e68032859300ac00c820c852b193412d8294857f46fc85742b58cce23ca159c66b0cd10ac61f484ee854f4fac9e6426183ee2132129c659052d089e17493cd06d64f3c1d9834b00aa4db2111c091092e4d22110c2211dee3e640b38dd4844308846dd81611e7108860ae815b1c59087e5f8800b043e3bb40b48dcc843f058c0af8db0843b43f42cc42198d361a8c1a641e58d524c1a0edd26b0b6e1ff20bec0d9045505de16d83b282d7396472d86e91c6d0596a4384251c91052e35386c9227a247c1a683b31262497c9c8414581060a6c138915880fb0b940fc837f049a3f6c0c9830480e30b8c664406f8a861b5201dc64d04b6190a019c44324ed00461008135062d003607a80a880171fa40b2816d02d5002623e81b10fd5001e160916e800b11f4073844f02f21cd439887bb0e1a10d400280988007142c28b91408003000401980fd281a399a000c0010c6e11f473b80031cde00448da8d8d068e527a001c03308f64cda000c001236a36340088e5d02c226d2000c033044200048da8d8d0006090411d80711cc207747314003806603848da8d8d00ba004472e8e6b035a000c8c691910e421fac37f80cb000e39b40048e63064a43e4305807d0c6e17b4037800d087621d473784f32465002600080111cba39ac0d691b51b1a017401980e100061fac37f80071cda0324499803b1cc1000e0008e6b0022397401980c9018a002c04380890012399473880031cc2077c9e58e6d00e2001c37f916d00fa24cc731407d864a0862038c033019246d46c6823b0452398a003c033236a36340f39336800700040088e5d1cd646d46c682410006398c19288728007532c000ce6b0002398c00180711cda) (ReplayFast.packedGroup 6 0x381e0c082d49b4307cc0fa8b5a9b370b9486e4d95880e12540b08d951b36113c2268eca9b3742342298ecc892b1254855844d08a636826cacecf213211448474d8f86c60d7459d4cdb99b628f2579c54315e534766298543187534160fc84d099b707e45134cc999922d82537c69f0d4629ba664c1f915f9327613a8a269897118418b400b8016312a5eec00b17b92f060058d1c8f1b002c3c647bb80161eea27dc00b09f5088e00582228223002c088475d80161d72599c00b16650c76005831c8567002c1594b69801645fa575c00b2795001e00580069363002c4d84ac1801648724d9c00b28c1264600592d68257002c095498980164f4a4c0c00b233925d6005917c85bb002c16e493b80163fda49cc00b273924c600591089257002c94f4927801649a2490c00b24d9244e0058b6891f7002c5e048f98016391245ac00b116923be005934a91d3002c99442d580160b52473c00b23bd1cae005872a91c7002c87448df8016447a468c00b21ad037e00580de8063002c01848cd80164322463cf451e9a13fc77848b7a52249d440248a38d4e49d244cd0ed0c31206e6138c4118ae27b435f85b31035224e356927488af115c4b2488b8cb248ea42ec93110b9220e2e293ba90fb4dec66487f690f3049449d487180164f840c692df0886191c1c284fb0c8243a425b884f813a11c23afc25b0ebe00ea38ec71d222500ce2218033252a15da1d1cc350746314a2eec5dd0d490f4642483d10b97002c2e5484b9a0a30d2423caeb15812106005812f255119d655b8367148d168e085815289b34b4c0a94495892a36721efc41b20950c061db83de85b3080c14b427d85ca421206ac2e30605034e7208316818b04cc72092d480e304cc73392d480d708cc6734069a4ea04c2033c65126e9019673383168047153c0918ac880433c4c6d782371e01007e09c8316802b375c1928e36801f048c773400b803e003c005802324b2168c42086ef002a23bc1ae8898802b003c005801f0046168c2be835500d6019c00a80210d8e14bc351862100d20c42011c5a30afa0d5446f8e3b1fd5007e468800b80e2003c005801f06c2019200fc3550d4e25c4930862106ba220c2a0887d063640cc0338023002a0fc444583d9003e3eb2032c00b05b2003a00fc31b06ba40cc13e400b860201c4007835501aa034c0628065003e0054010800b11f61a9c7f5887100ea498447484d90752238c0e781771096063c05588a304c602546cd8d8f06f2365226cd0f30c4200540108069a60a0832005c4d91bd201c400781cf06aa019c034879f018a0194011801f002a04dc00592230b5a38ec110945b24c20fc447c84ef108d1366033800f06aa01a41a4839f00e21ab492c8fe124c226444898981127216e46f49275116e25d44c483d90cba09348b94301801e1bb41b4889885b30d74449427d80d6019c03285ad1ba1035e04a827c80e34864007892b10f20d741b188e724b2231a007c00f00e248644d94071801e01c406b89712251035e06b82d9001e24840388067003e005429c830124b2239c0a48f9b0ac613640e7813889b3003c0338eed039e048c427430185b2003c49080c500d6019c032801f002a04f433a88df043e04940e792231c7901c606b800f06de0dc4180892105b2239c03886748603019c363806b01ae23342ae852b097a005400f8371027a0dbc00782d911ce19d464e82e3024a0c043bd87db0c3e1364493821720b523361b8806b00ce168c46f88cd0afa132429740d78d4e1b8406b80231c0e376498191f70abe336a733c6a309d5399609984ee9cc744ac7994e619b8e08cc6e24e5f82d2058c7754e5d846e3dca720c6a309dd029e05382529c7b3bb479b84ff1e7938ee035806900ce1e7c9774e39826637be27786a3062537766ee900a9bcb08e46f246c58d8a1b726eec5f1202916e63299374802716e40094dd58482381203ec7ed0fee1e0c3b3877d00f937363528387281d36ce02c929892470ae44914d939ff21b6c80245f78b6617da6c6c44f1029229e37688a69a572b949264d278c4e41b268ec08d20bd33ee23f9156999b333476780ed1d81333607280e720dd33263b38276992b02540004c918dda2c92632c26f1d411e6663284ac8663114c0208417076e0cc43cc83e08f1b1b3c29592b50d461e32358c6b50d6131fe23c844f095231968dd809a98c71bb45594c4ba19213ba3c6ce911f9d0e760d4839d06f21e34396817a880f3a142038e8908a63eda61cc47b08fe11e485c4c2b88fe12ba2fbc7f30f5a1ffc2eb842d046e17da609c03b09324b3225cc4b90d01236624c88d897e3232c959929697bb023c6f74ba5810a47fa1c1c1bd070651aa5d0cc2318ca0f6c63f4b9f883e3e125cdcff51d5609c48014b95809647da4e5c9cb21cd2e0e40e8a4f16f307d40fb8ad896d728bc3788a3696bf11fc6094b29a8c6000257ad19906312bbe043829b23192bae2798b8d0a7a312a56ac48123fa255a564c3dd0f822322560cb8d1882154c6584a8988e2223c235481b824e12fc1ee881a81772b7405d48bf8b6622fa537c4770c31292e964869f25cd28965128f0f16e528962a9854916a928661e092ca9427005ca09495d81ce2572502c23b07d127fe6d981631ddd27f6502854b13dd27dea378a0502422df24f1c13b107a04da4e5d2cb2569)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74a72dcebb1daa189c76d4e519fea0ba4846478785d21b341a583a705d21b343c34df58c0a4a3c87884769be30914121823d1fb936466f68df51b2237846f88deb0be20cc2712cded1be2105c6f54e0b9c16380a431c86326f5382e6fe84171bfd1e3e3c78e250c4e382a6d1c23d07bf0f7c212841f20910f7e1ef904e9b3f00dc01a80009b3b36746d184171b3d140e81185032059380670b8e5b0c4e39426fbcdf71c01395e212841b1f61393e73c83b29c2b395c72786271c29335666086ef19a93f0e7298e231f86396a858c541163942be2a08aa682df0dac97a816ea15b01248cc922f01a5409e5478b0b1faf01d46cb487f8bc64dd23cac79510fe409c71643e389ce0f8c7eb4cb18aa61504658492786d6249c978816e95eb012457a46558caa3d5a4a5d14b23660c444a5831898af4f3417483a718ad171e35085c70b9242ae2cc8312a12305245534e2f9c5e4242853ca5702922a4a850c7f90fa5240e09187c187b61f0448143f78d760fda43fc87f082e389a84cc0dd231d4236188831300aa438a307c60f069d38be717841b21292b262d98ac89c271bb4548462b8fde200c47e8e130c5541be261906d078615e2293c52712c93ea62c68fa9274e4a742c6818d23e246bc29645b78b6e19748674fa78ca6023ca384e33a74e4a742c68fa687d74e8406983eb124d14de29b854b0a7e2dc229bcb570a6e2d52715ce2b1c66189c70649b78a7e26da7ebcfd7062541b626192f91c99135626a88fca0c707dc42c505f85fe1a1c36a505b80364392747d14d27e63a3a6d9d24f026636cc71c505982420c1a204c6cb098215642045047824604944df417f82aa055c08a817e9faf1a8c7eb4c6d8ca231b2737c6511cdd20e634c8838985703b4615448d85b61232491c8a726ad24061ac8900903f00b440f43818702248a819c4c520b11be614e86f882970dbc0a5502b88f24f5a1e7c02d079d1e2e363878a828b03940a2433f86ca0cfa0edc65d03b5400e160946c9ff70ba4a424b5f85422d7a390c6ab0e410e5620f839489070b1424142a9855252da002c1ab000926ce5c989b28257022c0954749835a1d227fbcb9327913fd69ef93bd02a93f6634d8a6e9cff1a8c1858fd8990b321422480db028239fa008c6ad002242b27f5d20323e24a7238bc0830e2d3f8697a82eb257604b471e4fd9a0b23f5e1768599056224aa7d3d2a71f4d1c8e1b08722898f05549ef84c709d5258608687b6830325847478181278e037a7e8c18b1f9e15dc3518ec89f9f062c2bc4fb78a9e329200fc02f005a0074106801e9f53132449a857325463e9e8f8852c837b0e0c0de814106253e661b3836114753e1601684cb1c85151e5f3854717a13e0e1888319025e24aa420c84112560c4a38cc48b0e313dbe18883130592520a625c2ed18953d9e2c685009ec705d448d4ea79d4e0a427adc0f105253d4e1f583e500613d3664292f69037235456e881a9e8b0f9417685989c7b1aac71e4f3381ea167a204c8d51036102431b4f0f8276000277dd21f15093bde36990a49de31bb4777c6f115653bb68d58abe9dd7293c3778a449dd31bb45324ecf97721bbc5d84ecda3c204e232bc77d20550b6632b82d89d7b365453a4eaf819202aa755c6cf27693a9e2cf82929d3b12dc25880de99a3446c6684e93805e0074106421984320e62744c4c10a5d39fe7268497190907b60f6864099934bcca018e4c990b130c7254c57a7da1e1e3c3834e9583285c5968095190925b63788d2a919b031c7a948c9903a293a33ac6d306d219d244cc6ab09861a9242ec6ab119a2b023c3c2e90666054c08583128b3304d43c341bf8b3206fc2bc484b8966037a41cc69f0c1e14ba40dc83d103520b6a1684ea90370fc44b647f18aae310a3dec1c501bd1e1e09680308eeb4e441a946eb853e002227bc10b069d0df6416934686f712fc093885c8653132c5994305821a04e2173c77518be2edc74487bd17fa0b9c62f83970d7a314c1828377124a2bf4620814906522d841ac91e921610ca65fe830513da0ddc57e84c30d564dd493a940518b609341bd87870ec6201c73f827a860b27b41738397186a1fc45b0884b06522bf466483050ee61e0c1be925102ea092c12693a718b616049ac881a86531fc45b083590ca61b8434986910d2a1fc45b082e7072e1af49ed87730efa20e43bf878306520df4928821502ea092c9d3857510ea31042be81f1097e13dc375884d18ae196c44c8c5a8fe31ab493085b924ea309c57e8c5b049a16d41bd87850fe22322744c77518be073c3de47759c8a1dd273cc1b7229e074a3bac6ed0ee91406260850092cb15644b6450191aa156428047759cf23a243ba91c312ca150c4928c4292cb1aac62a86b706ee2bfc4b287ef24ea2a144508c5c9d234ffc7cd4775986e31542a789ef186e1adc4b287750faa4f6c5b186ad0246137c1ee926118513a260e78e858dda470a740c6ef188939fe0f892c310ce10cca004e798dda2ee273bc6ed18a939d65dc86ed176d226644c92ac817702ec6624e73a6ca09a2738c451258501f62da807c9cdf0b7c8994e6d908a29f203ec07d0ba939ae35592749cd30524741406986ee01a2733c059119901a635580688e2304843884e4586c20da45294e418fda200488e4e3d89822cca08ec11d056200c271dc1b502ad) (ReplayFast.packedGroup 6 0x16e410d4299928237a4920421b81a6007c433868b02de3d4c00f868b02de2bd44a080d310aa0dac433815506e21ab417e86230bda49d44169375248a13ac018867d0ce60c2c1e092071206181c51a8e0b03ae086c3a391910e821db47e18ec71d6a3afc134826506ea0a6415c82d11f1e1d2483a43318cce220a069c68b06e2007c35680d3005e170c31185c9066214c4274869b1eae491430c860902c90cc600f83770d5a034c017801f0d16006c493894b06e2498493a924505da170c31184e30b9217b41b5886702aa4dd49e093830cfa1abc303860507be309465883df003602c41aa86d510521fbc19883550b81170e32785c30bd5252e069802f0d5a4914867816481a71a2c0b7801f15ea034c29884e881a7007c356894b10ca498402780d292971a2c1b8801f02de16643118af510ce0dac35680d3026a0c2c3ae926112963d5c31181550cfa19ec6fa86a5184a181c1ef8cb198ae32c4151823b083e41f262bd0911dd1252e93a8f5701620d5431186b10daa20a43f7875d0bda19f4339867b1bea1a9430383df18ae0cc61988cb1129608dc2ed4cb19c4a08cc8024c5786aa1ac42e0c6d510521fbc62b45998c9e17ac35085c10b31086e7ca821b053a421a198c3df06620a8c4a5823b083e41e2198c3df1b3a3644119907d1c360cc470e4c578dda2ae455f8e1f15212bd635184c50b33166418b494b87be106c2128edd054641f480e9449217d1a2e57a868a8f0f4e441a4468b91261a2a390c7570f0d1a2e34593cd0632007c658831f06221c847a284e70c264dd409a82ed1c260f04350869d0d46252c4bcc67328f91c8600f87210d160c4435184e9063243cc94d85a91c99252e356894b12f20eca61ccc391bf51a2e6588c57063e007c34580592042209e4a08c8e8d17315c7d0801f0d5a1a2c274869b0d3e131436e8f570c3337a43398623248a433c30c468b8e4232c400f8def22aa0c340968135023e315c18f8ff503e21ab4298855f09c637446f4820d1caa0b9c88586e1071241440ba83930d5e39d43458e451c9e2a0a345ce570daa20a441387ef0e6e1dfc73485d526f61a2c9ca8c3e9cd306544f44e5793da3104a028e689ba33e842d684e30abe40bc6f490510c4618141ef87951b463ba41908c259ba2395c6124ee99dd2298a817c67d1ead315e00f8cb118ae2504811c5e7191d380e0b08e0298af37a462b4dd39ba64d1a62bccb1003e408c274869b18ae089a811c01f0e42157c6589019a7da1e1e3c38622863f4bd418f4e4f9c8a0d745db4dd3a2924dac1d947218e424f3487993750cfa393a633cd9514a9309680c8dd28e4337a400f894119623a4c6338721003e15a498147219962007c39086dd0c421a6c34e8e9313ea0c4c09a83f109d12e366ca8c248e4332c4310801f0dae1c82423cb8d108d40860ff83e51c25368e1ef82391b46401670e907d082e386a7f4cda31c493a3e2ab90ae9ca30b6c3298177036e074c07f92929c2724ac8554cb186ee007a5c6cb8d1961380e7c988371f1537f671f8da508a6394a0b6c16d207e058c7ba416d82da05847be4dd59baa380c213904a9bab10a42118dfc803f224c00f4c39a072107c81e47239c262a3a368c66320450c1615d8262803f46d400f8c4b0d5a16e436882eb21e64bc4182892912aa30e41b8810d248a099470785670cca04e406e8a35003a10340b2904e8da316e400f8c4b279a1ab413486d10c26199439183b11baa28d46f4866505ce0b0475f92610735375611686090c360b9c922926121911c8e00f86d10c2619942dc8c4b04d24f34728831922aa02e475f83b328463f7451b8a230e4628b2368c01f0ace158c1b881c90b521b441884c3985ae0eac1328388946b28d48618df30476401251ad02f1baa3fa2481cdf32042107c80f48a5a61e08dc212901a891b015c1f942c1946228d44cb8903145502e633e937481134264206401fa332123485d85b921821994160836b061e0c241d6861126ea193c32886730592007c1cd83ed02aa433c0b281fb05ce3a3c4aa81df04ca395405c82991d76166c86b8e6320aa12547298e231bae38dc0448c3901da229286bca7d1506267c5408a7714ea16d401150cf881a451487e4e63a19e08ec73150cf9e3e056c7be50c987da0592308c6ad24890b0685d85b91ca20b043278f6f061a087a160c6ad217616e4860848d076606dc9228681058218449e790c5a5760ea2308c66500aa118409c8c7b041a18440b2861b22923f7482750c186e2430285dc5670ac60dc431081c90b5216e47b786d18d464a842ba448d8d5a0b6c1d883af0cfa123472883492176430410f805508c2083430d85df0da23b32860c6210dba1a747b750bba476159a85cd431210541ce55686ef157541c6742880ca09341247024b6b9d7e2daa828c05521de1a943dd85c10419413e54286ed15054126826842520ad31ee2f38c7a9c573f7c75982732049349e84c84128f1f1e3c11c823b1c551e3e3c7905d1a4e41ca3c7c23d0f1d40b67408c54a0473bec7eed0711fba08e411e8e229fbb3814122902e9c173814828841f20ad0f7e1ef8e0a951b36545464bc39b2a2f0a7d8c1f51bd531ee63d83f29f43452c8a683b2860b0bac978892900ae0c1223bc60508ed3b6e70b8e051bae38dc0b58fa09dab4aac11d904d0836414275dc0c901b2)) (q (ReplayFast.packedGroup 6 0x224c9ba8c8f19b20c5c953869d03964da40ff8c8f05ce49041f686230ce606020ffc50d23e247da0c0c5ed04d213cc74493e5030207fc7eb947e83ff409c03a8d9716462cd42528e148303454c6cb8489092a367c76b815b16523c920b7c01f112624dc95291e280cb002c0328371003e05bc0e7856a82df13047324065803e002c7e083710c22073c9a9816f06d6188c1e983ad0396071c0ff86090816180406f8181138e0b0c173938f00c907fe0b282e70b7204c2005c3b1001502c62c9859111bd00562fd94808017019c058801506e2188c058800b03fe0c240b7801f0d5a0c2c356801f01620c2400581ff06e2188c18786cb06d60b248d784c924050c3e36585fb29021a9428c85ae840f25e49ba41ff861200542d6837106d6007c35684c51f5100562f293748017224c058830902de0dc400f86ad1d7643f48f1800b0ad64d4c00a820703fe177c2f283290b310056058800b061e0c240b7837106d6007c3568623002a0c2e0fe8201138e17e4194401587da24cc1d682c91d260e6c96391af089200544aa82e720920c2c11d90b880170c3c0b7800b09c51666338868089c7007c260830f06120dc431186cb1eba004427740159c0a37f46de801513a2048c5dd430b81a64124271882102b60c2c52a44e39bfa005452a4329a16e0ca401844c58c461b2c2e28668892b12540ad80011e6209c479344959d163e241388f9087d7121c23e8e4686eb0dd420343e391ee36ea1bac49502b60c2e7aa8f491e8d02c66f480b0843736a41198daa83b3365c10d8425083e41dc83381d9202d086e6cb907d10d207645cd40b18d5a498410d8c4b01620dd418b92f10d461a74177816f06e20dac00f86ad0c4649d41d681d1039246bc90185b90c021824205830a86eb0dd40588371003e188c365836b236216b41e984c91fd50f4e32386670d010bb67d582ec86eb02c41b5801f26ea191c719430b84d20b0c06f42ed8a9a2c5210dc0b106d63d9c00f413581b61d2a08dc02d07e502c6033816f06e20dac356811b062e4bc4351869d0d420bb409a856b07d60b9c75d80b109de0f543f4886526ea49d4131821b12f20fe41ba830b094a1bc4813430b8a620c2c9d243758a6210ac3d587ef08aa23f4491430b8f561fbc1859027198607bc591430b9fae324210dc2e70a6225e41fc8eed043623f43fa87af08560c2c25286f1151d0c2e6318ab0843751e455b413582360c5c17682ef25e20dc41b5801f026a4d4c10d8ebb21fa46bc05893d5146a06e447382d904c62daa10dd35307da02c451a91af07d238fc7a5815b1f5904d697b811b82de0dc400f830b023615ac8eb81350436219c71e8622823743f48f1804f06d646c475d83ad06e20dd49a98c4b221a02c451a83d305b2046c1328ebf145628bc5149123144d0f4e51a83e921463eb4826832514b61bc45314375803e13041ba887f09d10dd600f83710c461b2c2d042ab8aae154c55840899bd2188a00fc089003e06560e5807e81a73eec9998dd680e30fb45099241026601c473384ea8113034c0ca86210112007c069819505320dc459b924f07c64c1464740d38112007c6f482ab026601c406984ea855737a4044806707d90226044801f032a0dc471c8299839e158a0cac01f039e15a2062ce7718a502263569275003e06540e793750b7219f409883b30532022430f93131a4d022614c8195003e073c9ba867d07661ab493a85b9026237a406282ab227e0222155c299032a007c0e793750cfa0ecc3569275018a16e40988de9025e1c84044ce9301110a660ca801f1c72073c9ba867d0d5a49142dc8de9018a49d40b282990c3e4c4c7c386d08533007c0e78165026240641734195818a1ab493a801f06d60dc41878de909e2188c33285ed26ea16e4922867d0ce619441648e93039e055409882e7271e05948768609081a412424d90991db642e411d8ef507d2418455f40c58d5a49d400f80c5279a184c3328de926ea16e4922867d0ce619440e7813105ce01960b286230bda182451a904907d2406c71f90b520f63e5415580e921fd007e00f90ad00c902c675d822880cb1a2c0b7801f00ca0c3c00580b081a7131402c894107e1002e0ff85e7040e002a058c01f06ee007c0328827003e1a2c032830f25e5019606980b106ea37a400f85310d160dc4032830b023e1ab493a836b10ce05541738d1d12821b84948829910aa413c4948175032a16645db419587aa2bcc7b087f50e7a1bb40ca89ee86eb02c443f80b101a6007c433868b02de0dc41b586ad0c460b9c17592f10dc204d427284e70cfa23e48278607146902c600f80b10a624c0a058c68b06e2007c0b7821b0c46219c069836b05ce4bc409a875d023e0bac4a0815506aa1ab493a92910dc202c4827930309c64f04357860507a60dd436a8bb718a616664f68c4115fa50140a481f51cf50dd641488310e6e200c37e837487a70bac4aa43758ad2092c1e9906d02ea16a473491f708660dd473a43d385ce00bc1e98929086605d473a8e6906eb4b0c8978c3e8437170c2cc40d3803e1a2c1b880d3043616e47478de9128221542ab90b100ea15046388a09196a02543a7421b81a6007c345836b10ce05bc1b8821b09ce138443f831725e21a7435082ed1cfe4dd41ba90ed28010dd633986230ad2253406c85a91991086e069801f0532) (q (ReplayFast.packedGroup 6 0x14ba2e0c2a306da37b22d0c69f12a50a9e36782a6888f130c22388988b330bc41cf8a0b0b261a64485459385e20e7c9868e0f054d15560da834889f712ec9794225824a13ea0f5c6cd0426383c134826721a639cc0f580dd044a50fc28e8a6e8a5b0bcc115451989824ba44168add1d5604da13cc27904f5140e09384fb91ca43ac36a44e386be2cf21b4c3691f3113160e882b289772b74642449597220d6c5f3449386ce3d7a223d46b002110ee07387988817155c2a78c368047008c2a7868308ad09e611f82788663191c19844078dda0d861b4836114c90f4e3778aaa87a319f475f43a393562a3c04a8a3686db0a8c6ff82331c390d3e720937a8653068c64f43218d82085c443937c863f1bc463b4319963a025463843179d7608ba007c2170292003a0a0ce4b0892331406d81410ae9076e1fe81da862302e41d1430f812a22aa0eec1dd19ad0c1658a8c69012a280a088d241240e173a018c0310222042c29442ef807210ea161cb291dfd0a9e3c3838a84630acc31f422780520fcc9dc420384063822106c031088e13ea103c5b30be9080e34f93b68403192c7ab41ed81ba08c20f1c48902b6365a0eecc11049a2caa0edc5b30be607064bf85d4817302e40e08ca283b3192c93b83050c7907061eb83db190502e61ec83db18d1002e0058ca680e3103c75c930901ba07b2033c647104a18f200fd35b0dda0cda008c7430ae9002e3778c9a800f46d46f480070b724f3415393790022001c9e78129003e1b3c17482a7279a002c356806726e21d5c828850b069d019e00f80070d9e00449e7812905d20a9c9e6800b0d5a08343ab905103c60d3c28e8206800f00440e785b9000d01967c181fd04022102003cde90172002c1d9801f063e00440e3832107520af40e59099000e22d40388067227227d430f83ed09761a04323806506324a6474980510381019600583b3063e00440e5801f0642426400384bb0d02191c89c83ed0c3e4dc40e383a9057a22d4038812f034201941888e930383376420782c3062d019608f83ed0a620bf4350830d125607040ff830f00ca1bbc0ec82ef153a1f0455c41d99b2a3232032c1dd037a01941018fc503ea089a0e0c3ed03b24eac1b684331b2e07043778a851be23b120e0c1c1189a2ec46238a7b0d7a085c0ed4321912604c2033c00b002202e40e3807103960ecc18f909907520b9c45a8007057a019c6d9856b043d019e0058011038e01c4356813303424d4c2b5889300ce49141f6816502de034c10281ff06422f0c7018e00862f1124187cebd05de2e32185cd1118590b6664c83d718e9089e1138e5b0f82124c5804227965e2c4c5648b0884072a343e08a9483bb11b46ca8c74837b0f641ed8c6080cb2f2c5ef87c117c50046032800b003e06f49e693cf054e077436782e90d5a231410180111ff64234266920305b2185a008c01112c90776032800b044e0ecc00f81bd0d9e0ba415393cf279a1ab4185834f03ba0c3c99685bd121e3b32187c1bd279a007c367800b05d2019418593ed069d0c2e00f93cd0d9e0ba415386ad211a13044b2890b21de17841064227803e06f436782e9279a019400583af03920c2c1138965118a080c008430b8d9e0ba415393cf279a1ab47fd8ecd211a00941a7936b0b7a20e4185859105a906f63568de925220194005830f0d5a49840de83b3003e323c4b28f6f07064e9a0dec06500160c3c1d9801f21e606f49d3430f80ca002c00f82db063e072446f85910a0237a403889711ede1a8c34e92030816188a0e0caaf03823122185c2e91edd0c26778894485df1e3c2818851048a37da175c30d251d0196033806485b30ba43568ecd211a183a161c79507be30940e0832118cd07663ca83df184a07040ec832114450aae965840f026b04d429441c19b461e52032c00b003e1ab403286c72286187c0e082e91ff64234266861683830194005801f0d8e188430f914305560b6c7b7831f0d460bbc87e81c1003a3a4c7f741c185ae237c20781c08557002c1d98ebb036e431400580650c3e007c3638ebb076606dc87e88e70c421ab4922914305560ecc35683111ede01547288653138e0a4c76691a120050aae00583b3036e0bac1d441ffa3e24d6498441c1836a23bc2974065817201920b7cdd52091019600583b3036e007c35681d3018601942b584c102de4f349e782a705d21b3c48590ef025a171c4c885cb0b9e16e4749416f80160ecc0b78e7883031bc45df416f8016007c032856b257643cc02a8fe10111019600583b3036e074c0618ebb003e1ab403293cd279e0a9c17486cf073e4a6c0b790e3029a0d041e881c082df1b3c1a781dd1d2a1e32032c00b076606dc75d8065075101c68d893bd02a1019600583b3036e074c06190fd23c63aec473801f0d5a0bac95d90f30e960194468864f05b250ec2f3868103fe060415580711b2a05ba038c0711baa08e411d8e2d0846389a155c2ab1d7906067ee81810e4507fe0db88350f4a14b42b78e3083033af4633840720920c841024065801643f48f1806482df309c2aa8c1e80e301c40b78427085241e20b7ce210846386a038d0b91c45019687982eb00ca194c7b78c8f2605019687992bb00aa007c35686810c4617e43658fe11d99002e03380b91bd2002c03283ed003e01c42ac816f02660dc41b580690b72) (ReplayFast.packedGroup 6 0x1b4c5f981c7056610fc46f42d985b235f2204c02f22d509fe2e8827f052b1aac948831e84ff09fc1b086ed052a17821b0c1cf004509fe2e880230da6022c0e7827f0c450c7e105808a80471bb41b0800700462504204831f0da6138c85286ed0a8e135484d44e3919e10262718409063e1bb45e8943d1539138e204831f0dda138c2f989de89c71bb426a84e288131bb45be8023063e40042818409105e21ba281c54f096a194436a88290926196c31544d585c61adc2da93db0a061de43b987f309aa1bca2f9d43d13591256695834e863f008c18f86591eae0c7c30984950dda32ac2f98a1c892b1bb4011860f0929151e4ef85470a062f42309c31f015e008c36986e30c1f24f425a8181138d13162e88622863f0c7c4a08022863f0c7c46786ed092b320424a431f863e1bb426289bb0be62c5a262c6ed0b1220a426284e30d6e102c36a44e38be62f42262c5891052277c35b89fd0da90c7e011831f015d102632c82db096a1022249c4b5039222bc3288e6f0d022a2421e88de8077110c01d875f0d3e21c218fc4b50c96110c23882b581e22a22011c5d10045095e39e8198830307242624023800e095c15a8023080e07c40c082e306b6421418f827f0de2213463c427f8c8e4d6442b8667041609fc02d91e3138d060612b80230301095e01184e304ae0ad4011840703e2124c17186ed109a323212bc4070c8e183c9ac88570cce082c16d89c704ae12e40e48b688c1f008c27182b50046101c0f8849305c642143768c8889271bb45e342b580461bb45b740238dda124c376860f080e008c108c3770415028e92082108047101c0f8820b01462f4454e82e3287a42146558ca7056a008a307c6ed0c1d184632d88628c1f101c105837720022df422b8b630a962df226ec3dd09b9181e0fa827a8beb215c31144e389c60d941ad8a548573233c1b28ef08463191c06c82b9046117863788b908b730f6461844958da61bc44a890a5092a140a203c40701164f349c245438ab2206a271c4e3147d101e203808a8a7f13ac416940909d10c862d98320892f0d5c831437f84760dfa08ed033023902ee24b80ba89af0ab438c4499877240aa1bfc47b173d0cde4fb8d20837b1bc40de432d8366393216cc41b1aed07be37689f6830b02541258fda813f0b8c1728a5081170cb46f486ed011607bc0c2809f114e01a41128eee813f07bc04586ed065a027c14aceef066e07dc36990a508aa0f74092882a844b07dc36982d905ca213422a41ef839e06160f78377013e022c376832d030a2a444d68a9d157e049c4bd837f0cae1fda0c2c18513f631ac64681270b6a0cfa0c2c1f705fa028c65585b513ee0cfa051c2fd07ba176c3fb877d0c0d027e376832d03de37a41bb822481171bb419681ef0c9a027c0c280a301163d5c19b8eef052a0b663788c0e852b1b4c0fb84d107ba42920c2c1cf01470cb437680a303de0bfc04f8de900462a444fd8c0118d607dc9df89630c21008e0c2829503ee51140118a9c852b17ec268418585fa29cc4da8c0503ee0f7491440a383de0b6c4b3409f8dda37a40f7864d065a3d5c112408b8c9a259c14a809f0116028c16c893118261a842e5818525c90cb619685b903dd0cb636986e3039e0cb2204c9c70cb64f0a196c6ed16de273c6f48b9903de008c1bb8b7c85ff1aac96e42d984b61d7c1c693890932381a0f7c2d9279a102437684d70bc220740f78b0d0b1220a43788c7d065a1fdc3be82ff060e1a1c08f86d511aa150c639432da6f639ac64641ef8dda10242f082d9279a135c355853f1b921bc40f7806924ea303c6cd8cce83df178420482d90dda207429f8dc90de23bbc508809503de1fdc3b3877d1fb6469419641ef83de3a1229fc1cf05b24f3420486ed09ae178440e85f50b1220a429f87f70efa0bfc1838687023e1b5446a85c28a7f4dec2ed85d507aa1a0c4b286d51cd614fa2fac81d1376184c3fb877d20b1178616c93cd0da61b8c0e782d9279a102437684d7149e2de45b78ad90d5617d430787f70ece09ec125930d16a2093493a80ae89af135c40e85e118d618443fb877d024a0c1a308d39f0bb5178626b85e11b923bdc1ee8125245517860e784d70bc231ac4fd85f38a9e140a2f0c81d0bc2181c3bc87f30bb617cc1ee8a9c8c0f27dc18345f38bf63d822f0cb1713760f74093922889af293c5be8ad916de0f747b087f50fb6153c1ee84d708ad10266f486d31246073c2044225994a3edc11244099bd20b643768ac1142e2cb49e68b99157207cc0908cfd03350b6600382d91de237a416c8409114e1bb43788b9117ce50f47358cce88130b6436986ed0bc242942a783370de2115c35b8be685b3001c16c8de90dda28e455c8a65149e1adc2c488290daa155c54242d9800e181c37685f305b2073c5bc8de90c2e102435885c30daa20a42c4861116dd185e4dd8ae9161a2b6448087790fe6184e2ed83d915fd18463f785890c1f07bc5b142d98dda37a43698373039e0b62303c1cf000e1bb46f486d306e604ec16c8b7913ee3c0a2fdc3dd07b230da2fac9cf012a2dba16ccb99165a285c560812103e63c0ca1a8ea0837b06f416c45f38da602222f5c8df12620eca2f0cde9114d14be48484c90a5d177e1788775071517260738c7e8a7f1bb465f853f18b9171e0c6906e8b87150c3f8452f867a)))) (q (q (ReplayFast.packedGroup 6 0x27d4311422b94620d8c56841fda62e4fbc20883cb0ae504a60948ab6806700cc541407d857201f20edce9d08e101f603e86e306c601f44a2412986c62e5a03ec0030c4204a403e83630dde2e620bec23507bd059e74e91c082c31a64223412997120d8c555407d87a62ae2001c0070006135403e889706c62372067d31f0bb501f606780030ba20d5409480cf09aa000c03e8a4d0ba20d541058ad703ea05840b38459073e073c0c08ba30276256478886e51e09059e26a8003149a2b5c0fa85d104162d3c0b380af259e21f411c81cf0276256477f88b11df9059e00184d516f6293426286cd066200cc1fc854d07b601d445987ab08590586067835502ce073c0b041678d5649d42cc41618006135403e89cd019e2b5c5268e6b015e4b3c2da88a10fda1fdc40087670c5e09e42198093012a2db432884b518da2a22067c0030dc601f606780030ba20d5403e812982ee07240e883a501be12cc4e3866d0c4501f6067836306aa13540018129039e2a6c0928a3703f2174410589ab0276058403e8a3682c3343c93a4129800613541aa8129039e26aa094ca371cd601f622c807c819f000c26a8363128901f655e807d14e100ce1b18b608007001c001803306aa25c4066802502a6033c04880270296073c30f822b0f3e5002019c003243644f42b180330ba2000ca3380c3002e437c06780270c3e08ac81786868067000c00b80d1019a00a401285d106aa44f4019897102a6073c2af888502760cac43d840d07e622041ed85a9118d00ce00188890dde2272001c6c90ba20d5400189710dba157c019861f025100ce1aa86c90006187c01986dd0abe25c4353929102c2073c2e89291041604ec93083ed06c6059c09e904716a60f74783416786c604ec29883db00ea22cc3d5842d08620fe42508167077a048c1fe89c482cf3c1c1f1823f24123cb20b0c53102c2073c1b18b7715962d545b8937d00ea0ff435f81db0fea196c3d784930aa210b2019d30506aa000c2e886c912e21b742af861f0252052c0e7853103fa05f40b385d107aa0fa41ed8891092600cc66d8a81086618420b3c1fd0246059c26f4033899e00ca0feca41153229a451589a10b6607e4388417d932e267c4cc89a307b6049425f84db1fa900ce01985a706c104f60fb81f5158d04a61748129227e04f40fe928682cf1f643f9893f14923f54519416183ee34920a7c6ef1539000e9828002825f42f42fb87d882530ba4094814f062a0b246e9412985d24a1c89f812f02521d5c9a3414f88c204f609e932d09ee4d1a09ec34d069605f42d14003800e0d5430f800311461744105913d0a621a9c8da8243228605840b38cd1058204f41d782d7043104f61aa83b30d0e0e94115801b029e04f422342c18ba2082c93d835507660d04343416796f207d411a81f715a602bc5638acb0d1e22cc3fd416186aa090c8a191b50ba2082c0b389f507da0fa46f582c102c23db2160d13d236a37ac45486c90d4e142c7398ff124f60c6c1d98ffd068220dc7f14243a27a46d41aa861f038e22a42e8820b0d921a9c2b182431eae186433e85a107661a1c19d88988487158c8da83550c3e174410586a702ce3d5c30c867d0766084c0a7824322aa195a121c5f3145e289c30f85f313ea28b4519854f1451059e2e886b6829f059c0ae8dc480070d540a7800284331b2435382190691053e3648ebb21fa0ebc907834d0692187c2964003914622a42e8820b227a1a9c1aa8ebb236a43f4133861f065a158c09d84f3029e0b0434382430c9e006c017800307e626c420783a703a603fc33881e3135d0b061aa8ebb21fa187c89e88a3065a158c160814f8166239c00d822b029d0b062e8913d0a62228c19682c111523aec13391b504161a9c334926107da0fa47fe84031d4919a609d86690bc3000459482751e450cb61aa861f11523aec2e886c90d4e450c2f083a70c32168419644479e0209146d442c18582289a121c13b03ea08fc12189af1b5d0cb619684468d6f34ac37788c8829f0e9c0a783488d631bbc6954699847e090c6d745e18d92178411585558aaa184a2f0c02b05e61782343c6871be237946f0468b8dde293a343c23f046a090c6fc467180023bfc7848f0b1e0e2ca45f84669935e059c6cb465995ba203a32bcda902c23b92327cebb0455164e09089b888b3116436785928c971b8c09290a48c7f0bd49d9462b8dde27da019c44325be15dc34d869f0d464e44019834c8c333a6488d84d882970bc41cf814b26a1185e37789a4865b08741964613a3da2f4a008d391002117ce6cb8161091117ae2af913c8bc33a641a6437d8d3e1a8c1be45b987b62d922a7c3d90f2222fa03ec1f900f9136e26d87f48a8f12fc29a88f489b71f6c26d4503a1da1ff423941d98ba22e841ee85b88307194474e80df03062a22006c443222622b40ec801b0019138e42b90ed066103ee07d847489ab001c9c2443f802e089a1d4c39f11ad0d86221864b0e3909fe00380a786d2029a112c0ed01d238b2053c02304fe08941b083af10b6029c86591a103be068c9574361844a1b4c1b98176846310243dd422586c2008c11881310da61bb477782250dc508c613f864b00461b4c88c8e090462071c0e58373056610fc2f54231804609fc32591191c12072c26a8231038e0ea226ac27f0046192c88c8e090396) (ReplayFast.packedGroup 6 0xbde06380c9019603fc81e88e71d6603dc6fd847d002a0384a23881485df03fc81e80fd2052031c06480cb11ce3acc07b8dfb08fa0eec22782ef1b1a1c1c3cb843485df03fc81e844f002a0384064826d04ea09c47ef9025258e1894a3a40ef81fe40f4820847d002a03bc81c80f11d6603dc07e8dfb205200d404d903b089e05142e482c71dc5026e07b8dfb006a03f4814809b01fe40f423e801501c20a6c2548ee30f9210c4384881504da09c4308429b81fa40a407b808300c603fc81e847d01c2032c06380c31a8a112c22982ef125a40dc81283c30536112431282f70eb245e43ad87010e26257c0f381ab1eea01647e5811309b50bde1e1931d1f9a3f7a177c44b08a623641e190368137410c32f808300c603fc81e847d002a03840638d45058a0a8461587cb0f921f1c38087090fd600245d280f703ce06bc81a8fcb1bf605147ba80352076044c04d845302a24e4481b8345099243bc57541e79bf610c41778fde81df03fc81e904108fa181417b903b0792113475980ef01e637ec81482a105360e1482190250f96236438080a108c61e9481b843103cd113682080ff207a11f4226870f0fa20e12226d0410c0a19a417b903b01fe40f423e865f07920054150829b070a410c81287cb11b21c0422580e3058e205217bc0ff207a11f422687c90f66197c07f903d0542410c71a82f6889b005407f903d01c212a4227844d1d6640dc07990290542193a302c07707010e1600a80ff207a0384257407781fe40f4820847d002a0384065808300ee3dd402f81af0fd61c6c3e387e70952114c81b858709e64ae203bc0ff207a410423e801501c2032c06480c301ee483c6fd902900ba00d40a2903b07920e145d28fcb0c0a01dc771870508a61f4481b8c2b0c9f03e482146059bf6030c21881131a8a4a9c9c886cf0a2a147481f87bb02d23c521c2c01501fe40f407087c7095230ac229904305ef03e481b41459bf600d402e9029010603fc81e847d002a0384064844f0b9212a4771826d04e21f1c2189025174a00249a08fcb070a40d200ac0ff207a005481f84290cd1005632780ff0196005430080f705ed005632780cb1a8a195c338903721b64ae44ad85ed002a181428a85091eea03dc0a2865f81fa40a20a2c145070303c4759414581fe40f482182a1058a41040d7805f08fe03846a2808312be135c3f290350cbe18941c0902510a2051449a84c5086119c607f903d084a19a607b8dfa8caf03fc81e864f01963f942869037081a109400e90e51bf5193e07f903d187240e420b863fa45e40da30cc0f9207118463d290248137026c04c827103224d3c81242f79bf640f461c842521b640da053c003014e0bda2fdc9a1024229022fbc921230d08360c6820c8beb05d42bb45f39a1e1b822f0c003149e0d6453245a1a0ae420c11d8e528b3f167c4df812316a9167e823812113cd16662f383ec8b2f049c06742a3854628d22c5c35d06b2290a2a8c36516810d7e1ab835f170914b6553835b148512468c08098888b12443de431589ce4eba069c31514021044a0f802d02aa034a161c4e107e5078e0f185e105850b7e00d927e84bf4d44986825f0c8e14b431c84450aa20b7c5e0455192ea1a02222c4450a5b37a40a585f4875314b4a0c42a7873e0bc415383a88a5b0f94a0b8b6715ad0f9655b941716550d9e1b3800306b22eda1a7c00306c60d6452941c5838a23a2155c4c10ab61b1c3eb84eb07ca0aac31b427d84fa001c5ab42cb872e0b2a13ecc430a5a09f43108c3a84fb09f40fb8a7884fb15441a78bf50b1609f461e434f8b16310c61e85b30b2e30fc32e8a7903ee17541a787ed04961fe42db930d175d165e62188a30a5915462a88a788b17310c376861f188115460018357175d14b63768c4089f3240ca1b8429083a37b227bc5411285137e2e189650815136e0a9893902a113560038372898b1a94877811915d51186078859e84670a74119896e83af075c37c82332895111e83a9045047638da218c6871d890f8e58889d916e90a5614a827f279e250413f80030ba20f8c0458059080710241f843e387c6194c14a8ee087c7250413f80030ba20c7a14ac133128209fc00185d105290f7ea33823084cf04c413343d3827a336a1e5c1cf07a637a41e543d382624e3a1e5c89304150efe34b838e874f07d4531437d83f249c21b6c36d0b2e38d21b6c479089a20ca196c4170b150ca61a8832885470cb4151837d04660db427c8dc686fb37b427c8dc485470a8c120823b1ec90dd60b48f7f02c63b9a196c32d09f23da472e8dca86c33b64275434d9e52385c0ad8f8a86973d0c4ff816902be373a1a4cc550bf630a2147d3f31f7a0a3a08dc01902350d1e52d8149153d0cee064926e8663059436c8346865b0db47ff400f86ea2eac53a89e51836308c0078c1c8657085c0a48ee6862b104c20880cb28350b5e1df8e2e8583196420842b980ba018c71442798d360df2121d039090e41020bec67f02f904a61fe80951dbd01f655c86ed156d000e0038de900fa000c982812883df07bc4ac417d82fa3fa211fcf5b1d4d04a633a812884571b3c31f407da70a37a403e800306aa08ac4b88128845708ac001861f025108ae001823f025201f4105800306aa1a9c364814b045648ec323867d039e07241d98619236a0e6c10985f2847f)) (q (ReplayFast.packedGroup 6 0x3e482182a1011a166c04d88230e2e48941368fdf0896408a04dc1ab035e3f2c74b8f74811b074c0d28cfa80ab00d407387b1133e1c0c382876f0fa212ac04a82d2807f039ca23809880270054009842500fe37ea009ceb308a60f54250809b002601541d7803e80ab025c22980e700aa0644a238ea880ab0ebc81a80971bf6017422980e709561f1c3e880550392039c0418d4511be3ee482182ad0012163c8204055875e40d46fd805d010647d40d2871b055a19e4821403fa06a0234047809117263f2c812846d06f22412009c09b1bf63acc814803f0f3a026c6fd90291d6600fc22983d50942004c048846d123900fe229870b0f6a1f2c40a803f11e609b41388fdf208640940ef87a50576099481d8625086d004e8148dfb00ba114c02083d5010635143d1870101c610c412080e11e2a015400980ef207203f48d8894f0d9e047428e851521de00c41758f8081fb01746a28f7502da03f45af90431c2202fc1da84cb079a520428983e1061a174411840fd835e051c820850d04f903be78a83b708f6100418088cb07c21afc26984f30b6604e44a78973033a3dd43fd8fcb034e2d7c10340139e2a01740168103021604347ba8fcb034e2d7c8218e1120720edc23d840111960f8435f80130382081a070cd45023e05a40ad903f1eea038481c80c30a2a3a64016811721ea1042070c1b5076e232c1f084f30ba23a640ab913f1f69026e00a807e812f11fc23e904305ba410203bc01521bd013681282a5009901b6041826304d609b48218097055a1d12026c379010a05ec1ce87310b09005602680ef0d4615d41c0865f01de01dc0c88119018e063c1c39025010e0e0c81a82a5009a41040d882c504e219a407f903d009a410423e80ef0d421a74351801501c23514036805d006a531c4ae9167086240ec22984c5206d01de07f903d009a410423e80ef002a03840788eb3010603dc07e8dfb2052017401a80770b3a0a6c81f90390136030c7ba81e128223f2c0878145012e40d4375870683c300d402e80830e5e1cc4380870d0182038c1638096828b03dc6fd80ef070606740ad8f148187045428a8e988137013414d9039208203fc81e859d207e03bc0d581af03623f2c7ba9035067a4c6a03bc0fd01ee03c4759804d2082030c05e8077028a40e404d903a8187038407f903d002a0134820847d01e23acc10780c3206e03bc2c384f303c23dd408a8e98841f1f8c3e684ae83c3013482080cb09e613fc95c90388187114c8cf8ea8809b013407786a10d3a031c6a280f71bf6030c81b84d91eea05b40ad85a923b23c52061c1e11f96031c06480cb11ce3acc07f903d08a6020c07b8dfb00ba030c4779029009a03bc350869d002a351426c8f7502da069c5af83912085078606380c90196239c75980ff207a114c06188ef205203dc6fd810f102a1c1c3cb856f03c1043e07786a10d3a1a8c0648d4504da09c408741e19c6a40ea026c0f7009a40dc07f903d1bf6047481c81e10a2240fc3cd838083c3013481b80ff207a37ec08e903901de1a7435180cb018e032429588e71d66114c196411d8a1a14840b6404d81fe40f4026847f08f61864821410f9b9a4092026c04d207e14447ba922f01de37ec0ad8f15021e015c27381cb0271013608e80ef0a6201346fd816d02d20cf48d88f14809b14c4077869d0d46030c02681e10a560f04489892122a10786077869d0d460cf408a85211c85047607780cb0192030c81a80f11d6603dc4778dfb20520a7c08e903f03c206a40d68fcb1eea05a49538f1505e24a6a0f0cdfb006a020c077801501c21c5421881e100b2179c0b4820f061a3c5208ed0350186032c06488ef20520a7c0788eb301ee37ec01a805d010613cc077801501c2143428890391eea06b438d871502b61ea42188f1512ae07840878aeb207503be1c080f71bf6047481f80ef01fe40f406382c3206e05b40b4879b1e2a40e429085a285870bbc06180cb01de032447780f71bf6047481f80ff207a031c6a2816d02d23c542d1810b0a46148428d92070f760b0c81c42ef81de03fc81e844b089e114c81d903707864f9407b8dfb023a40fc0618d4502da05a478a805705de042c2e542ef818e030c02b810b09b5047607b80f11d6603fc81e82ef207203bc00a80cb0192030c6a288ef05ee0b0c1969037023a40ec75184f315a90cb606580ff207a038419687cb0f463a8c27988ca858740a47ef81e7238a00fa08ec3c300b2179c344864505860fc4751856f0a22141c08e42f78186032c07780c905de40e407888ef1d6603fc81e844b089e114c81d903707860bdc3808fcd03cd0bde22580ef01e23acc07f903d089e40ec22990370ade3f2c9f2856d0186032c06482ef207223bc814847b00c63a8c6a2850f0a221a947ba8635034e261482142ef81de032c6a2850d08ee4c5a077c0ff207a032c6a2904101de167481f829b20720bbc05f84131fb243d2177c5130a124cf214dc0c70192032c07f903d2082239c75980f71bf600d407e9029002a0bbc81d82f70896114c14d903720860f0c150838527b23f342184385a07a114c81b902904da09d41388fdf204a016474342f785de40ec06380c9019603fc81e88e71d66020c07b8dfb00ba03f4814847d002a0bdc136827504e23f7c81287a5258e410c31282a116be20ec2c192370f9d) (q (ReplayFast.packedGroup 6 0x4c14587403f836e50ca01ed0a51fe62a54136800716e600f45e580030296187c6018c9b25b6258c4f5403d9fe6326454a800716e607d442287790fe6187c4c38c9a806f25b41d4402582c23c0c79582411b6100562d58f4e802711ec2298417007d004600389e2800b001481e8d45248900160088013207211ec00284a11a8a00542cd804d004a00dc6fd8c39016a00f40088037016a02f46a28005004a004c81c826d0dc20d441459029086247340f3404d800a01e40099039036a3dd40dc904109fe004400284a11bf630e40b6815b1e2a013c8aa88c50276156413e4037802a166c0088013207211ec00284a11a8a07240128dfb187203ac01b803da2aa0e6c0598f1508960064029815b095240dc7ba87cb076e0ce201bcd45000a00440128dfb01d6004c81c847b00c60d443708fdf050e0a2c02640259da6432c37d4015800a01e400a801103a606d47ba81b7000a37ec0ad8f1502ee4552008c013207211ec0318005094235140c881a1033e3c547e58107004a37ec61c815b02d23dd481f81b5007a019402a9037076e004401b83ff09e6055c13c855509de159201bc7a10e5a05e2008c011036a00dc37083af00da13cc28b850b072a10c402885e506a248fa036c18702a500460da801080cb06d40d590410023472c2888117002101566fd80eb1a8a1b840298015051a11a47ef936926220a1c026d02908624fdc812403d800a068478a80251bf605a481f80eb033e3f2c009903908f6018c00a8d450b52410437081ab007a40dc029828d08d24c4405681e720520a1c3808aef204900f600281a11e2a00946fd859b006e004c2508c39207200f4026836d207501360028d450dc200946fd80eb03423c540cf8fcb020e0644009903908f6018c232886d065240942188fc7075e40d201ec0eb08f610e2012c0790009004e0028079000a351400991931e29004e6fd815b02d23dd481f81b50a2a4e446a2815704f243b492d849b0af500166a28013206e00947ba8005019a036c01e8dfb02da056c78a805709ce01341e092b9091a43ec20785090b7a0c748f08314809b009401e8f75000a06cc0dc9041094240e461c84ff126a09f201ec0130c7d00160128013206e0054002816d010237ea002cd45002640dc02a80251eea48bc6fd815b1e2a139c02b8005039e1b8409c92670bd20a24164400580aa00947ba8d45002a004c81b922f1bf6056c78a83af206a06b402f8eb301ce074c0c8819d0dc23f2c084803d208211f40028fc72076409431982af0502099a01ec0e7010600547f2903908f63f1c81282af17ba088c821903b055a1d1499a402580aa3acc07384a1036a00944a7815702a64e4478a831b0056040c08a8fcb032600f481c806300ca37ec61c816904fa40fc03685670ad216a48208005035640ec03b8345206a0134157860d0c663d5a03bc3af238d01b60da8157075e184a032c1b502a6006403b403d804a253c78a8eb327223f2c0c981b502a6040c009903724aa43b48208005207500960da801500ca05443a580191e2a009428a903f02d2437c6fd40259d6606d4032874b1e2a00f49538fcb032601540a88025012e006427980e70942005481c806300da40ec7df90df187101b60da874b1e2a00f49538fcb03260544081802d003200ac1d7903503523f1c81282af11f601b2032ceb3002640dc02a8065011a064478a803d09e6039c04184a1002a02046fd805d02d240fc28a850b0a2240e461c904104863efc81d8091078602641d790350bee06c415280590fd638ac997409983223acc78a803d0d9e35141579365075e40d446b81b100d9023678a822b063606d46a283af054e40d437a900705e63f2c0c98739204a0abc7e492dd2735019611584f3036a015400990371d66005402b8081011a01940478091204a40ec04c8191026e0ebc17486f4813337ec01a80e709424cd4995870b20861e8c07c90391872255a046cdfb006a015c27984a1078a0f1c1e183c1102e40ec81c8c3928aa4412032c057075e17da02ac013206e3acc00a80811bf600d402a819100ca40fc0b6842902d23c544a791b1011a13cc6a283cf078240ec7df9038811b015400a8013206e02046fd8065207e05a478a816d129e46c4367810b08523acc073805703223acc6fd80351a8a026c24683f10266139422580990e161c0407183df0861019600a8013206e02042508d4501c23dd40da806518720f0406185150822055c13c90f480cb01540c88eb3002a004c81b80811bf600d481480651fbe10c490b91c50f6101960468055002640dc077903b01220f0c02c85e725320fc40328d0110b503be02a81911d6600540099037010237ec01a844f08f200fa046c0e11eea01540c88eb3002a004c81b80811bf600d42508d45129e042c8d88057011a13cc28b85150a164a1c8779039187224ec7df903a81c301540c88015002640dc0408dfb02b63c540ce8fcb034e139c7598dfb006a12840709039187211ec04d83ed089600fa070cdfb00ba40a404180f9132a410c7ef843127f1026e8148eb30bce178c7ef8431052e3272046c10b0629015600a8013206e02046fd8055207e05b40b48f150216015c003813680ab005400990370102351402a84310bce001c948820a80ab0054911904108fa004c81b80811bf601748148eb301ce020c25080551872) (ReplayFast.packedGroup 6 0x8344e9412f8a6a0f6c097420f839e081a106c6dd0d3a047c189913d0119081e3778066817b44f430f82db10ca02f403c8a34840713cc7c3841105b63b546eb8e5909fe39220f3c659081907860f98b1881ef1bb42e1408180f203dc040847483bf4cec72f8e62839b00841ba81cd02be39820edcf9302b6388a010c0210436090411d8efc839b0dd447541c1838208e411e8dca8383371c1228f7280cb0d7403241b9898218da0d5c653041506a69bd80ae834f000c2a88bda833b154c2a6803c832717ec09181251331062e7c3828e830f097c22c417f8006363a063c115018d005607f801482f7085445241798d9e14ba0b6c05918f5004e020801282cf034c84a4161950a487c0e7904f000e28f40b0816714ee3bec2ae827d069e44548448a530296299a0b3c161150a413c2af921e82c3413c89e8a53000e28f44cf89010ef21fcc6f4861f018a29fc2d9816107a617520b0d305209d00ce17e816106ca00ca0b0c00314a60bf41ad80338c4200ca062c04d00062ecc0038b5b06ae29f2026c04d17f2058457b800716b603140a58bb31cda03143538c5502ce058457b800716b61dec3778c4524c2308439e8c2f28d2073c4f4416782c2001c4a0902d02ce2ecc2f5831f18a5059e8168f570c8e31444a08c21000e058457b8c55063639dc62981cf13d20e6c30f8095189e29f4105865d042e368475893dd1d35058673b930518a50136026800716b5013662a804d039e3a02026c0c5009a46943b9877f13d20b9462a81611d0244f4298836f0bd625c4617837b04f905860628c55176629f4165861f189d01364f482fd009a2bdc6d08a7c809b31540268bb3072e07c443a824b24a21e143bb8900809b07c41b78a7d0c3e07cc57b82db10ca21d403c804c81fb019c84b40bd9f0e431c43a4067a60a059c5c58161119e2e3c323862117122d64522820b02f602f4321863d05764dbc32d86770cf203f41b7814b0862416c03340bd919e2e3c3108b8902ce2e2c5678a4526fa1fdc3aa820b1a5602f45ac81610d4217340b682c500ea091c10a821716860dbc0a5891f0862445c03c817882f7059c4678b8f0c4202f45228b5917122e2c567817b00ea1d420bdc16d058a059c4678b8f26122b3c310820b1a5602f45228b8b02c2085410b8b4306de377421880790c7205e62418ea082db233c5c786211712059c5c58acf148a4df43fb87551a5602f41248b58817b000c05e8b4282c305845c58167919e187c5c74161919e2e3c0b08621171105862e880af119e2e3c5678b910cba059c5a188a902c204ca0b3c0af159e29149be897f0b6d03f65a185d10bda2b3c5228d2b041608bc19080fd042e105c7f34161849a12520aec25f073e05dc22c404583f216d4172824d234a44dc2ca87790ee601143b188070f063f6c13b862d0c5e4944072819308a20ab424281a90e99054e17281f9234a1de43b988070f0623b4372939281f701e403f922f01f5051e0fb85db12c60c0a0a2cf390db63d62099c46f0c4211bc4fa8a6b000e2d340998ba717ee302409c8bfe826704cc6068bf718122ffc1ec8007169a000c53581f70bb61fd43d7861f181644f41b78531120e01d401e842d22860ff4603413987b207dc8f3849682671bb4607411da7be433208cd30b0abe258208bc3191411043e18385fd00062ea2047c08f15cd04360908a0e82131dec0ba8256820f4fec583410384be09fa07ec72712fe24fa050c003157a028405740e78d4a248491c40e39b7e13fc6d340c7865e0552052d39504f902861ab8bee813b383482e82411fd900ee06480c7013a059a00bc03b0ca24dd400b8de90415013e0278a64802f37a400b409195c228ec51181f914b900de5c18ab9165a07cc5cc4017806e038c00b865126ea012c2b780a4802f00dc00b809101ce12dc06c818b014211142bb40178ca2005a073c0911d3a00dc32883a101cd03be1d48d368123194423880370076024415a40e78dc21a5c1c440e38ca2110c1018581059a1904106818b0cd60acc74e884e802f005c42482268143062c9c08fce81230624052408f874e2fa201bc9410ca200dc221803b01221b8434b892904ba3f4c76481cd08821a5c76486971252006c12e808f1d3a0fcc05991c0812315bc37086ad009500de32886e10076194434a86ad0d563f3c2bc8d710ae60634048847108e612d425884b728e621cc5ee91b70d261a9c356862323b6143401b8d0f190e34fa048c6951ae23f3c04884b5096e074a048c6951ae200ec32882b48077194401d80911fa237a44628fa705b6038c14b8291014209545ee8e9d0d01038e04886510dc237a44628fa71fa200ec07182550506076a071c2db0d2e3e9c3288293071202844718681096224c2070c3430731024601d86510ade10f404886e10d2e0b6c764838b071e23a405084b701c1024601d8441087a15bc04886510056006417c89b31d920e3c47482d501420a5c6f488c51f6900ee761803b0ca243542b9403b8076231402540e18ca20a4c14b91c104b22baa066c0070131030e9ef8ed902fd02f61ae8a44816b1bbc0018b4b06c6178204dc9591e1d02660018369271a000c1b48a4d06b2298a04bcac3167a4ea464a408d8246048459f40778006363c529406d82ba36da032c2170009015633e923a809f1bbc52d404da6de10c201ed0a5007a))))) (q (q (q (ReplayFast.packedGroup 6 0x19f40b7804d027a261c3fb877d0f021a120b7c19d1469059e08386c70c42002c1aa913d02ce14ac25e80e7009a073c8188ece82cf1a9c93a913d038e207c0a8412f9c224a244e341078d8e002c1b8913d0d4e3e1494782fb015b1a9c93a9305100900a60978107001604bc00e90e5227a17b4017822d005209f44fa837108264d14500941f039e032c4c489c702de188433180ad0416085c0bd8dfd1779041e005801d21ca44f44fa827d06e21a9c93a8de9260a01ec1f692f70db22014083412f8bda27d413e841101cf1a9c6f491b500f60fb458392f680f749140b2402593ea0092013c10b13964782012c00b06e217b401280270c421e2c0e78a25236a0ec451a9305041501961d6800a809f3ed420240278d8e44f4353822d0036009c01781e90992039a012c00b06e244f45a0821706aa1a9c310827d16fe01d43a892911599002e89e93710d8a01ec027800700162d04521822700c9002e003804f00f6002c3629371227a009451d811d81a60582012c0070c42013c03d800b0d8a44f408e80fd039e4c14097820b004a019459d8ae109ed009611682df004904763778007009e01ec00586c526e244f45b18b4b01a705241fe854101a63ecc9ef8f50804b08b47c3822f1f7a006c06490df0049013e10386dd0d364dc40b3804f09d2198a027c167023a013c0fb8621040e0bf400586dd0d36073c2749305025e04ec1058f031e0e36a4213834e82cf04740278621040e002c362937103ee0bf40b3834f1e7640449818fb52661059e1b18166809f081c00586dd0d361b149b8913d02c208140b38359009e4dc4362800b040e058436e869b040a059c1ac862105fa44f40e784e9260a04ec10580911e1908162a6854109d22a4a0b3cf3b00920b5ca0f8204823b188403d86c526e244f4062811d14ba2a841fe83590a8205240b3411d8c42031403d86dd0d361b149b8913d042a4c14097811d25c2104a10ac621018a01ec3629371227a08545ea8beb17be0ff42bf854106c6425498b909e842b088c03d42078c42081c06293710d8a280489e922f00f64c1408ec2fd041604745ea8aa11632162c5f2411d85fa0ff408e820b0122150480f4207a60a4dc43628a01227a48bc10385d105fa1a9c1058091044e08542188161248a13e210ad13d26e201ec2d98207245e1b1450082fd0ba2082c04883d50bae002c3fb877d0cfe13e41a78306840f0d64171807b0b660f54005916283db258c49f411d86b2150484a40d58822104c01781ec80f71884103811d05fa002c3629371227a0354136820b00f632ec5f68ccb157600dc1ab90110a76316203dc2fd04da082c3778be1155a2b9410d83572022311c2118419084e403c805807b1bcd035606a86c5040e41ca06ac2070d8a44f406a8bed0dde2f8206ac207023a002c362821f03ee03543bc87f326f608545908a0d198d085608e821f03ee002c06a877b0fb61b149b8821504571bbc65d4215842a002c36289830dde4c0c653421f840e1b1466a4215840e047417e800b0d8a4dc489e83d5260a188410d820b042a2c9c58d8ae315f228cc0fb853b0f7d085631083d5023a002c362913d042a047417e93050c42082c89e86c50016081c1ea821b26e207cc1158357043d08ae915804d202214ec659421594be085455a421f8dde2fb210dcbe119822c8410ac2e303f24c8206ac35701a9081e36e869b040e073c08e82fd0c4227d429f4207825e047417e81cf02764dc489e8e3b043d04be0e8807e823b001c3628b5d0d8a0854103913d168e04bc5bb8a490dba1a6c3b59371227a46d408e42078d8a001c1038b9c842b1b149b88214825f1b149b8812f042b001c5c0412f800e04ba107c3dd20d21372097d13d26e21b1436e869b00162e7410789c9168e134c09d81490fbe14e477c857d263215d2005c12f0dba1a7408f83130d8a08541de86c500161b7434e811f062604bc1078b9c8017085409786dd0d3a047c18986c5077a073c092800a841b1bbc657412f825e1b7434e811f06261b149b8913d0436083410a8a93042e08ac1ab8b70841b086c36e869d023e0c4c1068191042a08c42fd4215823e0852118c23106ba04ba118c6dd023e1a6c275820d0322086c09786dd0d3a047c18986c5227a089c00282170bf50836362913d044e08c4106821b025e1b7408f869b0d8a44f411e8005042e26843b586ef13ad08f610d812f0dba1a7408f83130d3608f43b5861700ca04ba11ec9c306ae2682106c21b025e1b7434e811f06261a6c3629371227a073c275803d0afe089c106835900ca2902106c005042e429c29e820c8463086c09786dd0d3a047c189869b09d62a741118b7c8437049410d42238d8a44f4118421b843604bc36e869d023e0c4c9b88b870446019c52784bf0c422d8c5cc85bb2142210a111c21b0dba1a7408f831309a6073c4fb421b825e1b7410d8223024a08f429c814900ca0d7447f8f9a847b073c36e869d023e0c4c09189988463085c1ab822b800a089e3c98fbd0765088e092821b039e1b7434e811f06264dc409189c484371b7434e811f06260494103420d9d22427a097c6dd0d3a047c18986af0d8a4dc489e8621041a2d045a38a3b16762d141fe8215025e2cfa10ac6dd0d3613aa106c11f0dba1a6c27589f50c4244f40928bcd175a1b145e7937117922eec2a7803d039e) (ReplayFast.packedGroup 6 0x144033807b11a61f743be873f032604ec1aa88f1060e29540f89399000202544328a2280f726848538a5702e22902033c0610031014600c805100c315040b04055a632031c1c540518c42002c1b889f5003244f41d683b10396073c98284f31c76064410580511ee23e8c7c9829f22ea3a340d0936909e20fa47d6405189e605241a386ef14c900c61058ef91e1a052404840198032002c1b88031148644f452c82e306aa1a9c93a8aa5260a37a451690dd154100c600c803100a227d4310805500160dc41aa913d0f16064c30f8a57152e0fa454c81ed11e10156005837109a6049409d862102c20fb41f4863a80a300c4005801906aa44f402889f500aa01840928621015a073c04f816107d206744864061a27a01540e7803c80ab1e2c30e82aa80a3006402889f50c42002c0b085530b360d5489e878b07da0fa454384a5057e19dc19d861f020e42d41178a99251241342f890a880a3006401889f500a2002c09284d302c2154c1aa913d14aa0b8c31083e912190146005812509a605842a98355089612941eb88c10fb21f743d6877d085646a439a816107ae112c2a9859b227a448c33b833b0c3e02b485a822f14da17c48264031801600641b886a713ea28fc01880670c421e2c0b08a4107da49148914031839e002c1b886c7227a0144098861f006101460288f9f24750146005816106e24bac52081930a9a3d2c1ed8621148d006630f801880870fb41f9805304a500ae1d88166804f0184a0340218042431c116822f0316489c00d8eae804b431c74f862880330094021802700160dc40288018805302344e981251379006605482db005600a4054913d01e246bc00c8055050e48ea015c02900f201ec01540a9805201e403d811f227a05bc0b380b3003246ba014c00b0762219403d811f005246d40b3402b823e059a014d13d235e1a9c89e800b06e21b1c03d80a9005200ac00c802d075a3fda014c11f005246bc0158019005a1334064826304d243944d7859f01ba28d420786a50b8216fc210841910a63ebc7d840a980f6002c1b8913d015246bc08f801921ca28d406489af02d2365a064c4cd09d500a6351811505f600a472140a9823e1b1c0058371015226bc75f815f091102a626092eb0a562864294407b823e002c1b8913d218e08b47c3822f1f7a006c01580c901b2439402a81510316230c0f189ae804f010c363913d004e08b4117802b005e036406e8151081e3e72038cac3158a0e5c56c40558152489c0554027808600940138055227a002c1b886c7026246d40108051a47601062f281aa804f010c363802500160dc489e803101ce009a018cadd0276103c96584c10269009e02186c7004e147489e800b00620104016812e808344f48d74031806246bc1b886a7005600b4840811500421a941d586210cfa3fdc03885ce8063006400e8029a4f20542013c043004a00a4013806100160dc489e86a7075a0ec41a5802103be0a7c11d8dbd1b4e0c940d6803100a20d440594031a61236e46da800101ca01042288031228e4a242368dbb08462eaa018c26d22ce25742428dbb0cee3702014c6c700160dc489e86a721b60f0406880db093600a401881510a5213044ca83b1004100c62668529022a17747d7402985be015c018402780861b1c012800b06e21a9c0148105078201ec013942a80f7002c917913d00f50416005922f0d8e0dc489e813100f736ac78f81631dce0ec48d780210bce3eba014c0430d8e00940058371227a01ec0148105026306e409d410580160dc489e86a71b563c7c0b18ee7076246bc01086e10bca3ed2014d20900f201248cc91971e26000401482751df901ee03d80e780fe4394065947a80f74c2403d9289081e4b2c06d80e702761d2c9f340e79e2e36ac78f8f1d1e363c842ce836c80f700b456e8dab1e3e058c8d78ee6809b104450084ec808709f4026802500160dc489e807500f6039c10b91b5023e09f4005913d075a04c48638e9f045a3e1c1178fbd01aa0e2401581d501b2063c0aa834b03f648ec0ca8e491bae076c1a68df31bbe0fec082808704de010c37b824e832b047c0af8dad11d6370c6e2826f06f2194c57641319c0a057c71d8dc681cf2d0409089d480f701ec005827d00ea44f402683711682085c1aa9305159a1d446f48b7e80f701340058355227a01ec0738adf03e60c1c6f4877913822f52073c00b06aa44f45068bd902620c1c3bc87f326f6039a098d13d03ee039e0f28bd480f7002c0268355260a0b8c13e8075042e1d4c6f48130809b09f4026800b06e22e0489e8bd701ce31ba026c00b06aa0dc4012913d17ae09f403a804d0d4e0b040bd807b06e22e04503812106aa0f541f38cb32456222c58d417ba45e0124278404d9702281c480877b0dfa048413e8c930a9a05ca012c00b06e244f4012861f009a2e045eb89f518de09f4073c621027232ca026c61f004a002c1b883550c42041c4fa878b015a073c0ca80e716ba01346188bfb02f607dc0ec8878832b44f400581cf032a18843c5861f020e0dc4097840f04160374117816f146a05ee0ce8c470a9230c20b7c3b10015059e0e68a34828f083c3468146826307dc0f040299e3a000478c8bf11e2d009601285ed00160dc41aa913d0d4e27d401486210f16041c93a91b502ce103c09781cf01ba082c098822f2476)) (q (ReplayFast.packedGroup 6 0x2acc0fa81910046000c13685d10b8a001c07e820b09a2101c1ea800c80a3000c36a905f0d06376a026cf2b1f1a056c70c40298d5615ac9a98d64801701341ac80290d1601341ac80cd0052002c30f8a4880170d540268359019a03f44b880291486002c2af8a41097e058429886c302920ff428287e10faa22ec0e78998809b000c0148099009a187c52f404d8132013402a835512e201443538029000601dc2f08a5914ae22ec3ec87ff07ee49d4530405586aa157c00540518052000c02681cf13350136014800314b61bbc2f0403f8ca2469a014d1b506c600a40e780fd06ba02d2014c35d00ee000c1ae809906aa002c01f836300ea015487e804d0ab600a475d861f045e01446d582db047236ba026c07506ba0d8c04c8355000638ec5a0804d0c3e0b6c1138b47082607041fe806c80ab26f4298855d0abe16a471d8b41167e00a445d80e30fb236dc3d6842d07b62d1430e81fc80a301d41ae800306c626f401f809906aa002c028855d0abe16a42d68e3b16822cfc01488bb1b56038c3ee82351b6e1cfc6d490ed2732025c0b6846c80a301d401f800306ba02641aa800b21fa01342ad80291b5608d49218da8809b01d41ae83630132000c5a0861f0c422d1c048820b07fa104c6f6403f81320d54005800305be04ec27391430abe00fc75d90fd02fe082411481e702fa1a1a01fd305013100c636786ab0222242a012c025026d00ae074829d220208ca012c02d1bd2123432286ab029a1b3c9e8812d0a32133417a90f480434694099401b90a626bc0fa8192803300fc1d940139a2e1b82007c59315ad000630f91b50c42006c4fa83ed0036003c4fa8001003213cc0058371227a004c010866306763d04117802500563ed4105946726620b6c0328e63002a2604223816b1bae38141018325177100ae89e801909e627d400780130042507c19d822f000219fc15140258016006c00083712346102401540219e82055a009c01909e644f471d801909e6002c007801b0cc600041b8913d0d4e00847c38fb504161024a299331025e16840b280611cc606441a88da51c92004c71f402180160064279800f0036198c4fa800106e21a9c05e802106623a7c93d8a34804313cc33180c5027a406c1a486ef0615006e981801b0bc63d5a00dd13d003627d4920804c8037187c9178021003644f400c84f301860004500902f0545008601085e51ead008600583710421006e00d800b06e227d401080590bce100a010c62100160dc400d881909e1006e00d84f10092002c1b882df15ba0064279913d27be003c028401b80160ec400d861f227a003c18b401ba45e003c0008019227a13cc71d90fd25720a8a007c1cf0016003c1b881190d4e1cec0e7800b001e05ec00c84f3227a131c4fa800106e20eb41d8923b0036187432493170176008402082a280433a7c1c58f4c8037003c4fa800b039e0dc4261853e801f073c00c84f3227a38ec30f800b06e227d4000801909e644f400d85a521da104c06a8a010822507c065801d015604ec279800f00424334014401b80160dc409d8001003244f400d83bd004a46d4010402596ba30c488a8bb4804301d42a08dbc8037002c1b886a70dc201040058371027600848cb83ad06960ec400d8001003244f401593f3004a062c0f18071135e24446f480308037002c8cb8371027627d4000913d1e6603d4055801b045a00aa010c00b06e204ec4fa8001003244f402a807900ce05942cf83b108c200841cd406780f20fbc95b822d01e61664151405580160dc409d89f5227a01541f7822d001648bc4fa80010b3200aa02ac00b06e204ec0008019227a01548da816500560eb41d893f3004a062c1a581e300ce01c202ac00b06e204ec0008019227a46647c3816500aa0cac1d88bad0a720182033caf1222a2b6a02ac029077a085c0a48f7d1ef23ddc73e879b1ef500c6570805500ce052401884f51de5019e0fb89a715c21f7c1f140618b3e398c6de405583e607dc2b8405180020064279800b227a0ec475d90fd04521034151404d8c3e08b2000c01900c24c140338001001600642798371227a01ec1b0805114760484018861d14be0584026906a80a344f4005801909e60144000806700f60d841b8814900aa3be409083b11f26023474680b300a613c2046c09504ea28fc7b88655041501560a484f31442048402a407b80ce002c00c837100f6052404681711441023689e800b06e2006427993df00a20b7c409807b02923dc41d891551d1a09d47c9407b80160dc489e8a3b023e01441aa80190002019c27993df05be2b74409807b01220c1c3bc87f3144629748aa8ead012a29549bd820114c101ee08f84f30c3a292c0b08411025601ec52a8a230252297a03dc4f30292034c5458e8c80cf0144005801909e60dc489e899b0292019c08f93df05be01ec4098f71134e187408e89a880f7019c000873300160dc40288add00021a9c3db84c326064b742e3814080cf4bdc0004055898e3be2000c00b06e201440c9813b003213cc89e8067000228ec0a48e3b1df1000689e800b06e20064279805100ce01ec0c983550002222c88a899b11761f743be830720ca0242000d13d00160dc400c84f300a2019c03d819302760d5446990890fa61dfc000899b133a052417193951df20e4c02a4001803244f4005837109e6) (q (ReplayFast.packedGroup 6 0x35942a589db0a6d0276353945900df01bc038c6ad001501be04e869700de1a441d791bc80df027434b80ad013a1aa4356833500de514c69b406f813a0cd403286030d521a9c35681f105b600a41d4804f00e201ba056c3b1075e4bb2055c6a90d4e1ab410580ee813b1a9c35683730d521ab416d820b0d4e0272052c2370009027669b8027804e0ea2045cd63083e3582038c0030d521ab419a83410a2234dc6b48d5d1ace1ba401b40658d5201863538622808f1aec1cb91348067011c91d8032808f00cc30f80330002011c0b093050c42001c10586db044e19f48da8430808f011c9828032808f191c019814b06de1b2400180010a62001c353861f0c4227d4339867d0cf6058410580c5076604f48da83a5042640546c9900f086202741128399265a0d0434f92411ed6402424c900d03fe15b40bc900b008e404a019cde9018a00cc13f8de9006603140388e84806702ac0458afd014a37a406281f90066062400b806506220fb445b8061077d019635588b68067022c57e8de9018a07e417e803317fa46943bc876318be41c40a98c5b0c8e3d5c0b08c3500ca510425a8085184d02966f489ed014a000c0458afd018a07e462f9071015a2ff48d281530ef2316c3b18065096a0224613818526b102b6052800301162bf406281f9002e097c9868c2718b6092c04a887704f630d428f8760814b022c57e80c503f22edc1738017184e02541b388590ef21dcc3b1877f26e641c412582e3123605d41c693a707260292045c08b0157001c5b0408b9bd2031417e808b184e194c7ab8c3502c25104042408b802e022c0f282e717fa001c5b082e50006316c0628261209d022e307880c81034224608406d821a03f2028ceb700da3194760404f814e0c7a010c02101f9010e3448042807f1bbc55640319546001c5c08089000214c403d804f007e157c649827d00a22c6c0f98907006101465068088809f32ec65c820d000e2e0404480010a62157c649827d024a1f04018403f845632ba018cde91965009e37680368027334c2ef4011907a00944b2400d8062000c3768027001a014449e83770ca600fc0bb81cf03920e940e880df096616444e3849d000e305c00889f7002500fe32983771bd2000c1b5803f0116013c040840b039e1b842d683368103000c04589c705b6194c49e81cf047e06043b8403f86d60b6c329837704da37a425a803f039e04ec4fb81d103920eb404086e119c2347c68c8d1500ba03ac14f82cf0ed202ac004829117ba348a055cfb5125d01460068de9004e000c37680510ab2001c18f80370416073c328813b13ee17ca028c6ed004e00340558de9015a01bc0038050815b37a4001836b063e00dc1058d3f24c102ae6f4800301560dac18f8037041619440e786e11eae321c89240ab8a6201bc6f48407000e028c26f406f915e4e1c05881d1007e238c1d9405180060c7a006c0ab0da61bc400186ed00a22c9400689230daa1acc65040518de2000c3768377007a014436a800700b603f2028c3771901009e07b8003004e1bb436a86b5000e2e1c02881f71551009e6f486ed004e32da02dc12511c900c617890b326a24c341cf825f0dda016c07b86cf015637a4037835309be102c08986ab098220f44a08b33006102ae369855720e1016e37880030dda1b4c36a86af0d66016c665815d06d603f40558377007a192c47240ab8de21b4c592800d0c36248a02dc2f121664d44986839f04be01bc1a9805b272101be037936e80b705741b58de905e242cc9a8930d0006016c00b831e80b706ec32982db04aa074406f805b253901be15b8e0f0c06194c16d89c7097206cc42540278d6a01ba011c023004d011601180448153008c26b40098046002204fc02310d502660118fa4812f008c060409180464632046c0232359021e011915880e3001c03886ed16c607dc0b04071800e000c3768b63010e30dc205807110520142043ce6b000e000c04388290dda2d8c02880f70816137c14a88d5107a0092043c7ef03524dec2c48f2f15f604941bb8c32810b0f740fb807b028d00ce0018b6100660b9a041c41507b216e203dc007001501e62af800080ef156c0004071824a4342036ceb7090609cc7fc406780ce0d7c29640678006069c52c40658c8e02249ac8667049647543404061879634e202ccb6d139a025456b40559d761caa023c4ff04f9008e0038023010a021c02c80030dda238444d8de900aa07dc0239137131e040c48c40599bd20164011405580aa008a02cc27f00ab1bb44be4047a6f64bfc9624023808e015402c802313164b1440480611eae252202cc055112a008c4c592c510161d9c02c86531171016604180870c0d008e323802311721b8404180870d5a1b7c35586a911b625244bb80610eca3f6a011c02310c2020c04382ff0c9a2524030878900b2245412d86e10d5a0efc68188db031a04fc0938d1280b3223402c40618046218404280830e7a4b4402cd37511b501566f489768047073c0118047800e1a9c02386e08047264c377896a801b00343698951052a001c376827f00061b4c46781f90b1220a46568050801b001c37886ed1566003466785b50da609b42e880fd04160cfc203812712824292006c6f10dda2acc0fa81910046000c0818133001a332c9be87f70efa469400380fc801b1bc408181330dda) (ReplayFast.packedGroup 6 0x10246738ce5013e0694473400d80121aa4355800d0052010c6bb83c124aa1234697815b1a41010e00480390dbe143402d85a7017e1a02014c00d0066002401c86a70d56109402180291ab214342d385608053003401984250086002401c86a90d561b7c3568029087e12d402d805f2612117c2b785ed0c1234346a681d71a7e13f40d1805480bf00240068033084a010c01484b500b6017c2908d2f09e619dc6c582a1096e112c07486a90d4e360c1dc8623090a002424d85ed0c121ee46a68627055235440e28d6e80bf002425a849b0d2a43b40df405b8d4e1aac28685608087002401c86df0d0204046c24029802a0022006c03300121aa435386ab001a0fb40148023084a106c05c8d7b0b4e06f2011c0330d521aac1f680230051003601980090d4e1aac00680290086109420d80351af5010e01980290d56008e00486a7006a017a006c00d004635f201ac5a70ad5008e35586a70ad616a4004400d8d521aac08d80330012107c00685a90d561aa408d8033083e0944006c44b00721a546c28d5908ba119c0748d831a1a00d400b94010902064424840098d521aac34a8009001a00cc030802300520fb422e857280530b6421384211ae5008e0218061004600cc014800d00121aa4355805b0b3612d41f68063084e321c68d81cf00cd018e33b80e900ba362c150848b00c613cc1d68d6f03621ba4945809680c71aa435583ed1aee47745028d4c80b70024247804300c2008c014800d0d2a19dc02d83c90ae5016e34886a70d561a54206840f0a5217b49a980e900ba1a9c6c580a91ade0ccc26a404380c200cc0068009094200e435486ab1ab210840558d5507da0f044ca944f096a010c04e40238066003400486a90d4e1aac0118d3100c63624056856b00b635fa031c033001a002435486ab084e018c6bc402380661aa434886a70d561a540a183271b1214a421380230a65019e35586ad027500a6004800d00e200a2031c3ed096a0672014c6a90d4e1aac0198029096a16b41f68d65084e357a030c3270011016e20d8023896a0fb46bc400d8d221a5402d800d19ee14a4011400d8d4e1aac2b3853100b6002425086a90d4e1aac356832307f200cc14284b507da01c46778ceb06220dcc0068f97085d016e00486a70d56016c67b85ad0ad5016e01c8ce90d4e1aac36f86ad190e338408590532662337c14b8ce504ea0bb401940238d4e1aac33240098012008c0388cea80470024030805b19c602d467b851519e2018c67a8cf908fa02f427986a70d5a008c67788cb0f460dcc199833500fa33b2011c0b5001233dc02d8ce319ea33e423e80bd0d521a9c355856b07da046c2cd844b22be12b49098ced0f8e339c0d880228013018402d80b500721b7c34086a90d221a9c355869500ba5144033807100de00cc20f842500d60fb408d80f9089614940458d7f1aaa15ac8af847d0b3635ac00484ac80fb00e40d8809901220a7c6a1406f89e6361428a8d7b0066361c24380711ac600e46ab94510d521a9c355841b1aea046c909915f1a9635b411d829d036202dc2f6862280d735dc28a805e80cf34b4191803301f2109469440098f8e0a7c0044061816a00e436f86810d4e1aac05f806f00661a9c355856728ad017e6b98d75083e33ba02dc14300721b7c34086a90d4e016c19186010c45016e05a80390dbe1a0432d86a90d4e1ab403081f10416017c02d80670cce188a033c6a70d5232d434a8cbd10c610cc2b9405b8d4e1ab403386a928ba196c03586ed0d561ab464b8b8700b6115a035c6ed18e609fc00680390dbe1a5441793c325be32fa02fc0390dbe1a0435686a900c21024060820b04da484405a86a70d56017c6c38cf91ab635fc6a7829d083e11ec11d837f12d201ac2f7807d0e4a2a6a035c6a90d561ab405386b50daa20a43f786ed153a182c55c405f80be06bc27f806a81831274924406b807235ec6aa8cf11a9202f423e829d0476021a030c0390dbe1a0435486a70d5a0304030806b0c064dbc30a8291004e350427f8d3a80c31aa4061806080fb1aa4353807c818700e436f86810d521a9c333803300fa1a9c35580c31536151c55e40c38d561bb454e89b7157d030601c86df0d021a9c032860300d6502c55340bd807251440768ce8816b14c42d780b38d4e1aac9a9406b816601ac672823b1a6501ae120806a816700e46748d35046e350a058c297004d02b635386ab0a2a159a055c03919d2109c6a9409d8066155c2a2406f8ace33da01cc2db24121aa4356820b00721a9c05840398cfe01bc01c90ed0d521a9c35586df0d5a188c16d8857041602ac28183ed013a009c67f409d813a00cc03786a90d4e1aac5808b0b160a2c244db8b0280730274019806f0d521a9c35586ad0cfe02cc6bd84a308520fb46be844b0ac20b6c33c859b0416360469d80ad08fe00e421d40b38cfe00cc35486a70d5a107c16d820b004e34f204ec6a90d5a09b4105809c8163009c67240ad806601bc35486ab0dbe02ac685841f084a3424683850307d902ae35486a70c4601bc35586df015634f405690ed0c1219842358d4b1aea08dc1f440ad806601bc35386ab1af610842b38d84815700cc03786a70d56107c21284290156159c6be40ab80de1a9c35586610ace35da04ec09d04da0ec40568071015502b6019806f0d521aac35680a71a6e)))) (q (q (ReplayFast.packedGroup 6 0x130427783d5002e2354001806100961b8c377802d03f2013c2ca80288097005c00180fd1a0a04ca023c8c311aa0ddc5984043824a01d201dc03b0392010a01dc03b019a003c003825f26a24c3401481890496029c8cd883f03e60c1c015877901421d8c4038de904f6005c738882a808700ec066800f000e0dcc6f4820b004e3c0c3a58f6b039e011c09d81491ece016a01dc043019a003c01d800726a205d40158de9002e02749bd81910fea1fdc39e877d03320c1c02c403b8056064401d804b000e0162025c03b0096001c04f404b80760644066800f011e001c1b9808b01064a9c02585010101012e066813b00961b9c79e408f8b1a4ffc0038191019a0dcc040c0ab02920e6c741403b819a003c17e8373011e23c43bd873d007616349ff819b05fa064406680b91bd2052410580a31ed500ee00780cd011e0bf401d82fd03223d8c041403b810200ec31885f4811f37a400b80a9011e00bc41540839c9a0342040c081012a02a203ec02f2455008e01180ce801f001c0e7800f003707bc0058001006a37a400d820b0056214c0f783ed13e6008c041802f024227c2022c67d0071003e0e78079001e033401a802b073637a400b800700fa009c105802f1d42402405b922f002701bc6f3400f80f202246f4800700f200d4105802709aa005c015807d005e003c08f88d50d9a01142ed87f50fee1f0c3b3801304be138a009c0791bd2005c017803500560e6c0148013012a41fc13d86271d6101f645e8121014101161aa800700f200d46f4866f0cda199c0e883ad03922f0406f86b90121004e0038079107e01e401a919b015a37a400b8029019a047c46a81f9008a01f44a080a1005e165417082e3008e1b340c3839f002501ee045812100f5028e01a802680eb01ac4b1837c80e31b3c03a404b806a012c2508071107e37a425a8017117a0164017845b0f8a1cfc0cd819703de05d4726404b806a00ac45e805901a616bc1cd8de9002e00bc05183ad005a3b449fe84e11c9a401c02585728147033476580a3004e3a82069c05901a30e6c04d4033882e00ca064c41b0065031e20f8032818b1094019407380e600ca02bc3fd006500860018020804b015c01240af8c424902004c793057a002204ec1f1279a009a048c0910052005c04e80ae812f0b9417180968187002c1b98569108e4042060c1f9275a01aa05fc4a5006502764a3809c808700b401440178086005a027c043009d01b6021806c80b3010c02c400f8086003a05ec0430609023e021808e8177010c08740b98086045a04dc043013502de02183a2816b010c9a640b38086315a058c043167102be02188dc815b010c42f40ab80862e12054c0431789029e02189aa8143010c4fc409f80862d2204ec043112d02660218c18812f010c5d440918086245a045c043174502060218ae680fb010c4f0407b8086287a038c04315ad016e0218a08808f010c4ee403b920204849cb4029806a00ec021807b182a2cd400380af1bd2005c0fc807d005202048d287790ec6286c645839b01ae4dcc27d84bb058a04840518b288077010c00380af166a37a400b81f900f6305404091a50ef21fcc03e8455005202244928cbd09861dcc3bf82e519ba2634267849328be072433788df008e060c5f785f90bfe016c42e807100ae00ea014c043166a001c0578de9002e07e403e8a1b005232a2040c043000e028203ec1cf08a901ee0038de90086201450d807b002e02bc59a802b19160254019804302720f645f791fb222101ee0218abc80eb0bc4029407189862124979903305620f54490807d0ba50056019889f002a1e5200bc923039e248c50a80751946005c608807105fa01ec65a93a7001605d438f407b80f601c403a8ca3002e020203ac377165609b403882fd0016005c6088a15024246a43bc876307ca082c03a8c83012a09ec01681dc80eb2adc491807105fa00cc328808b00ea03ec6d44071800e2e5a00bc097005a001c01a84c30122005c5958a15190602540668b97172a0f9403880bb060e04242bc4097812200d400b8a151946048c003831107da04ec1f2820b1e0d01c60388091839e4d5a045cb97001600cc08f8ab700ea1ccc1f283070ef61bf40e78527196a15040b9407d8b622262038c121142901be03a803280d707e4183400980120382033c0090731019600481ea80c700247394061801222da02fc0092471016e004881080ab0024922405380121a92027cba305ca3062021cde9000e00d401c8651009d00e600486e0806b0024948402f87b200ca016c00924e900ae00492608053165c011c3db006500268da8008801b00f409280fc8013002435486a70d5a00cc0068029084e008c24d80390086070c2909255081a4774055802f005a00746a392af01ee056411d8d39149a2adc18d81f90055008e01a800d006600a421084270852008c25a8d7a808700340198029084e1aa43558035007212d41f681631a5100e601c86df0d0203e4a264029805200242d5803581660032014c00d006600e436f868119ea10742118cf101f233ba006c00d19ee002435586a7008633c4019802919de105c01a8cf48053019435486ab001a1ab40148b1f00721aa435386df0d5a02c467240298bda1aa435583ed007233a400486df0d5a119c02983f50d0233d41f98cf3093e19bc30180bd08f2) (ReplayFast.packedGroup 5 0x1b6c0098019001201e40018005003e21544478463119a47da00fc0050032002439987e8800b00d402a801f00260064000922f000e002c001861f14020ae4310820b09ce138400480790dae017c71d821d000a08840228ccd086201b484e806b009a34ac01b83eb0b06366414e8275010d007e009861f0006006400086c909c2002403c86211d76019c00f86a1268e00e432893fc803f004c001821d0d92014c37f8e4c8033004c000801f24121b6c00480790031007e9798013001201e4000800321fa187c0038add08221b6c00580111282478a004cf570cf6004c00091b5000e002c36d861f0012000c00890ed262e47da004c0132476004c00084e709c2001c03c80030db6187c2f1867b005a4c144fa80690cfa02bc00591b5008209a466c83b300b64e440048051044210c451780bf1451005e30f8013806a007c01d80230986007c0078089000e00d4038801306361b340318029001600846f480270416005c0118025009248bc9794021a6c600848a94025805201bc9bd8de30fee02d43be80ba8027007c0118007001600d4007800306e607240ab8de90416009c7818f6b0092004c05940219bd2030400b401f80462504003802500460ddc00f806100ea00b410580270052005c025808926f61fdc3b3877d0042013c13d809300ca00ba027c6ef016100be01180030ad2211c1e88f56803f007c0128017000e008c1bb802700ea012c01785db0fee1b8c02c804f0efa444405f91fb004101d6012802306ee001c013820b0006030a038ce6b0047008c8528075024a001c01186e300464294184802b003e02140384075800e008c37140599662254404a801e8047073c0038de9006a009c015839b013602f402c8de9002e003c01140719bd2005a036cde71ed6056c781406b818e129c79b405b8f4e067c2bc40118022016c71380c72115016e01980c51c51000e003802b0005013e598801f009e2544017830e809f1b8c0fc804b806a2cc2001c37700ee37a400b80cd0006012c03081cf166200b43718029012e4372025c077019a37a400b804f12a2012c09086e2809f37a42a1404b96621b8c03e801e808f1bbc5b740258c360222001cde9000500468478e2d0192424a001c00700ee00440e7804706ee047c598801700061b8c01680c1005100461bb8011002e011c01289651662012c017802b003d0046023806100221b8c1bb84c100e216c4023811f00062cc400b81f900d61de43f985d9005e250400f40478006130446a88c309de005c1ea8047009e012c03885b10dc607e42ec87f70efa01ac03686ef00f5012e02586e3002e000c0fc86ef09a20262027c0471186)) (q (ReplayFast.packedGroup 4 0x4c002800700060044000855d003e18ac006401f80260004003800b0022000c09d8531003e00640a2401f8026004400380030276002c0008017003a36c436380c500123cd428490db132a0374781806701490076917919700fe439479a8f3901960074019840f1e6d00160098017000200140188abb0aba00fa002c013000e188401a800b0022000c0c9813b04163c0c01b86b1002600d431080070016000c0028971005628b455083e90085006600980010b5a03fc0088007000600648da813b0016064c0e992230cee19fc6d88f3f1e563cf403981a500ba0a84168848b0ede023200cc03500261884003820b002600042d680ff0022074c75d91b50c3e19fc0da81b708620864117401580de36c2008c01313ea004c31080070016000c1f6861f0002073c8da80150ac6132401c85730cf64c2400840058026000436d8013000e000c00c813b000a00042b1800f0016007c79a802100de36c42d291971e6e00cc79c40218056001c00193a2803f004c0038003003204ec00280010ac6003c005802b245e0fb46d8861d00de29245008a4300ae3cda00cc013000a000c14c8000800b004c00380010aba03f400280bf0056011a004cdb1018e3cda002c0070016001403791b50026000436d8728800b004c00380010aba3baa001c0130002) (q (ReplayFast.packedGroup 2 0x4409d8017003a00646d88f3900122804a0f8f35018a3ce2002c00700160044001813b002e0014006801b002a2a4a00dc013001a0014003800b0022000c09d80170002157401e801d1b6201bc0a7400d800e000c008801a800b004c00280070016000c008813b002e00040068563001e005600e8014801b) (ReplayFast.packedGroup 1 0x26000436d80130006000400284f3000e003c2b14007800a13cc003800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34995 : (runProg 6 (evenMask 217) (s34995,get4 s34995 0) p34995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h96 h100 h109 h110 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,Z7516,(R u1 Z4 1)⟩,⟨Z907,Z5017,Z907,Z907⟩,⟨Z1788,(R Z5541 u127 127),Z1788,Z1788⟩,⟨(R u116 Z2645 116),Z6812,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4152 u84 84),Z7719,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1106,(R (R Z5134 u84 84) u100 100),Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z5739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6906,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4368 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5258,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩,⟨⟨Z628,Z4702,Z628,Z628⟩,⟨Z1484,Z5385,Z1484,Z1484⟩,⟨Z2408,Z6650,Z2408,Z2408⟩,⟨Z3574,Z7226,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,Z7557,(R u65 Z26 65)⟩,⟨Z943,(R Z5057 u84 84),Z943,Z943⟩,⟨Z1827,(R Z5657 u100 100),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6834,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z289,Z4192,Z7769,Z289⟩,⟨(R u7 Z1139 7),(R Z5159 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5775,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6949,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4478 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1349,Z5293,Z1349,Z1349⟩,⟨Z2233,Z6154,Z2233,Z2233⟩,⟨Z3425,Z7104,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z689 80),(R Z4911 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u96 Z1581 96),(R Z5414 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u64 Z2462 64),Z6725,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3644,Z7258,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,Z7594,(R u1 Z42 1)⟩,⟨Z982,(R Z5078 u84 84),Z982,Z982⟩,⟨(R u109 Z1902 109),(R Z5678 u100 100),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2769 u125 125),Z6860,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4254,Z7827,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R Z5192 u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z5838,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z6982,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4564,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1384,Z5318,Z1384,Z1384⟩,⟨(R u12 Z2251 12),Z6390,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3489,Z7137,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),Z4941,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6747,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,Z7289,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4115,Z7639,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R Z5098 u84 84),Z1067,Z1067⟩,⟨Z1956,Z5710,Z1956,Z1956⟩,⟨(R Z2849 u56 56),Z6887,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z334,(R Z4311 u127 127),Z334,Z334⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨Z2164,Z5958,Z2164,Z2164⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7027,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z554 12),Z4650,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1404 12),(R Z5361 u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2289 u100 100),Z6542,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3530,Z7176,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),Z4977,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨Z2596,Z6793,Z2596,Z2596⟩,⟨Z3718,Z7492,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,Z7523,(R u1 Z13 1)⟩,⟨(R Z911 u84 84),Z5027,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1805,Z5566,Z1805,Z1805⟩,⟨(R u116 Z2649 116),Z6817,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4164 u84 84),Z7740,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R Z5142 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R Z5746 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6911,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4388,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5264,Z1316,Z1316⟩,⟨Z2217,Z6074,Z2217,Z2217⟩,⟨Z3373,Z7088,Z3373,Z3373⟩⟩,⟨⟨(R u109 Z635 109),Z4714,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5397,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2425 u45 45),Z6690,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3595,Z7233,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7578,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z5062 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1836,(R (R Z5662 u100 100) u127 127),Z1836,Z1836⟩,⟨Z2738,Z6841,Z2738,Z2738⟩⟩,⟨⟨Z294,Z4214,Z7799,Z294⟩,⟨(R u7 Z1146 7),(R (R Z5164 u84 84) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,Z5784,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6953,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z472,(R Z4495 u100 100),Z472,Z472⟩,⟨Z1363,Z5299,Z1363,Z1363⟩,⟨Z2238,Z6202,Z2238,Z2238⟩,⟨Z3434,Z7114,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z719 7),(R Z4916 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1605 u127 127),Z5429,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u80 Z2487 80),Z6734,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3651,Z7266,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,Z7605,(R u65 Z63 65)⟩,⟨(R Z996 u52 52),(R Z5083 u84 84),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1920,(R Z5689 u100 100),Z1920,Z1920⟩,⟨(R u126 Z2803 126),Z6865,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4274,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,Z5197,Z1194,Z1194⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5845,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3048 121),Z6988,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4583,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1388,Z5325,Z1388,Z1388⟩,⟨(R u12 Z2255 12),Z6422,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4947,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u65 Z1698 65),Z5464,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6752,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,Z7320,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4123 u84 84),Z7662,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,(R Z5105 u84 84),Z1074,Z1074⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R u120 Z2854 120),Z6891,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4326,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),(R Z5221 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u110 110),Z5986,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3231,Z7041,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z561 12),Z4666,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1414 12),Z5368,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6566,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3545,Z7204,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R Z4996 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨Z2605,Z6797,Z2605,Z2605⟩,⟨Z3760,Z7497,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3822,Z7527,(R u1 Z17 1)⟩,⟨Z915,(R Z5041 u127 127),Z915,Z915⟩,⟨(R Z1815 u100 100),Z5575,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z6822,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4176 u84 84),Z7744,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5147 u84 84) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),Z5754,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6919,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4408,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),Z5271,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2222,Z6118,Z2222,Z2222⟩,⟨Z3382,Z7094,Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z4730 u127 127),Z652,Z652⟩,⟨(R Z1499 u125 125),(R Z5402 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2432,Z6717,Z2432,Z2432⟩,⟨Z3610,Z7243,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,Z7585,(R u65 Z34 65)⟩,⟨Z969,(R Z5067 u84 84),Z969,Z969⟩,⟨(R Z1844 u52 52),(R Z5667 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2749,Z6845,Z2749,Z2749⟩⟩,⟨⟨Z298,Z4231,Z7809,Z298⟩,⟨(R u71 Z1161 71),(R Z5176 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2059 120),Z5800,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3019 57),Z6958,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z484,(R (R Z4511 u100 100) u127 127),Z484,Z484⟩,⟨Z1372,Z5305,Z1372,Z1372⟩,⟨Z2242,Z6222,Z2242,Z2242⟩,⟨Z3446,Z7123,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5447 u100 100),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2507,Z6738,Z2507,Z2507⟩,⟨Z3661,Z7273,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4076 u100 100),Z7614,(R u65 Z67 65)⟩,⟨Z1046,(R Z5088 u84 84),Z1046,Z1046⟩,⟨Z1931,(R Z5694 u100 100),Z1931,Z1931⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6870,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4286,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5202,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5852 u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3069 u127 127),Z7001,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4594,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R Z5339 u127 127),Z1392,Z1392⟩,⟨Z2259,Z6478,Z2259,Z2259⟩,⟨Z3509,Z7154,Z3509,Z3509⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4955,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u65 Z1704 65),(R Z5472 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3696,Z7334,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4130 u84 84),Z7693,(R u12 Z158 12)⟩,⟨Z1079,(R Z5113 u84 84),Z1079,Z1079⟩,⟨(R Z1974 u110 110),Z5723,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2877 u127 127),Z6895,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4336,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1274 121),(R Z5248 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u110 110),Z6002,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7045,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R Z4672 u127 127),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u96 Z1433 96),Z5373,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u109 Z2339 109),Z6590,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3551,Z7211,Z3551,Z3551⟩⟩,⟨⟨Z864,Z5002,Z864,Z864⟩,⟨(R Z1761 u100 100),(R Z5505 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z6801,Z2632,Z2632⟩,⟨Z3778,Z7504,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7541,(R u65 Z21 65)⟩,⟨Z938,Z5049,Z938,Z938⟩,⟨Z1820,(R Z5586 u127 127),Z1820,Z1820⟩,⟨Z2665,Z6829,Z2665,Z2665⟩⟩,⟨⟨Z269,(R (R Z4186 u84 84) u127 127),Z7754,Z269⟩,⟨Z1129,(R Z5152 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5768,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4419 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),Z5279,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2226,Z6134,Z2226,Z2226⟩,⟨Z3388,Z7100,Z3388,Z3388⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4905 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1574 u32 32),(R Z5407 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2452 u127 127),Z6721,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3632,Z7252,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7590,(R u1 Z38 1)⟩,⟨Z975,(R (R Z5072 u84 84) u127 127),Z975,Z975⟩,⟨(R Z1895 u45 45),(R Z5673 u100 100),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2761,Z6856,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z309 7),Z4247,Z7822,(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5182 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2076 120),Z5807,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3029 57),Z6973,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4546,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1377,(R Z5312 u127 127),Z1377,Z1377⟩,⟨(R u12 Z2246 12),Z6370,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3454,Z7132,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4935,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5453 u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6742,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3668,Z7279,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4098,Z7624,(R u65 Z71 65)⟩,⟨Z1054,(R Z5093 u84 84),Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5701 u100 100) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z6878,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4306,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1222 96),(R Z5207 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5859 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z7013,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z545,Z4616,Z545,Z545⟩,⟨(R u12 Z1397 12),(R Z5356 u100 100),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2269,Z6518,Z2269,Z2269⟩,⟨Z3521,Z7163,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z4960,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z5477,Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z6761,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,Z7372,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4142 u84 84) u100 100),Z7707,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5129 u84 84) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),Z5734,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6900,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4350,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5253 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨Z3326,Z7049,Z3326,Z3326⟩⟩,⟨⟨(R Z621 u45 45),Z4688,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1461,Z5378,Z1461,Z1461⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6618,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3568,Z7220,Z3568,Z3568⟩⟩,⟨⟨Z882,Z5010,Z882,Z882⟩,⟨Z1765,(R Z5526 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z6807,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3784,Z7512,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,Z7517,(R u1 Z6 1)⟩,⟨Z908,Z5019,Z908,Z908⟩,⟨Z1789,Z5544,Z1789,Z1789⟩,⟨(R u116 Z2646 116),Z6813,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4154 u84 84),Z7723,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5136 u84 84) u100 100),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z6907,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4376 u100 100),Z387,Z387⟩,⟨(R Z1312 u58 58),Z5259,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨Z3357,Z7085,Z3357,Z3357⟩⟩,⟨⟨(R u109 Z629 109),Z4703,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1485,Z5386,Z1485,Z1485⟩,⟨Z2411,Z6658,Z2411,Z2411⟩,⟨Z3589,Z7227,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,Z7567,(R u65 Z27 65)⟩,⟨Z956,(R Z5058 u84 84),Z956,Z956⟩,⟨Z1829,(R Z5658 u100 100),Z1829,Z1829⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6835,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z290,Z4194,Z7772,Z290⟩,⟨(R u7 Z1141 7),(R Z5160 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z5777,Z2035,Z2035⟩,⟨(R u121 Z2963 121),Z6950,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4486 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1355,Z5296,Z1355,Z1355⟩,⟨Z2234,Z6158,Z2234,Z2234⟩,⟨Z3427,Z7107,Z3427,Z3427⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4912 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u96 Z1582 96),(R Z5417 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u64 Z2471 64),Z6726,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3645,Z7261,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u84 84),Z7596,(R u1 Z43 1)⟩,⟨Z984,(R Z5079 u84 84),Z984,Z984⟩,⟨(R u109 Z1905 109),(R (R Z5679 u100 100) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2770 u125 125),Z6862,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4256,Z7843,(R u71 Z318 71)⟩,⟨Z1177,Z5193,Z1177,Z1177⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5841,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3034 57),Z6983,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4566,Z493,Z493⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨(R u12 Z2252 12),Z6406,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3491,Z7141,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z4942,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5460,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6748,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,Z7308,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,Z7643,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z5100 u84 84),Z1070,Z1070⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨(R Z2850 u56 56),Z6888,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4314,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5217,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z5962,Z2166,Z2166⟩,⟨(R u64 Z3219 64),Z7037,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z555 12),Z4652,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u12 Z1408 12),(R (R Z5362 u100 100) u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6550,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3531,Z7181,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z847 65),(R Z4978 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z5490,Z1743,Z1743⟩,⟨(R u116 Z2598 116),Z6794,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3754,Z7493,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,Z7524,(R u1 Z14 1)⟩,⟨(R Z912 u84 84),(R Z5028 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1808,Z5567,Z1808,Z1808⟩,⟨Z2651,Z6818,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4166 u84 84),Z7741,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z5143 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5748,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6912,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4396,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,Z5266,Z1317,Z1317⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨Z3375,Z7090,Z3375,Z3375⟩⟩,⟨⟨(R u109 Z641 109),Z4715,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5398,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2426,Z6698,Z2426,Z2426⟩,⟨Z3606,Z7234,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7581,(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5063 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1839 u52 52),(R Z5663 u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6842,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4216,Z7800,Z295⟩,⟨(R u7 Z1148 7),(R Z5172 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R Z5785 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6954,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R Z4506 u100 100),Z473,Z473⟩,⟨Z1364,Z5301,Z1364,Z1364⟩,⟨Z2239,Z6206,Z2239,Z2239⟩,⟨Z3437,Z7118,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z720 7),(R Z4919 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1637 96),(R Z5443 u100 100),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u80 Z2489 80),Z6735,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3653,Z7267,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,Z7607,(R u65 Z64 65)⟩,⟨Z1023,(R Z5084 u84 84),Z1023,Z1023⟩,⟨Z1924,(R Z5691 u100 100),Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z6866,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4276,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u32 32),Z5198,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2123 121),(R Z5846 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z6993,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z519,Z4584,Z519,Z519⟩,⟨Z1389,(R Z5326 u127 127),Z1389,Z1389⟩,⟨Z2256,Z6430,Z2256,Z2256⟩,⟨Z3503,Z7148,Z3503,Z3503⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4948,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6753,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3691,Z7322,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4126 u84 84),Z7668,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,(R Z5108 u84 84),Z1075,Z1075⟩,⟨(R Z1971 u110 110),(R Z5716 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2855 120),Z6892,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4330,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),(R Z5223 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u110 110),Z5990,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3237 u61 61),Z7042,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z562 12),Z4667,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u96 Z1421 96),Z5369,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6574,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3546,Z7205,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R Z4998 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z5498 u127 127),Z1758,Z1758⟩,⟨Z2611,Z6798,Z2611,Z2611⟩,⟨Z3763,Z7501,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7528,(R u1 Z18 1)⟩,⟨(R Z916 u84 84),Z5043,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1816 u100 100),(R Z5576 u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2657,Z6823,Z2657,Z2657⟩⟩,⟨⟨Z247,(R Z4182 u84 84),Z7749,Z247⟩,⟨(R Z1126 u94 94),(R Z5148 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z5756,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4414,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),Z5273,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2223,Z6122,Z2223,Z2223⟩,⟨Z3384,Z7096,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z4731 u127 127),Z657,Z657⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨Z2434,Z6718,Z2434,Z2434⟩,⟨Z3611,Z7244,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7587,Z35⟩,⟨Z971,(R Z5068 u84 84),Z971,Z971⟩,⟨Z1871,(R Z5668 u100 100),Z1871,Z1871⟩,⟨Z2755,Z6847,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z302 7),Z4236,Z7812,(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R (R Z5177 u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2064 120),Z5802,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3020 57),Z6961,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z485,Z4531,Z485,Z485⟩,⟨Z1373,(R Z5306 u127 127),Z1373,Z1373⟩,⟨Z2243,Z6350,Z2243,Z2243⟩,⟨Z3447,Z7124,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4931,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5448 u100 100),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u57 Z2509 57),Z6739,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7274,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,Z7615,(R u65 Z68 65)⟩,⟨Z1049,(R (R Z5090 u84 84) u100 100),Z1049,Z1049⟩,⟨Z1937,(R Z5696 u100 100),Z1937,Z1937⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6874,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4291,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5203,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2136,Z5855,Z2136,Z2136⟩,⟨Z3071,Z7009,Z3071,Z3071⟩⟩,⟨⟨(R Z541 u76 76),Z4602,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1393,(R Z5352 u100 100),Z1393,Z1393⟩,⟨(R u12 Z2260 12),Z6502,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3512,Z7155,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4956,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1706,Z5474,Z1706,Z1706⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6757,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z7337,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4131 u84 84),Z7696,(R u12 Z159 12)⟩,⟨Z1082,(R (R Z5114 u84 84) u127 127),Z1082,Z1082⟩,⟨(R Z1975 u110 110),(R Z5724 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6896,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5249 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨Z3317,Z7046,Z3317,Z3317⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),Z4675,(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5375,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6602,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3563,Z7216,Z3563,Z3563⟩⟩,⟨⟨Z875,Z5003,Z875,Z875⟩,⟨(R Z1762 u100 100),(R Z5508 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2634 u52 52),Z6802,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,Z7506,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7542,(R u65 Z22 65)⟩,⟨Z940,Z5052,Z940,Z940⟩,⟨Z1822,(R Z5653 u100 100),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6831,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z270,(R (R Z4187 u84 84) u127 127),Z7759,Z270⟩,⟨(R u7 Z1132 7),(R Z5155 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5769,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6946,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4420 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨Z2228,Z6138,Z2228,Z2228⟩,⟨Z3390,Z7101,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4906 u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1578 u32 32),Z5408,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2454,Z6722,Z2454,Z2454⟩,⟨Z3633,Z7253,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7591,(R u1 Z39 1)⟩,⟨Z976,(R Z5073 u84 84),Z976,Z976⟩,⟨(R Z1897 u45 45),(R Z5674 u100 100),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2764,Z6857,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z310 7),Z4248,Z7823,(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R (R Z5186 u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u100 100),(R Z5810 u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3030 57),Z6974,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4548,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1378,(R Z5315 u100 100),Z1378,Z1378⟩,⟨Z2247,Z6374,Z2247,Z2247⟩,⟨Z3455,Z7133,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R Z4936 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5454,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6743,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3670,Z7283,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4100,Z7627,Z88⟩,⟨Z1058,(R Z5095 u84 84),Z1058,Z1058⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5703 u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2825,Z6880,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4307,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5210 u100 100),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R Z2160 u58 58),(R Z5862 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u116 Z3117 116),Z7015,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4618 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1398,(R Z5357 u100 100),Z1398,Z1398⟩,⟨Z2271,Z6522,Z2271,Z2271⟩,⟨Z3524,Z7164,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z823 1),Z4962,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5479,Z1726,Z1726⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6767,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7489,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4144 u84 84) u100 100),Z7708,(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5131 u84 84) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5736,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6903,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4362,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1282,(R Z5254 u100 100),Z1282,Z1282⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨Z3328,Z7052,Z3328,Z3328⟩⟩,⟨⟨(R Z623 u45 45),(R Z4690 u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5380,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6634,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3569,Z7222,Z3569,Z3569⟩⟩,⟨⟨Z885,(R Z5011 u127 127),Z885,Z885⟩,⟨Z1768,(R Z5527 u100 100),Z1768,Z1768⟩,⟨(R u116 Z2642 116),Z6808,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3786,Z7513,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,Z7518,(R u1 Z7 1)⟩,⟨Z909,(R Z5020 u127 127),Z909,Z909⟩,⟨Z1790,(R Z5550 u127 127),Z1790,Z1790⟩,⟨(R u116 Z2647 116),Z6814,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4156 u84 84),Z7727,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1109,Z1109⟩,⟨(R u7 Z1993 7),(R Z5742 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6909,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4380,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5262,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2213,Z6066,Z2213,Z2213⟩,⟨Z3359,Z7086,Z3359,Z3359⟩⟩,⟨⟨Z631,Z4704,Z631,Z631⟩,⟨Z1487,Z5388,Z1487,Z1487⟩,⟨Z2418,Z6674,Z2418,Z2418⟩,⟨Z3593,Z7229,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7568,(R u65 Z28 65)⟩,⟨Z958,(R Z5059 u84 84),Z958,Z958⟩,⟨Z1831,(R Z5659 u100 100),Z1831,Z1831⟩,⟨Z2719,Z6838,Z2719,Z2719⟩⟩,⟨⟨Z292,Z4200,Z7797,Z292⟩,⟨(R u7 Z1143 7),(R Z5161 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z5778 u127 127),Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u125 125),Z6951,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4490 u100 100),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1358,(R Z5297 u127 127),Z1358,Z1358⟩,⟨Z2236,Z6166,Z2236,Z2236⟩,⟨Z3430,Z7111,Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z4914 u84 84),Z705,Z705⟩,⟨(R u96 Z1584 96),(R Z5419 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2476 u16 16) u46 46),Z6727,(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3647,Z7264,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,Z7601,(R u1 Z44 1)⟩,⟨Z987,(R Z5081 u84 84),Z987,Z987⟩,⟨(R u109 Z1911 109),(R Z5687 u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R Z2771 u125 125),Z6863,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4260,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5194,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5842 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6986,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4576,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1386,Z5321,Z1386,Z1386⟩,⟨Z2253,Z6410,Z2253,Z2253⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z4943,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2544 121),Z6750,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3679,Z7309,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4118 u127 127),Z7648,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R (R Z5101 u84 84) u127 127),Z1072,Z1072⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨Z2851,Z6889,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z337 7),Z4316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5218,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z5974,Z2171,Z2171⟩,⟨(R u64 Z3220 64),Z7039,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z556 12),Z4654,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1409,Z5363,Z1409,Z1409⟩,⟨(R Z2291 u76 76),Z6554,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3533,Z7202,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),(R Z4991 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5492,Z1746,Z1746⟩,⟨(R u116 Z2599 116),Z6795,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3756,Z7494,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,Z7525,(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z5037,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1813 u100 100),Z5570,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2652,Z6819,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4167 u84 84),Z7742,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z5144 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z5749 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6913,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R Z5267 u127 127),Z1322,Z1322⟩,⟨Z2220,Z6086,Z2220,Z2220⟩,⟨Z3376,Z7091,Z3376,Z3376⟩⟩,⟨⟨(R u109 Z644 109),Z4716,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5399,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2428 109),Z6713,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3608,Z7238,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7582,(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z5064 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1842 u52 52),(R Z5665 u100 100),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6843,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4220,Z7802,Z296⟩,⟨(R u7 Z1149 7),(R Z5173 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),(R Z5788 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6955,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,(R Z4508 u100 100),Z476,Z476⟩,⟨Z1369,(R Z5302 u127 127),Z1369,Z1369⟩,⟨Z2240,Z6214,Z2240,Z2240⟩,⟨Z3443,Z7120,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4920 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5444 u100 100),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u80 Z2498 80),Z6736,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3656,Z7268,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,Z7608,(R u65 Z65 65)⟩,⟨Z1032,(R Z5086 u84 84),Z1032,Z1032⟩,⟨Z1925,(R (R Z5692 u100 100) u127 127),Z1925,Z1925⟩,⟨(R u126 Z2807 126),Z6868,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4278,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),Z5199,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z6995,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,(R Z4586 u127 127),Z535,Z535⟩,⟨Z1390,Z5333,Z1390,Z1390⟩,⟨(R u12 Z2257 12),Z6434,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3505,Z7149,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z799 80),Z4950,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1701 65),Z5467,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6754,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3692,Z7326,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,(R Z4127 u84 84),Z7691,Z141⟩,⟨Z1076,(R Z5110 u84 84),Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z5719,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2857 120),Z6893,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4332,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z5226,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,Z5994,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7043,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z566 12),Z4668,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1424,Z5371,Z1424,Z1424⟩,⟨(R u109 Z2332 109),Z6582,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3547,Z7207,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R Z5000 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),(R Z5502 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z6799,Z2613,Z2613⟩,⟨Z3775,Z7502,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,Z7530,(R u65 Z19 65)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1817,Z5582,Z1817,Z1817⟩,⟨Z2658,Z6824,Z2658,Z2658⟩⟩,⟨⟨Z267,(R Z4183 u84 84),Z7750,Z267⟩,⟨(R Z1127 u94 94),(R Z5150 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z5759,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6921,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4415,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z5275,Z1338,Z1338⟩,⟨Z2224,Z6126,Z2224,Z2224⟩,⟨Z3385,Z7097,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4732 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1565,Z5404,Z1565,Z1565⟩,⟨(R u109 Z2438 109),Z6719,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3613,Z7249,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7588,(R u1 Z36 1)⟩,⟨Z972,(R Z5069 u84 84),Z972,Z972⟩,⟨(R Z1893 u45 45),(R Z5670 u100 100),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2757,Z6849,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),Z4240,Z7814,(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5178 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2070 120),Z5805,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3021 57),Z6965,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z486,Z4535,Z486,Z486⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨Z2244,Z6358,Z2244,Z2244⟩,⟨Z3449,Z7129,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4932,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,(R Z5449 u100 100),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6740,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z7275,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,Z7619,(R u65 Z69 65)⟩,⟨Z1051,(R Z5091 u84 84),Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5697 u100 100) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z6875,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4292,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),Z5204,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2138,(R Z5856 u127 127),Z2138,Z2138⟩,⟨(R (R Z3095 u52 52) u58 58),Z7010,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z543 u76 76),Z4608,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1394,(R Z5353 u100 100),Z1394,Z1394⟩,⟨(R u12 Z2261 12),Z6506,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3515,Z7158,Z3515,Z3515⟩⟩,⟨⟨Z811,Z4957,Z811,Z811⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6759,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3708,Z7357,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4132 u84 84),Z7701,(R u12 Z161 12)⟩,⟨Z1088,(R (R Z5127 u84 84) u100 100),Z1088,Z1088⟩,⟨(R Z1976 u110 110),Z5732,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2908 120),Z6897,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4344,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5251 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6010,Z2194,Z2194⟩,⟨Z3318,Z7047,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨Z1447,Z5376,Z1447,Z1447⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6610,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3564,Z7217,Z3564,Z3564⟩⟩,⟨⟨Z877,Z5005,Z877,Z877⟩,⟨Z1763,(R Z5523 u100 100),Z1763,Z1763⟩,⟨(R Z2635 u52 52),Z6805,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,Z7507,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,Z7547,(R u65 Z23 65)⟩,⟨Z941,(R Z5053 u127 127),Z941,Z941⟩,⟨Z1823,(R Z5654 u100 100),Z1823,Z1823⟩,⟨(R u116 Z2694 116),Z6832,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z286,(R (R Z4188 u84 84) u127 127),Z7760,Z286⟩,⟨(R u7 Z1135 7),(R (R Z5156 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5772,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6947,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,(R Z4472 u100 100),Z436,Z436⟩,⟨Z1346,Z5283,Z1346,Z1346⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨Z3422,Z7102,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z679 80),(R Z4907 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1579,(R Z5411 u127 127),Z1579,Z1579⟩,⟨Z2459,Z6723,Z2459,Z2459⟩,⟨Z3635,Z7254,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3915,Z7592,(R u1 Z40 1)⟩,⟨Z978,(R (R Z5076 u84 84) u100 100),Z978,Z978⟩,⟨(R u109 Z1899 109),(R Z5675 u100 100),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2766 u125 125),Z6858,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4250 u127 127),Z7824,(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5188 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6976,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4556,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1379,Z5316,Z1379,Z1379⟩,⟨(R u12 Z2249 12),Z6382,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3456,Z7134,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z4937,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z5455,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z6744,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3671,Z7284,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4108,Z7633,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R Z5096 u84 84),Z1060,Z1060⟩,⟨Z1951,(R (R Z5704 u100 100) u127 127),Z1951,Z1951⟩,⟨Z2836,Z6884,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z332 71),Z4308,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),Z5212,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5871 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7017,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4619 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1402 12),(R Z5358 u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2274,Z6534,Z2274,Z2274⟩,⟨Z3525,Z7167,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5480 u127 127),Z1729,Z1729⟩,⟨(R u116 Z2589 116),Z6772,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3715,Z7490,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4146 u84 84),Z7713,(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5132 u84 84) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5737 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6904,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4364,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1288,(R Z5256 u100 100),Z1288,Z1288⟩,⟨Z2206,Z6034,Z2206,Z2206⟩,⟨Z3337,Z7082,Z3337,Z3337⟩⟩,⟨⟨(R Z625 u45 45),(R Z4691 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5381 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2401,Z6638,Z2401,Z2401⟩,⟨Z3570,Z7223,Z3570,Z3570⟩⟩,⟨⟨Z895,Z5015,Z895,Z895⟩,⟨Z1773,(R Z5530 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2643 116),Z6810,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3787,Z7514,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7522,(R u1 Z12 1)⟩,⟨Z910,Z5024,Z910,Z910⟩,⟨Z1791,Z5552,Z1791,Z1791⟩,⟨(R u116 Z2648 116),Z6815,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4162 u84 84),Z7729,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5138 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z5745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6910,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4384,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5263,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2216,Z6070,Z2216,Z2216⟩,⟨Z3372,Z7087,Z3372,Z3372⟩⟩,⟨⟨(R u109 Z632 109),(R Z4707 u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1490,(R Z5389 u127 127),Z1490,Z1490⟩,⟨(R Z2423 u45 45),Z6678,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3594,Z7231,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7569,(R u65 Z29 65)⟩,⟨Z961,(R (R Z5061 u84 84) u100 100),Z961,Z961⟩,⟨Z1833,(R Z5661 u100 100),Z1833,Z1833⟩,⟨Z2735,Z6840,Z2735,Z2735⟩⟩,⟨⟨Z293,Z4211,Z7798,Z293⟩,⟨(R u7 Z1145 7),(R Z5163 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,(R Z5782 u127 127),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6952,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,(R Z4494 u100 100),Z459,Z459⟩,⟨Z1361,Z5298,Z1361,Z1361⟩,⟨Z2237,Z6194,Z2237,Z2237⟩,⟨Z3433,Z7113,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z716 7),(R Z4915 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1585 96),Z5424,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2485,Z6731,Z2485,Z2485⟩,⟨Z3649,Z7265,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,Z7604,(R u65 Z62 65)⟩,⟨(R Z994 u52 52),(R Z5082 u84 84),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u109 Z1914 109),(R Z5688 u100 100),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6864,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4266 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1183,(R Z5196 u100 100),Z1183,Z1183⟩,⟨(R u121 Z2119 121),Z5843,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z6987,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4582,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1387,Z5322,Z1387,Z1387⟩,⟨Z2254,Z6418,Z2254,Z2254⟩,⟨Z3500,Z7146,Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4946,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u65 Z1695 65),(R Z5463 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6751,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z7314,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4120 u127 127),Z7660,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,(R (R Z5103 u84 84) u100 100),Z1073,Z1073⟩,⟨Z1963,Z5713,Z1963,Z1963⟩,⟨(R u120 Z2852 120),Z6890,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4322 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5220,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,Z5978,Z2177,Z2177⟩,⟨(R u64 Z3221 64),Z7040,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z560 12),Z4660,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1410 12),Z5367,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6558,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3534,Z7203,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z4992 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R Z5493 u127 127),Z1755,Z1755⟩,⟨(R u116 Z2602 116),Z6796,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3757,Z7496,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,Z7526,(R u1 Z16 1)⟩,⟨(R Z914 u84 84),Z5040,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1814 u100 100),(R Z5571 u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2655,Z6821,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4170 u84 84),Z7743,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5146 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5752 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6918,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4404,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5270,Z1328,Z1328⟩,⟨Z2221,Z6114,Z2221,Z2221⟩,⟨Z3380,Z7092,Z3380,Z3380⟩⟩,⟨⟨Z646,(R Z4719 u127 127),Z646,Z646⟩,⟨(R (R Z1498 u94 94) u125 125),Z5401,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2429 109),Z6715,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3609,Z7241,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,Z7584,(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R Z5066 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1843 u52 52),(R Z5666 u100 100),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6844,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4228,Z7808,Z297⟩,⟨(R u71 Z1158 71),(R Z5174 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2055 u56 56),Z5797,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z6956,Z3018,Z3018⟩⟩,⟨⟨Z483,(R (R Z4510 u100 100) u127 127),Z483,Z483⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨Z2241,Z6218,Z2241,Z2241⟩,⟨Z3445,Z7121,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),Z4921,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5445 u100 100),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6737,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3658,Z7272,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4074 u100 100),Z7613,(R u65 Z66 65)⟩,⟨Z1044,(R (R Z5087 u84 84) u127 127),Z1044,Z1044⟩,⟨Z1928,(R Z5693 u100 100),Z1928,Z1928⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6869,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4280,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5201,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5849 u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3060 121),Z6996,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,(R Z4588 u127 127),Z538,Z538⟩,⟨Z1391,Z5338,Z1391,Z1391⟩,⟨(R u12 Z2258 12),Z6438,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3506,Z7153,Z3506,Z3506⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4951 u127 127),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u65 Z1703 65),Z5468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z6755,Z2556,Z2556⟩,⟨Z3694,Z7332,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4128 u84 84),Z7692,(R u12 Z156 12)⟩,⟨Z1077,(R Z5111 u84 84),Z1077,Z1077⟩,⟨Z1973,Z5720,Z1973,Z1973⟩,⟨(R u120 Z2858 120),Z6894,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4334,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R Z5247 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u110 110),Z5998,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7044,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R u12 Z567 12) u16 16),(R Z4670 u127 127),(R (R u12 Z567 12) u16 16),(R (R u12 Z567 12) u16 16)⟩,⟨(R u96 Z1427 96),(R Z5372 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u109 Z2336 109),Z6586,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3550,Z7208,Z3550,Z3550⟩⟩,⟨⟨Z859,(R (R Z5001 u100 100) u127 127),Z859,Z859⟩,⟨(R Z1760 u100 100),Z5504,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2629,Z6800,Z2629,Z2629⟩,⟨Z3776,Z7503,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,Z7539,(R u65 Z20 65)⟩,⟨Z926,(R Z5046 u127 127),Z926,Z926⟩,⟨Z1819,(R Z5583 u127 127),Z1819,Z1819⟩,⟨Z2659,Z6825,Z2659,Z2659⟩⟩,⟨⟨Z268,(R Z4184 u84 84),Z7751,Z268⟩,⟨(R Z1128 u94 94),(R Z5151 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5760 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z6925,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4416,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R Z5276 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,Z6130,Z2225,Z2225⟩,⟨Z3386,Z7099,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4904 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1566,Z5406,Z1566,Z1566⟩,⟨(R u109 Z2440 109),Z6720,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3620,Z7250,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,Z7589,(R u1 Z37 1)⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1894,(R (R Z5671 u100 100) u127 127),Z1894,Z1894⟩,⟨Z2758,Z6852,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4246,Z7818,(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5181 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2072 120),(R Z5806 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3022 57),Z6972,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z487 u76 76),Z4539,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1376,(R Z5309 u127 127),Z1376,Z1376⟩,⟨Z2245,Z6362,Z2245,Z2245⟩,⟨Z3452,Z7130,Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4933,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R Z5452 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3666,Z7278,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,Z7623,(R u65 Z70 65)⟩,⟨Z1053,(R Z5092 u84 84),Z1053,Z1053⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5700 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6877,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4299,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5206,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5858,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),Z7011,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z544 u76 76),Z4614,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1396,(R Z5354 u100 100),Z1396,Z1396⟩,⟨(R u12 Z2262 12),Z6514,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3519,Z7159,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4959,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨(R (R Z2584 u52 52) u58 58),Z6760,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3710,Z7370,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z164,(R Z4136 u84 84),Z7705,Z164⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5128 u84 84) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6898,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4346,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5252 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6014,Z2196,Z2196⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩,⟨⟨Z620,Z4687,Z620,Z620⟩,⟨Z1458,Z5377,Z1458,Z1458⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6614,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3566,Z7219,Z3566,Z3566⟩⟩,⟨⟨Z879,Z5006,Z879,Z879⟩,⟨(R Z1764 u100 100),(R Z5525 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2637 u52 52),Z6806,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3783,Z7508,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,Z7548,(R u65 Z25 65)⟩,⟨Z942,(R Z5056 u127 127),Z942,Z942⟩,⟨Z1825,(R Z5656 u100 100),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6833,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z287,Z4191,Z7763,Z287⟩,⟨(R u7 Z1137 7),(R Z5158 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5773 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6948,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4474 u100 100),Z440,Z440⟩,⟨Z1347,Z5292,Z1347,Z1347⟩,⟨Z2232,Z6150,Z2232,Z2232⟩,⟨Z3424,Z7103,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4909 u84 84) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u96 Z1580 96),Z5413,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u64 Z2460 64),Z6724,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3642,Z7256,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3939,Z7593,(R u1 Z41 1)⟩,⟨Z981,(R Z5077 u84 84),Z981,Z981⟩,⟨Z1900,(R Z5676 u100 100),Z1900,Z1900⟩,⟨(R Z2767 u125 125),Z6859,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4252 u127 127),Z7826,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5189 u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z5813 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6978,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z491,Z4562,Z491,Z491⟩,⟨Z1381,Z5317,Z1381,Z1381⟩,⟨Z2250,Z6386,Z2250,Z2250⟩,⟨Z3458,Z7136,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R Z4940 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),Z5457,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2538 121),Z6745,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3674,Z7287,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4113,Z7637,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R Z5097 u84 84),Z1064,Z1064⟩,⟨Z1954,(R (R Z5707 u100 100) u127 127),Z1954,Z1954⟩,⟨(R Z2848 u56 56),Z6885,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4310 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5213,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5954,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7018,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4620 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1403,(R Z5359 u100 100),Z1403,Z1403⟩,⟨Z2280,Z6538,Z2280,Z2280⟩,⟨Z3527,Z7169,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R Z4965 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z5488,Z1734,Z1734⟩,⟨(R u116 Z2590 116),Z6775,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3716,Z7491,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4150 u84 84),Z7714,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1103,(R (R Z5133 u84 84) u100 100),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5738,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6905,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4366 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5257 u100 100) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩,⟨⟨Z626,Z4695,Z626,Z626⟩,⟨(R (R Z1472 u30 30) u61 61),Z5384,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,Z6642,Z2407,Z2407⟩,⟨Z3572,Z7224,Z3572,Z3572⟩⟩,⟨⟨Z899,Z5016,Z899,Z899⟩,⟨Z1787,Z5535,Z1787,Z1787⟩,⟨(R u116 Z2644 116),Z6811,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3789,Z7515,Z3789,Z3789⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34995 ok34995)
