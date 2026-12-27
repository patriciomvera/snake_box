import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s26859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102262098051079) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1035927977370370102) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 7305676342096147333132) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023655)) (node (node (lf 80999653353768227677749252) (lf 774704904257503260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 126451891093576) (lf 3288703013) (lf 3288703013)) (node (lf 13624713357) (lf 7305676347593705472022) (lf 13624713357) (lf 13624713357)) (lf 3162391)) (node (node (lf 14161240211) (lf 1144000075715772444) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 720658405899026440) (lf 12550824083) (lf 12550824083)) (node (lf 1630359) (lf 7305793446681575456800) (lf 1630359) (lf 1630359)) (lf 3211591)) (node (node (lf 86322065875085) (lf 9371783757939645825076) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107381) (lf 891817184522125320) (lf 12685107381) (lf 12685107381)) (node (lf 131407143297191) (lf 8191291221909447508030) (lf 131407143297191) (lf 131407143297191)) (lf 3506559))) (node (node (node (lf 1204359) (lf 5637734407) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 102261024522298) (lf 11611185285) (lf 11611185285)) (node (lf 945866985711370435) (lf 828747003763834900) (lf 945866985711370435) (lf 945866985711370435)) (lf 141304358953199)) (node (node (lf 385055) (lf 819740899725983772) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 139646433362004) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 7674755344256643710998) (lf 6375989323) (lf 6375989323)) (lf 3178785)) (node (node (lf 12147990677) (lf 9371765739143089799212) (lf 12147990677) (lf 12147990677)) (node (lf 65424633159703) (lf 855768595756695560) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066907) (lf 8560181053094384680996) (lf 122610245066907) (lf 122610245066907)) (lf 3375445)) (node (node (lf 4228112411) (lf 98963563380788) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 5534689831825006821388) (lf 69823350956087) (lf 69823350956087)) (lf 1949898) (lf 85769960259595))) (node (node (node (lf 2483200005) (lf 126450682986507) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 105560633049152) (lf 12416508069) (lf 12416508069)) (node (lf 15503777987) (lf 7305766418486741418004) (lf 15503777987) (lf 15503777987)) (lf 3162371)) (node (node (lf 1695903) (lf 864776895999770652) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 126451891175526) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 936849887898239002) (lf 1712209) (lf 1712209)) (lf 3244331)) (node (node (lf 1319061) (lf 1144008871808401452) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651826838) (lf 765702099425329160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756454942) (lf 7674737340853250474026) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408225)) (node (node (lf 1318945) (lf 1144013269855240244) (lf 1318945) (lf 1318945)) (node (lf 140200686117039) (lf 5682272791614206427148) (lf 140200686117039) (lf 140200686117039)) (lf 17114718415) (lf 837768496066019380))) (node (node (node (lf 1630343) (lf 9060679776) (lf 1630343) (lf 1630343)) (node (lf 10994466657705893576714) (lf 1035933475465379904) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1486230763019452426) (lf 7674539171474529533974) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3293449)) (node (node (lf 14026940557) (lf 85769960718364) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 675621309442588680) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 7305676353091263610912) (lf 1794259) (lf 1794259)) (lf 3391803)) (node (node (lf 120409073868947) (lf 7084369478396991160372) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 882798990016725000) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024067) (lf 936857586492899398) (lf 6913024067) (lf 6913024067)) (lf 3424627)) (node (node (lf 12953329821) (lf 100063074910262) (lf 12953329821) (lf 12953329821)) (node (lf 175926223028272) (lf 6125039685380314759180) (lf 175926223028272) (lf 175926223028272)) (lf 679987) (lf 1144013270727770164)))) (node (node (node (node (lf 286727) (lf 105562176553024) (lf 286727) (lf 286727)) (node (lf 1315079681447600132) (lf 1144014369366868022) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 9445602263833815416992) (lf 8191147079233580695564) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 206716307161192)) (node (node (lf 10537279629) (lf 7084360458003596869660) (lf 10537279629) (lf 10537279629)) (node (lf 97318390292621) (lf 139646433427528) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832771213) (lf 891813891356016662) (lf 14832771213) (lf 14832771213)) (lf 3293463)) (node (node (lf 46731190509587) (lf 810742496564248620) (lf 46731190509587) (lf 46731190509587)) (node (lf 169328347856916) (lf 792716001010696200) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716423) (lf 8191246169420499304480) (lf 16577716423) (lf 16577716423)) (lf 3342663)) (node (node (lf 6936696433977169445004) (lf 864790090944610356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559213) (lf 1071961172301299720) (lf 12953559213) (lf 12953559213)) (node (lf 1071984270166769830) (lf 8560181070686570725444) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 9060483083))) (node (node (node (lf 1335443) (lf 9060483144) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1144016568389894202) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 7305631310497920057364) (lf 1614019) (lf 1614019)) (lf 141304358887615)) (node (node (lf 1187979) (lf 819740901605031964) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 119854821277786) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 828750302701420570) (lf 7449862223) (lf 7449862223)) (lf 3326241)) (node (node (lf 1252017190627065862) (lf 837764095133827116) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015777091763) (lf 738678302235164680) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253801626) (lf 936849888703545382) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490133)) (node (node (lf 6375858207) (lf 8486484157588052852788) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672815) (lf 6124985642184786214924) (lf 69823216672815) (lf 69823216672815)) (lf 15973564586) (lf 864785690750451723))) (node (node (node (lf 11074117765) (lf 8053751819) (lf 11074117765) (lf 11074117765)) (node (lf 15637880999) (lf 105559559405632) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 7453376399873705295892) (lf 57729259987013) (lf 57729259987013)) (lf 3252619)) (node (node (lf 1140957193) (lf 9371810766343270563868) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 675616911396012040) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 7453376403172240179226) (lf 53331750363153) (lf 53331750363153)) (lf 3244337)) (node (node (lf 1269787) (lf 94566053740588) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 891802890870751240) (lf 12416639157) (lf 12416639157)) (node (lf 17114587355) (lf 936849889374634032) (lf 17114587355) (lf 17114587355)) (lf 3539297)) (node (node (lf 53328528777233) (lf 8043618185729653817398) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551866551) (lf 6272568601973985820684) (lf 140200551866551) (lf 140200551866551)) (lf 7584211049) (lf 981883680853491723))) (node (node (node (lf 1188989884648439812) (lf 126451891093515) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12550774955) (lf 6443139144) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 7305631311597431685142) (lf 14698537163) (lf 14698537163)) (lf 3244301)) (node (node (lf 936845490254913676) (lf 981870488190664732) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3691421747) (lf 747678904554258440) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 882806692772347936) (lf 14698569875) (lf 14698569875)) (lf 3244351)) (node (node (lf 8043618171440365453450) (lf 819754094670823476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 882802288551657480) (lf 103916399648923) (lf 103916399648923)) (node (lf 1900708) (lf 936859785516154954) (lf 1900708) (lf 1900708)) (lf 3424633)) (node (node (lf 1335331) (lf 100062001266742) (lf 1335331) (lf 1335331)) (node (lf 106115691421881) (lf 7305631306099873546252) (lf 106115691421881) (lf 106115691421881)) (lf 1728691) (lf 100064886849590)))) (node (node (node (node (lf 286739) (lf 105562445086784) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 864793389479493690) (lf 12148056227) (lf 12148056227)) (node (lf 5033746499) (lf 936849886958714892) (lf 5033746499) (lf 5033746499)) (lf 2105533)) (node (node (lf 11611119757) (lf 810733701276532764) (lf 11611119757) (lf 11611119757)) (node (lf 97318390243469) (lf 1144034160575987796) (lf 97318390243469) (lf 97318390243469)) (node (lf 120959836651660) (lf 7674701301061115166742) (lf 120959836651660) (lf 120959836651660)) (lf 3244315)) (node (node (lf 46732801187861) (lf 810742498443296812) (lf 46732801187861) (lf 46732801187861)) (node (lf 846777897163571364) (lf 909809593067159560) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232909905995) (lf 8781587015776552484896) (lf 52232909905995) (lf 52232909905995)) (lf 3162443)) (node (node (lf 8117414155484147122316) (lf 981883680853655604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 936857579513495560) (lf 12684992669) (lf 12684992669)) (lf 66528037642343) (lf 837755296490422283))) (node (node (node (lf 1089541) (lf 9329049672) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 102262635233338) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 7305658332095684329492) (lf 56630151028807) (lf 56630151028807)) (lf 140204310257855)) (node (node (lf 1695889) (lf 837755297430192156) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1144034160576168026) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 7674566195271317061658) (lf 14966989007) (lf 14966989007)) (lf 3162407)) (node (node (lf 12282224791) (lf 8043645201829859950636) (lf 12282224791) (lf 12282224791)) (node (lf 135802102669479) (lf 855771894291628040) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810589) (lf 7674728331454972461094) (lf 1810589) (lf 1810589)) (lf 3440987)) (node (node (lf 14966595743) (lf 1035926877187604532) (lf 14966595743) (lf 14966595743)) (node (lf 96114251522628260181950494) (lf 7010429357724455305228) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 69826438291535) (lf 981879282806915083))) (node (node (node (lf 13221798021) (lf 119854284357643) (lf 13221798021) (lf 13221798021)) (node (lf 15637881009) (lf 1144019866924777536) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 8191291198819703324692) (lf 57729259986953) (lf 57729259986953)) (lf 3449251)) (node (node (lf 2214731785) (lf 1035913683047874588) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 747674506507681800) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716473473078771728) (lf 828752502127362080) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3424565)) (node (node (lf 85231410240267290920763402) (lf 981879284283686956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 101166210138120) (lf 12953526453) (lf 12953526453)) (node (lf 17114587343) (lf 891817192172601406) (lf 17114587343) (lf 17114587343)) (lf 3162479)) (node (node (lf 10625756950164884652048) (lf 864791188845625398) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7084410014100092207262) (lf 7674521151578461880332) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 62129856913457) (lf 98965375418420))) (node (node (node (lf 221195) (lf 8053981195) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 139646433132616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1794251) (lf 6272631657866327261206) (lf 1794251) (lf 1794251)) (lf 3211535)) (node (node (lf 1812127763) (lf 85769423945756) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 882786895388639240) (lf 12282405043) (lf 12282405043)) (node (lf 186922681532436) (lf 999900283084193824) (lf 186922681532436) (lf 186922681532436)) (lf 3375425)) (node (node (lf 18143888236557) (lf 9371765743541136310324) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 107764488110088) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616103) (lf 1071971072872398928) (lf 61029942616103) (lf 61029942616103)) (lf 3539321)) (node (node (lf 6644129827) (lf 1144014369366638646) (lf 6644129827) (lf 6644129827)) (node (lf 106115691389089) (lf 8781370831999322030092) (lf 106115691389089) (lf 106115691389089)) (lf 8121147495) (lf 100063074762763)))) (node (node (node (node (lf 1106053) (lf 105560632983563) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 102262098165818) (lf 12148056197) (lf 12148056197)) (node (lf 13624713411) (lf 8560181039900245147660) (lf 13624713411) (lf 13624713411)) (lf 69826438225983)) (node (node (lf 647185) (lf 9371756723147742019612) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 139646433230932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465223) (lf 7453376400973216923670) (lf 5436465223) (lf 5436465223)) (lf 3391773)) (node (node (lf 10182981059645083369476) (lf 819749695013699628) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 846777897163456660) (lf 720660604922314760) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1558297154224209946) (lf 855785095276511268) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3490127)) (node (node (lf 2214846487) (lf 98964100153396) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 936859778536783880) (lf 35738356244527) (lf 35738356244527)) (lf 1621357445551800392) (lf 85770967449628))) (node (node (node (lf 4630585349) (lf 6443139079) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 1144016568390123578) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106405347334) (lf 7305703368091958116372) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1153061708849987774)) (node (node (lf 1302663) (lf 837755300114546716) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1144040757645852768) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 7305703371390492999706) (lf 16040714443) (lf 16040714443)) (lf 3309863)) (node (node (lf 1237141) (lf 94564443029548) (lf 1237141) (lf 1237141)) (node (lf 135802505322647) (lf 936836688792256520) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034719) (lf 828759099868315690) (lf 53332690034719) (lf 53332690034719)) (lf 3211615)) (node (node (lf 12819095703) (lf 1035926877858742324) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117051) (lf 7674512144379207122956) (lf 140200686117051) (lf 140200686117051)) (lf 110621361578709332299202606) (lf 94567329103916))) (node (node (node (lf 319495) (lf 1144034161448697946) (lf 319495) (lf 319495)) (node (lf 127555698294950) (lf 9371927879724791709760) (lf 127555698294950) (lf 127555698294950)) (node (lf 57729796874249) (lf 828747003898052630) (lf 57729796874249) (lf 57729796874249)) (lf 3178761)) (node (node (lf 5436088337) (lf 981870486714220572) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 882782497342062600) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 7010510433512864399392) (lf 6107603027) (lf 6107603027)) (lf 3408183)) (node (node (lf 102814874558611) (lf 1035922480349102124) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 909818389160312840) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 891820490707484740) (lf 193520556818512) (lf 193520556818512)) (lf 3342703)) (node (node (lf 10805829789) (lf 864791192066850870) (lf 10805829789) (lf 10805829789)) (node (lf 9371810785588483047582) (lf 828747003226963980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7583965233) (lf 98965375549492))) (node (node (node (lf 1269899) (lf 6715389547731715719196) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 7516979272) (lf 3288703019) (lf 3288703019)) (node (lf 14027415749) (lf 828753600967917590) (lf 14027415749) (lf 14027415749)) (lf 3326223)) (node (node (lf 10403111059) (lf 1035913684256079900) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 999880487445102600) (lf 12550856883) (lf 12550856883)) (node (lf 1827015) (lf 7453340377673756033056) (lf 1827015) (lf 1827015)) (lf 3522881)) (node (node (lf 1279039888305635340) (lf 8043618184630142189620) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855787295844155546) (lf 122058139484168) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407277777095) (lf 7674737351848366751806) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 11476983971) (lf 9371927874227233570870) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744801) (lf 8191093036038052151308) (lf 141300197744801) (lf 141300197744801)) (lf 7986798647) (lf 102260219002891))))) (node (node (node (node (node (lf 155653) (lf 102262098051083) (lf 155653) (lf 155653)) (node (lf 1315079681447600162) (lf 1035927977907241014) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 9445602264933595545760) (lf 828759097855049740) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16577781943)) (node (node (lf 9887580933094851559428) (lf 774704905868115996) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288702989) (lf 1144040757645852744) (lf 3288702989) (lf 3288702989)) (node (lf 14832722061) (lf 7305703369191469744150) (lf 14832722061) (lf 14832722061)) (lf 3211543)) (node (node (lf 7748434236364146507923) (lf 6862999537914772619308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 738672804676943880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023575) (lf 7674728328156437577760) (lf 2023575) (lf 2023575)) (lf 3227975)) (node (node (lf 103914386186389) (lf 864790089333997620) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107373) (lf 936853181466918920) (lf 12685107373) (lf 12685107373)) (node (lf 135805189808295) (lf 8560226103384309628990) (lf 135805189808295) (lf 135805189808295)) (lf 3539327))) (node (node (node (lf 1335431) (lf 9060384840) (lf 1335431) (lf 1335431)) (node (lf 12148056197) (lf 1035930175722389562) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 7305604288900155785236) (lf 1613893) (lf 1613893)) (lf 141304358953183)) (node (node (lf 647199) (lf 8043600157037493141532) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 139646433427540) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8191291199919214952470) (lf 7449731147) (lf 7449731147)) (lf 3211553)) (node (node (lf 12147925125) (lf 837764093523214380) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 882790193923571720) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 7305703377987562766374) (lf 122610245001371) (lf 122610245001371)) (lf 3391829)) (node (node (lf 6375596059) (lf 98964100251700) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 5682263784414951669772) (lf 34638576148527) (lf 34638576148527)) (lf 1949866) (lf 810742494416699403))) (node (node (node (lf 4630683653) (lf 7516880903) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 105561169920064) (lf 15637733541) (lf 15637733541)) (node (lf 15503843527) (lf 7674701299961603538964) (lf 15503843527) (lf 15503843527)) (lf 3187075)) (node (node (lf 1695919) (lf 8043645193033766928412) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1144040757646000230) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 999900282681540634) (lf 53331750412361) (lf 53331750412361)) (lf 3309867)) (node (node (lf 1515669) (lf 981879282807242796) (lf 1515669) (lf 1515669)) (node (lf 9076653868811560468630) (lf 792723697592205320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357932668928030) (lf 8560181056392919564330) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440993)) (node (node (lf 35736342749213) (lf 1144013269855305780) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117023) (lf 5903633720499123699724) (lf 140200686117023) (lf 140200686117023)) (lf 17114718383) (lf 864790088797028363))) (node (node (node (lf 1188959098322862084) (lf 8053850123) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994520702000933650442) (lf 105561170247744) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1486237360290619402) (lf 8191048005539336503318) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3326217)) (node (node (lf 11879587985) (lf 1144000075715477532) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 693635708220506120) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 7305703374689027883040) (lf 1728707) (lf 1728707)) (lf 3440955)) (node (node (lf 6862900449933387776138) (lf 819754093060210740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11584834533905444192282) (lf 891806189405683720) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1594330349826490402) (lf 999907981276201030) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3252619)) (node (node (lf 106113677893777) (lf 100063611781174) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028256) (lf 6493974566855176880140) (lf 175926223028256) (lf 175926223028256)) (lf 1666396739890462770) (lf 837769590141796363)))) (node (node (node (node (lf 155659) (lf 105558753935367) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 1144014369366933558) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 855785093665898508) (lf 1597507) (lf 1597507)) (lf 25233924214)) (node (node (lf 11611021453) (lf 810733699665920028) (lf 11611021453) (lf 11611021453)) (node (lf 103915460059301) (lf 119853210615892) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832672909) (lf 909828289865531414) (lf 14832672909) (lf 14832672909)) (lf 3326231)) (node (node (lf 46732801122323) (lf 8043591158634331406380) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387137825643986964) (lf 101165136265224) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716375) (lf 8560181050895361425440) (lf 16577716375) (lf 16577716375)) (lf 3408201)) (node (node (lf 8117288054694580748428) (lf 864790092018352180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 891820483057057800) (lf 12953559197) (lf 12953559197)) (node (lf 1108013067185733798) (lf 8560199086184591867974) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 126452897726475))) (node (node (node (lf 1597587) (lf 126452897726536) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 981886980865081402) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613957) (lf 7674566191972782178324) (lf 1613957) (lf 1613957)) (lf 141304358756543)) (node (node (lf 1187975) (lf 819740902141902876) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1035947769116541018) (lf 7449468971) (lf 7449468971)) (node (lf 100949364644900102929465414) (lf 7010483408616565243930) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3178789)) (node (node (lf 1252030384766599174) (lf 837764096744439852) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 101717107957927) (lf 747685501624123400) (lf 101717107957927) (lf 101717107957927)) (node (lf 990912328639266970) (lf 7305766428382346068006) (lf 990912328639266970) (lf 990912328639266970)) (lf 3539285)) (node (node (lf 10805829787) (lf 981883682330198068) (lf 10805829787) (lf 10805829787)) (node (lf 69823216672799) (lf 6272559594774731063308) (lf 69823216672799) (lf 69823216672799)) (lf 925741) (lf 94567060275244))) (node (node (node (lf 13221601413) (lf 119855827910746) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 1035933474257272896) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 7674737328758622568468) (lf 40136939708425) (lf 40136939708425)) (lf 3318163)) (node (node (lf 2214731789) (lf 85767544700956) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 693631310173929480) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843385361) (lf 7674737332057157451802) (lf 62127843385361) (lf 62127843385361)) (lf 3309873)) (node (node (lf 50031738724379) (lf 1144008871808499756) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 999889283538255880) (lf 12953526455) (lf 12953526455)) (node (lf 14967070879) (lf 7305766433879904206896) (lf 14967070879) (lf 14967070879)) (lf 3228003)) (node (node (lf 53330676293661) (lf 837769592691966006) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551866543) (lf 6493929530858903093260) (lf 140200551866543) (lf 140200551866543)) (lf 7584211025) (lf 981883684142137396))) (node (node (node (lf 1188989885118226438) (lf 126453166309478) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11745452195) (lf 126450682986568) (lf 11745452195) (lf 11745452195)) (node (lf 1695947) (lf 7453205264187376533526) (lf 1695947) (lf 1695947)) (lf 3260685)) (node (node (lf 1204243) (lf 981870488727535644) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 792714901499052040) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 891813892027105312) (lf 186922681647172) (lf 186922681647172)) (lf 3277119)) (node (node (lf 8043618172539877081226) (lf 8486322028001467220020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399583387) (lf 891809487940616200) (lf 103916399583387) (lf 103916399583387)) (node (lf 1605796) (lf 1044946176573243466) (lf 1605796) (lf 1605796)) (lf 3449251)) (node (node (lf 2617548835) (lf 1035927976699134006) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 7453205258689818394636) (lf 106115691421873) (lf 106115691421873)) (lf 16510501042) (lf 100064618610742)))) (node (node (node (node (lf 548883) (lf 105562176749632) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 864793391090106426) (lf 12148121765) (lf 12148121765)) (node (lf 5570617411) (lf 7305766414088694906892) (lf 5570617411) (lf 5570617411)) (lf 1810621)) (node (node (lf 6346382602072256233604) (lf 8486313007608072929308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580123812) (lf 126450683084884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960239304844) (lf 8191210135125922136086) (lf 120960239304844) (lf 120960239304844)) (lf 3277083)) (node (node (lf 46732801122309) (lf 810742498980167724) (lf 46732801122309) (lf 46732801122309)) (node (lf 846777897163571348) (lf 936831191234035720) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232909840411) (lf 7305658340891777351716) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 8117414157133615890572) (lf 98962489540660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7084401006900703232156) (lf 999907975236206600) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 62129454243913) (lf 85770967253020))) (node (node (node (lf 872488965) (lf 9060679752) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 1144016568389992506) (lf 12282290339) (lf 12282290339)) (node (lf 12027628456416746422278) (lf 7674593213570546450452) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 140203773386943)) (node (node (lf 1302667) (lf 837755298235498524) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1144034160576233562) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 6272631660065350516762) (lf 16040730831) (lf 16040730831)) (lf 3211559)) (node (node (lf 1499287) (lf 864785694508711980) (lf 1499287) (lf 1499287)) (node (lf 105015642841255) (lf 882793492458504200) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7453376409769309945894) (lf 1826911) (lf 1826911)) (lf 3490139)) (node (node (lf 10671579287) (lf 98963563479092) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 7231790286609372577804) (lf 106115691405495) (lf 106115691405495)) (lf 13503584177088541540398) (lf 94567060471852))) (node (node (node (lf 1105927) (lf 119854821228555) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 981890278326222912) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874309) (lf 8560226080294565445652) (lf 57729796874309) (lf 57729796874309)) (lf 3514795)) (node (node (lf 3288473609) (lf 85769423749148) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 765688905285599240) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298454544) (lf 7305649331493499338784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3506485)) (node (node (lf 85232590831888008332066826) (lf 981879284820557868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515701) (lf 855775192826560520) (lf 1515701) (lf 1515701)) (node (lf 17114587295) (lf 909831590682116158) (lf 17114587295) (lf 17114587295)) (lf 3244399)) (node (node (lf 10625756967207516225564) (lf 864791189650931766) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9371810785588751548590) (lf 8559964867118130970636) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 62129856716849) (lf 1035926877187244043))) (node (node (node (lf 352267) (lf 139647037456496) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 119854284357704) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 6493992586751244533782) (lf 13893198019) (lf 13893198019)) (lf 3244303)) (node (node (lf 10403094675) (lf 85769960816668) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 891794094777597960) (lf 12550840499) (lf 12550840499)) (node (lf 1827027) (lf 1044936279357980704) (lf 1827027) (lf 1827027)) (lf 3408193)) (node (node (lf 15944730714125) (lf 7084387492795500675124) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 108863999754248) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 7305793463174249873470) (lf 57731273252903) (lf 57731273252903)) (lf 3187075)) (node (node (lf 11208532131) (lf 981884780768084022) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 6272631652368769122316) (lf 141300197744825) (lf 141300197744825)) (lf 8121147447) (lf 100063611633675)))) (node (node (node (node (lf 1204357) (lf 105561169854471) (lf 1204357) (lf 1204357)) (node (lf 1482917) (lf 102262635036730) (lf 1482917) (lf 1482917)) (node (lf 14161584323) (lf 7305586274501646270484) (lf 14161584323) (lf 14161584323)) (lf 1720444884563640414)) (node (node (lf 253963) (lf 6863008536317934354460) (lf 253963) (lf 253963)) (node (lf 846773498580074636) (lf 126451354222676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 7674737329858134196246) (lf 6376005711) (lf 6376005711)) (lf 3440925)) (node (node (lf 10537312403) (lf 819749695819005996) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 738675003700232200) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 891813892295540772) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178833)) (node (node (lf 4228128799) (lf 1144013269854912564) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 999913472794427400) (lf 35738356244511) (lf 35738356244511)) (lf 13282196226605860044872) (lf 1035913683047514123))) (node (node (node (lf 1409392645) (lf 9060483156) (lf 1409392645) (lf 1409392645)) (node (lf 15503646887) (lf 1144016568390189114) (lf 15503646887) (lf 15503646887)) (node (lf 12027736546106338197510) (lf 7674638249566820237332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1148553160883421374)) (node (node (lf 1433735) (lf 837755300651417628) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 8053981280) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 855785094605422618) (lf 14966972615) (lf 14966972615)) (lf 3326247)) (node (node (lf 12416458903) (lf 1035922479140896812) (lf 12416458903) (lf 12416458903)) (node (lf 7010591510958326464662) (lf 999887084514967560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701903) (lf 7305703380186586021930) (lf 69825498701903) (lf 69825498701903)) (lf 3318163)) (node (node (lf 14966579351) (lf 1035926878395613236) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 8191020978444014092300) (lf 106115691372719) (lf 106115691372719)) (lf 17114718439) (lf 819754091852234763))) (node (node (node (lf 581639) (lf 126452897726560) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 105561170116672) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 7010456384819777716246) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3211529)) (node (node (lf 5436219409) (lf 85768350105628) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 891789696731021320) (lf 12953460911) (lf 12953460911)) (node (lf 5704933443) (lf 7305658338692754096160) (lf 5704933443) (lf 5704933443)) (lf 3424567)) (node (node (lf 120407060603027) (lf 94566053969964) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 936839987327189000) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556818464) (lf 936856486981271620) (lf 193520556818464) (lf 193520556818464)) (lf 3482023)) (node (node (lf 106113677910173) (lf 100061195862070) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371806279240076607646) (lf 7305604284502109274124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 62129454063665) (lf 98964099989515))) (node (node (node (lf 1400971) (lf 774704902646890524) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 8053850184) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832771275) (lf 7305658333195195957270) (lf 14832771275) (lf 14832771275)) (lf 3178773)) (node (node (lf 12013723795) (lf 9371981903129110954012) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1044916484389896200) (lf 12282388643) (lf 12282388643)) (node (lf 2023647) (lf 7674701306558673305632) (lf 2023647) (lf 2023647)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 837768493180338228) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 846779546229620890) (lf 127555697704968) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 131407277777063) (lf 8191246185913173721150) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 12013854883) (lf 100063075106870) (lf 12013854883) (lf 12013854883)) (node (lf 106115557105825) (lf 7010510422517748121612) (lf 106115557105825) (lf 106115557105825)) (lf 17114783975) (lf 981886979388424203))))) (node (node (node (node (node (lf 286725) (lf 102262634921995) (lf 286725) (lf 286725)) (node (lf 1315075282931302404) (lf 9371981917422762115126) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 9445602264933595480224) (lf 7305703363693911605260) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023607)) (node (node (lf 9887652990688889487364) (lf 6715425576528734748700) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020201997) (lf 8053981256) (lf 3020201997) (lf 3020201997)) (node (lf 14832771269) (lf 7674638250666331865110) (lf 14832771269) (lf 14832771269)) (lf 3227927)) (node (node (lf 1220629) (lf 7084360466799689891884) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 747680004065902600) (lf 1482805) (lf 1482805)) (node (lf 14967005383) (lf 7453376406470775062560) (lf 14967005383) (lf 14967005383)) (lf 3260743)) (node (node (lf 103914386186381) (lf 864790090139303988) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 999903577189629960) (lf 12685107357) (lf 12685107357)) (node (lf 1108016365787996358) (lf 8781587032269226901566) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 105562176487435))) (node (node (node (lf 1204363) (lf 5637734411) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 102262098264122) (lf 1368103) (lf 1368103)) (node (lf 46734143692867) (lf 7674539170375017906196) (lf 46734143692867) (lf 46734143692867)) (lf 141304358953151)) (node (node (lf 647215) (lf 819740900531290140) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1035947767908532314) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8560226081394077073430) (lf 6375989319) (lf 6375989319)) (lf 3244321)) (node (node (lf 810733704834072708) (lf 837764094328520748) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578646) (lf 891797393312530440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867210) (lf 855785095410728998) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424597)) (node (node (lf 4228112407) (lf 1144013269855010868) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 5903624713299868942348) (lf 69823216705591) (lf 69823216705591)) (lf 15973564586) (lf 819749693805658123))) (node (node (node (lf 4630814725) (lf 9060614228) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 1144019866924679232) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 7305793440084505690132) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3195139)) (node (node (lf 7600842271574581133446) (lf 864776896805077020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 139646433427568) (lf 16040583343) (lf 16040583343)) (node (lf 62127843434569) (lf 8191210137324945391642) (lf 62127843434569) (lf 62127843434569)) (lf 3178801)) (node (node (lf 1515681) (lf 94564443127852) (lf 1515681) (lf 1515681)) (node (lf 106115288719541) (lf 101166075904008) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288357382577569822) (lf 882806693846089776) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3490145)) (node (node (lf 53328528793629) (lf 837769591081353270) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015911309487) (lf 6051207673089068548108) (lf 105015911309487) (lf 105015911309487)) (lf 140203773452463) (lf 98965106786356))) (node (node (node (lf 9740205138888510980100) (lf 139647037456480) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 1144019866925072448) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500754599946) (lf 828750302432985110) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3178765)) (node (node (lf 14027071633) (lf 981870487116922908) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 720657306387382280) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 7674638256163890004000) (lf 1728659) (lf 1728659)) (lf 3506491)) (node (node (lf 8043492070650799079562) (lf 819754093865517108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 936842186350477320) (lf 105016045559979) (lf 105016045559979)) (node (lf 15637979301) (lf 1044943977549987910) (lf 15637979301) (lf 15637979301)) (lf 3375481)) (node (node (lf 12953329809) (lf 1144014369366540342) (lf 12953329809) (lf 12953329809)) (node (lf 1441187619047604256) (lf 828750301761896460) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 2023635) (lf 864791188308672523)))) (node (node (node (node (lf 286731) (lf 105562176651328) (lf 286731) (lf 286731)) (node (lf 1351843) (lf 864793387868880954) (lf 1351843) (lf 1351843)) (node (lf 4765294659) (lf 882806691430170636) (lf 4765294659) (lf 4765294659)) (lf 25233924200)) (node (node (lf 10537246853) (lf 810733700471226396) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 119854284357716) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960239354052) (lf 936849887629803542) (lf 120960239354052) (lf 120960239354052)) (lf 3162395)) (node (node (lf 29139004465157) (lf 810742497369554988) (lf 29139004465157) (lf 29139004465157)) (node (lf 169328347742228) (lf 882787994900283400) (lf 169328347742228) (lf 169328347742228)) (node (lf 1108007568218308758) (lf 7674755349754201849888) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3457353)) (node (node (lf 8117414157133615939732) (lf 864790092555223092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 936856480001851400) (lf 12685058221) (lf 12685058221)) (lf 1108016365720617126) (lf 9060614155))) (node (node (node (lf 1597603) (lf 126450682888203) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 981886981401952314) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 7305649324896429572116) (lf 1630279) (lf 1630279)) (lf 140204310388959)) (node (node (lf 1302673) (lf 9371765730346996776988) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 9371981937213971415130) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 7305631313796454940698) (lf 14027448523) (lf 14027448523)) (lf 3195173)) (node (node (lf 1252030385236402182) (lf 864785691287486508) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105015777091751) (lf 792721498568917000) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810651) (lf 7674701309857208188966) (lf 1810651) (lf 1810651)) (lf 3359067)) (node (node (lf 10805829783) (lf 981883682867068980) (lf 10805829783) (lf 10805829783)) (node (lf 96111964126363120197550110) (lf 6493920523659648335884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1957999) (lf 94563637493767))) (node (node (node (lf 11074183301) (lf 1035947767908483083) (lf 11074183301) (lf 11074183301)) (node (lf 15637815461) (lf 105560633147456) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874311) (lf 8560181044298291658772) (lf 57729796874311) (lf 57729796874311)) (lf 3326211)) (node (node (lf 3288473613) (lf 981870486714122268) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 720652908340805640) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396644407632502259728) (lf 8560181047596826542106) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3375413)) (node (node (lf 50031738740763) (lf 981879283209945132) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 765703198936973320) (lf 12953526455) (lf 12953526455)) (node (lf 140202699612367) (lf 7674737344151785357360) (lf 140202699612367) (lf 140202699612367)) (lf 3228009)) (node (node (lf 53330676293649) (lf 837769593765707830) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551866527) (lf 7010438364923710062604) (lf 140200551866527) (lf 140200551866527)) (lf 7584210993) (lf 98962489376775))) (node (node (node (lf 1138699) (lf 1144040757645852683) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 7516880968) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 7674566193072293806102) (lf 14698504387) (lf 14698504387)) (lf 3293453)) (node (node (lf 1543675923) (lf 9371927859933582409756) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 101165002031112) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 909828290536620064) (lf 186922681647124) (lf 186922681647124)) (lf 3309887)) (node (node (lf 1286173) (lf 819754095744565300) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 936845484885409800) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 999913478834339920) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 2885984291) (lf 100063075008566) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 7674566187574735667212) (lf 106115691421857) (lf 106115691421857)) (lf 2023543) (lf 1035927976698888203)))) (node (node (node (node (lf 548899) (lf 1035933474257109003) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 102260219117626) (lf 11611185285) (lf 11611185285)) (node (lf 6644359235) (lf 7674701295563557027852) (lf 6644359235) (lf 6644359235)) (lf 17181671612)) (node (node (lf 253969) (lf 810733702350274588) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 7516979284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 7305793441184017317910) (lf 1695823) (lf 1695823)) (lf 3326235)) (node (node (lf 10182836931262867980292) (lf 9371756731943835041836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828761849185206420) (lf 999881586956746760) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1558297154224275530) (lf 7674611236765148987428) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244363)) (node (node (lf 1302559) (lf 1035926877187407924) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1044943972181000200) (lf 1564735) (lf 1564735)) (lf 66527500755017) (lf 981870486713761799))) (node (node (node (lf 1409359877) (lf 9329115208) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 1035930176930496570) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 7305676346494193844244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1153061708850118878)) (node (node (lf 1433739) (lf 8043618171436002656284) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 126451354222688) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 6493992588950267789338) (lf 13893198023) (lf 13893198023)) (lf 3227943)) (node (node (lf 100615985488019) (lf 94563637723180) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 891800691847462920) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 7674737338654227218470) (lf 53332690034767) (lf 53332690034767)) (lf 3539291)) (node (node (lf 12819095707) (lf 98964100350004) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 7305577262904345001996) (lf 106115691405487) (lf 106115691405487)) (lf 13503521126143398363182) (lf 1035922479140667403))) (node (node (node (lf 73735) (lf 119856096542810) (lf 73735) (lf 73735)) (node (lf 1044936280432230564) (lf 981890279399964736) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 8781587009179482718228) (lf 44535120437257) (lf 44535120437257)) (lf 3547567)) (node (node (lf 5435957257) (lf 85769960620060) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 792710503452475400) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027440272) (lf 7674584212968361459744) (lf 14027440272) (lf 14027440272)) (lf 3522869)) (node (node (lf 85232590957989897410068490) (lf 9371927868729675431980) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581241) (lf 882796790993436680) (lf 1581241) (lf 1581241)) (node (lf 1144036915530023070) (lf 936853188446388286) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 8043645207327418089526) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9371810785588751548574) (lf 8781325796003048243212) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7584161873) (lf 98963563118599))) (node (node (node (lf 614411) (lf 139646433361931) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 119854821228616) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 7305649325995941199894) (lf 14698537163) (lf 14698537163)) (lf 3260687)) (node (node (lf 12013707411) (lf 1144000075715575836) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 909808493555515400) (lf 12148170915) (lf 12148170915)) (node (lf 1728711) (lf 1071957877122252832) (lf 1728711) (lf 1728711)) (lf 3440961)) (node (node (lf 18143888187405) (lf 837768491569725492) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 111063023042568) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 61029808136231) (lf 7674728344649111994430) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 11476967587) (lf 981884781841825846) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 6493992581253686394892) (lf 106115691323553) (lf 106115691323553)) (lf 8523800679) (lf 1144014369366392843)))) (node (node (node (node (lf 1335429) (lf 105561169854475) (lf 1335429) (lf 1335429)) (node (lf 1351813) (lf 1144016568389795898) (lf 1351813) (lf 1351813)) (node (lf 13624729795) (lf 7674521155976508391444) (lf 13624729795) (lf 13624729795)) (lf 1720444884563640382)) (node (node (lf 385035) (lf 7084369465202851627036) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 126451891093588) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8191246163922941165590) (lf 7449747535) (lf 7449747535)) (lf 3490077)) (node (node (lf 12147925139) (lf 8043600165833586163756) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 747682203089190920) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 936849888569327652) (lf 122610379350171) (lf 122610379350171)) (lf 3244369)) (node (node (lf 6375612447) (lf 981883680853753908) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956091) (lf 1044949469739221000) (lf 69823350956091) (lf 69823350956091)) (lf 1908967) (lf 85769423388683))) (node (node (node (lf 2483134469) (lf 6443139083) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 105558754000960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165251) (lf 891813891221798932) (lf 13893165251) (lf 13893165251)) (lf 17249067201)) (node (node (lf 1695879) (lf 9371783744745506291740) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 139646433362016) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 882806692369694746) (lf 16040714439) (lf 16040714439)) (lf 3162411)) (node (node (lf 1319063) (lf 94565516771372) (lf 1319063) (lf 1319063)) (node (lf 9076653869361651925142) (lf 1044923081459761160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 891813892698193962) (lf 69825498701855) (lf 69825498701855)) (lf 3342687)) (node (node (lf 14966841503) (lf 9371981916323250487348) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 8559955859918876213260) (lf 106115691372703) (lf 106115691372703)) (lf 16040911055) (lf 837768495797583924))) (node (node (node (lf 1237127) (lf 126450683084811) (lf 1237127) (lf 1237127)) (node (lf 32438747488291) (lf 1144019866924875840) (lf 32438747488291) (lf 32438747488291)) (node (lf 12101532530700077006856) (lf 7305604289999667413014) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3227913)) (node (node (lf 10805715085) (lf 1035913683047972892) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 936825693675814920) (lf 12953460909) (lf 12953460909)) (node (lf 5704933395) (lf 7674593220167616217120) (lf 5704933395) (lf 5704933395)) (lf 3522871)) (node (node (lf 120409073885339) (lf 1144008871808794668) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 1044926379994693640) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401457250336) (lf 1044942878038360132) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359091)) (node (node (lf 12953329823) (lf 981884780365283382) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 7453178237092054122508) (lf 1581121) (lf 1581121)) (lf 974931) (lf 98965375615028))) (node (node (node (lf 1663115) (lf 774704903452196892) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 139646433230920) (lf 3020251173) (lf 3020251173)) (node (lf 14027415693) (lf 7674593214670058078230) (lf 14027415693) (lf 14027415693)) (lf 3195157)) (node (node (lf 14161207443) (lf 85769960947740) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1071938082556772360) (lf 12282388627) (lf 12282388627)) (node (lf 1826967) (lf 8560145022098342395936) (lf 1826967) (lf 1826967)) (lf 3227973)) (node (node (lf 1279039888305586188) (lf 837768494254080052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 855786745484361882) (lf 130854232637448) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108608413863) (lf 8560181067388035842110) (lf 128108608413863) (lf 128108608413863)) (lf 3408255)) (node (node (lf 12013887651) (lf 100063611977782) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 7305658327697637818380) (lf 141300197630113) (lf 141300197630113)) (lf 2089207) (lf 102263641866298))))) (node (node (node (node (node (lf 548869) (lf 1144016568389681163) (lf 548869) (lf 548869)) (node (lf 1315079680977813508) (lf 100063612108854) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 9445602264933327044768) (lf 7674638245168773726220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 206716307161192)) (node (node (lf 95118293082253) (lf 6862999529118679597084) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 139646433361992) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366541) (lf 855785094336987158) (lf 14027366541) (lf 14027366541)) (lf 3277079)) (node (node (lf 29139004465171) (lf 810742495758942252) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856932) (lf 765694402843820040) (lf 169328347856932) (lf 169328347856932)) (node (lf 14161600663) (lf 7674737335355692335136) (lf 14161600663) (lf 14161600663)) (lf 3293511)) (node (node (lf 103914654638221) (lf 8043645206227906461748) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559221) (lf 1044939574134423560) (lf 12953559221) (lf 12953559221)) (node (lf 1108016365787996326) (lf 8191246189211708604484) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 9060286475))) (node (node (node (lf 1335435) (lf 119855827861576) (lf 1335435) (lf 1335435)) (node (lf 30239724199971) (lf 102262635135034) (lf 30239724199971) (lf 30239724199971)) (node (lf 1459212463588810756) (lf 828750302298767380) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 141304358887647)) (node (node (lf 81605370723245044590002182) (lf 8486322014807327686684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 119854284406874) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 6125039693076896153626) (lf 7449731143) (lf 7449731143)) (lf 3277089)) (node (node (lf 10256632915856606773254) (lf 8043618180232095678508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 936833390257324040) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867162) (lf 891813892429758502) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473749)) (node (node (lf 6375596055) (lf 981883681256456244) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705583) (lf 6051198665889813790732) (lf 69823216705583) (lf 69823216705583)) (lf 1654954) (lf 837764092583575563))) (node (node (node (lf 10000375941) (lf 7516880907) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 981890277923520576) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453701) (lf 7674728321559367811092) (lf 44535120453701) (lf 44535120453701)) (lf 3227907)) (node (node (lf 1187857) (lf 864776898415689756) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 666609712007053320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 7305793443383040573466) (lf 62128917192777) (lf 62128917192777)) (lf 3211569)) (node (node (lf 101165808402580) (lf 94565516869676) (lf 101165808402580) (lf 101165808402580)) (node (lf 12416639157) (lf 855774093314916360) (lf 12416639157) (lf 12416639157)) (node (lf 14967070927) (lf 891813893100847152) (lf 14967070927) (lf 14967070927)) (lf 3514795)) (node (node (lf 53330676293663) (lf 837769591886659638) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911309471) (lf 6124994649384040972300) (lf 105015911309471) (lf 105015911309471)) (lf 1144045712428351662) (lf 98961684070411))) (node (node (node (lf 9740205138888510980100) (lf 126451354222603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 119852807913544) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 7010483406417541988374) (lf 13893198019) (lf 13893198019)) (lf 3195149)) (node (node (lf 14027202705) (lf 8486484144393913319452) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 738671705165299720) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 855785095008075808) (lf 14698569923) (lf 14698569923)) (lf 3522875)) (node (node (lf 8043618172539944263818) (lf 8043600170231632674868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 101166881308680) (lf 105016045559963) (lf 105016045559963)) (node (lf 1900740) (lf 1071965575314260038) (lf 1900740) (lf 1900740)) (lf 3408249)) (node (node (lf 864779649745649808) (lf 981884780365381686) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 7010483400919983849484) (lf 175926222913568) (lf 175926222913568)) (lf 2023603) (lf 100064618414134)))) (node (node (node (node (lf 548875) (lf 105558753935371) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 864793388674187322) (lf 11611185315) (lf 11611185315)) (node (lf 6644342851) (lf 891813890684928012) (lf 6644342851) (lf 6644342851)) (lf 2105565)) (node (node (lf 11610988677) (lf 8043591149838238384156) (lf 11610988677) (lf 11610988677)) (node (lf 103915460059277) (lf 119854821228628) (lf 103915460059277) (lf 103915460059277)) (node (lf 120960239353996) (lf 7305766419586253045782) (lf 120960239353996) (lf 120960239353996)) (lf 3195163)) (node (node (lf 46731190509573) (lf 8486313016404165951532) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996995733) (lf 891795194289242120) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 8560226086891635212320) (lf 1794139) (lf 1794139)) (lf 3490121)) (node (node (lf 8117414157133615939724) (lf 9371810779537410097204) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 1044942872669356040) (lf 12685058205) (lf 12685058205)) (lf 1908841) (lf 774704900767711243))) (node (node (node (lf 7158066364012550996100) (lf 9060614216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 102262098362426) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 7674584206371291693076) (lf 56629748359235) (lf 56629748359235)) (lf 140204310388927)) (node (node (lf 1433745) (lf 7084387479601361141788) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 119854821408858) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 7453205266386399789082) (lf 14027448519) (lf 14027448519)) (lf 3227941)) (node (node (lf 1237139) (lf 864785692092792876) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 101165807435784) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 7305793449980110340134) (lf 14832853149) (lf 14832853149)) (lf 3391835)) (node (node (lf 12819112095) (lf 9371927873127721943092) (lf 12819112095) (lf 12819112095)) (node (lf 96114251527134608588390430) (lf 828743704692031500) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 69826572574823) (lf 94563637493771))) (node (node (node (lf 13221666949) (lf 119855828041818) (lf 13221666949) (lf 13221666949)) (node (lf 15637880997) (lf 105561170018368) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 7674755343157132083220) (lf 44535120453641) (lf 44535120453641)) (lf 3350935)) (node (node (lf 5435957261) (lf 85768350007324) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 738667307118723080) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540187664) (lf 6272631663363885400096) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3391797)) (node (node (lf 50031738707987) (lf 8486484153190006341676) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515703) (lf 792724797103849480) (lf 1515703) (lf 1515703)) (node (lf 140202699612319) (lf 882809992917844030) (lf 140202699612319) (lf 140202699612319)) (lf 3309929)) (node (node (lf 10625612834976808796176) (lf 837769594302578742) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200551833759) (lf 7305586270103599759372) (lf 140200551833759) (lf 140200551833759)) (lf 62129856913489) (lf 98965106982964))) (node (node (node (lf 106507) (lf 9060679792) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 8053751880) (lf 12550758563) (lf 12550758563)) (node (lf 1663171) (lf 8781370837496880168982) (lf 1663171) (lf 1663171)) (lf 3162383)) (node (node (lf 1812111379) (lf 1035913683048071196) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 855765297221763080) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 936849888300892192) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3350935)) (node (node (lf 18143888236565) (lf 819754096281436212) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 104465953177608) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616135) (lf 1044949475108126800) (lf 61029942616135) (lf 61029942616135)) (lf 3506553)) (node (node (lf 2886000675) (lf 100063611879478) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 8560009903114404757516) (lf 106115691389105) (lf 106115691389105)) (lf 8523817079) (lf 100064618741814)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176880704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417381) (lf 102261024423994) (lf 1417381) (lf 1417381)) (node (lf 13356277955) (lf 7674737324360576057356) (lf 13356277955) (lf 13356277955)) (lf 2089087)) (node (node (lf 385041) (lf 810733702887145500) (lf 385041) (lf 385041)) (node (lf 846773498580123788) (lf 8053850196) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 7674728322658879438870) (lf 5436465227) (lf 5436465227)) (lf 3375389)) (node (node (lf 10182981046450943836164) (lf 6863008545114027376684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 846776247694688404) (lf 1044917583901540360) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1558297154224275482) (lf 8191120070829955956772) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342667)) (node (node (lf 2214846491) (lf 98963563282484) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 1071965570347876360) (lf 35738356244535) (lf 35738356244535)) (lf 66528037642313) (lf 981870490002604060))) (node (node (node (lf 2483101701) (lf 139647037456456) (lf 2483101701) (lf 2483101701)) (node (lf 12282355879) (lf 102262635364410) (lf 12282355879) (lf 12282355879)) (node (lf 12027736542807803314182) (lf 7674611227969055965204) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1153061708850118846)) (node (node (lf 1695883) (lf 837755299040804892) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 126451891093600) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 7305658335394219212826) (lf 14966972619) (lf 14966972619)) (lf 3260711)) (node (node (lf 12282224791) (lf 981879282807144492) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 909815090625380360) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701915) (lf 8560181054193896308774) (lf 69825498701915) (lf 69825498701915)) (lf 3162463)) (node (node (lf 14966579355) (lf 1144013269855109172) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 7453151215494289850380) (lf 106115691405471) (lf 106115691405471)) (lf 13503584177088541343790) (lf 94566053412875))) (node (node (node (lf 188423) (lf 1144034161180262490) (lf 188423) (lf 188423)) (node (lf 127555698213028) (lf 981890279936835648) (lf 127555698213028) (lf 127555698213028)) (node (lf 57729259970569) (lf 5903651740395191353366) (lf 57729259970569) (lf 57729259970569)) (lf 3383707)) (node (node (lf 3288604689) (lf 1144000075715379228) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 101164465094664) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 828753601639006240) (lf 1728595) (lf 1728595)) (lf 3359031)) (node (node (lf 102815008792731) (lf 94566053838892) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 891803990382395400) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 999903583229689918) (lf 53332689952801) (lf 53332689952801)) (lf 3309935)) (node (node (lf 10625756967207516209168) (lf 864791190456238134) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9371810785588751483038) (lf 6051225687487578062860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7584161841) (lf 98963563118603))) (node (node (node (lf 1155211) (lf 139646433427467) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 1144034160575987784) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 7674584207470803320854) (lf 14698504387) (lf 14698504387)) (lf 3293455)) (node (node (lf 14161191059) (lf 1035913683719208988) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 936830091722391560) (lf 12148170899) (lf 12148170899)) (node (lf 1728663) (lf 7305766425083811184672) (lf 1728663) (lf 1728663)) (lf 3506497)) (node (node (lf 1279039888305635348) (lf 837768492375031860) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855787295844221082) (lf 114361557975048) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135805726957799) (lf 7453376422963449479230) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)) (node (node (lf 12013838499) (lf 981884782378696758) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 7674584201973245181964) (lf 141300197744817) (lf 141300197744817)) (lf 8523800631) (lf 864793387331960843)))) (node (node (node (node (lf 1597573) (lf 1144019866924613643) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 981886979388637242) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 8191029990041315360788) (lf 14161633475) (lf 14161633475)) (lf 1720444884563509310)) (node (node (lf 647179) (lf 819740898920677404) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 8053981268) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8560181045397803286550) (lf 5302214727) (lf 5302214727)) (lf 3522845)) (node (node (lf 10537312389) (lf 819749698234925100) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 101165404733448) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 7674737337554715590692) (lf 121510733373595) (lf 121510733373595)) (lf 3342673)) (node (node (lf 2080595991) (lf 98962489638964) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 1071971067906097160) (lf 35738356211759) (lf 35738356211759)) (lf 16040681643) (lf 85769960259591))) (node (node (node (lf 4630618117) (lf 9328918612) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 105559559307328) (lf 11879637157) (lf 11879637157)) (node (lf 127007486173379) (lf 936849887495585812) (lf 127007486173379) (lf 127007486173379)) (lf 17249059008)) (node (node (lf 1433759) (lf 864776895194464284) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 139646433427552) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 891813891624452122) (lf 16040845519) (lf 16040845519)) (lf 3195179)) (node (node (lf 1515671) (lf 94566053642284) (lf 1515671) (lf 1515671)) (node (lf 9076626847213796245654) (lf 747687700647411720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 7453376411968333201450) (lf 69825364451407) (lf 69825364451407)) (lf 3375457)) (node (node (lf 8191210140627843104918) (lf 98964100481076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117047) (lf 8781316788803793485836) (lf 140200686117047) (lf 140200686117047)) (lf 16040911023) (lf 837768490630152203))) (node (node (node (lf 1368199) (lf 9060614240) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1035933474928508992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 7453178242589612261398) (lf 1663051) (lf 1663051)) (lf 3260681)) (node (node (lf 11879456909) (lf 85769423847452) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1044912086343319560) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 8781397864592202580000) (lf 6107586627) (lf 6107586627)) (lf 3359035)) (node (node (lf 120409073901723) (lf 6863008549512073887796) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814563866) (lf 792726996127137800) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556703776) (lf 909835988728627270) (lf 193520556703776) (lf 193520556703776)) (lf 3391859)) (node (node (lf 10805813393) (lf 1035927976699035702) (lf 10805813393) (lf 10805813393)) (node (lf 35738356162593) (lf 7674539165976971395084) (lf 35738356162593) (lf 35738356162593)) (lf 974899) (lf 1144013269854748683))) (node (node (node (lf 1155085) (lf 8043555121041219354652) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 126451354222664) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832722117) (lf 6494019608349008805910) (lf 14832722117) (lf 14832722117)) (lf 3227925)) (node (node (lf 12013756563) (lf 1144000075715706908) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 693636807732150280) (lf 12550824099) (lf 12550824099)) (node (lf 2023623) (lf 8781505950983259668512) (lf 2023623) (lf 2023623)) (lf 3162439)) (node (node (lf 88521223397517) (lf 837768494790950964) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559227) (lf 882809985133166600) (lf 12953559227) (lf 12953559227)) (node (lf 135805726941351) (lf 8781541996272953114686) (lf 135805726941351) (lf 135805726941351)) (lf 3441023)) (node (node (lf 801734203301724323) (lf 1144014369366736950) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7121298999747529801888) (lf 828755799320117260) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 17114783927) (lf 1035930175722176523))))))
set_option maxRecDepth 524288 in
private def p26859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e40b1416980f205a26c6c05f1b191af635e826080c73a7c0314e6580e203bc0b781508cbb19743b186c905a216ac16a418b81a639920c4c18b0c260622778c2a301ae0f7c1684e9183423a6c74881ce9d37068402c831f1d353bbe34286e89ddb1554775c4e10a553ba672986ed8e761bb2203c60f0c2610021ffc4070c220ffa38bc6ef0e2d1a363b9868c9dcf03b40934e2380f206dc77140a7814e174c711422d80b208b233ac675014d3b9607384af01893b8e0738ee189620312358c6b101093b7e44d83a1115d3b7616d80c49db701cc7224ed98dfe196276bc68f0e013b560018ed380aa018a768c6591d5d3b3e74881d49c8f391c0534e27854e389a75cc0e70cdd1c4e3ba87128cdf01ec15980c480cf0154053866f0ee6196403380051c51392602a8eb88e07029c72481288ce7029c33786730ee61d8c32c87031d733ae42194ebd814e19bc3b98ebc9d9b017c15a80c49d9306840388ec89d970c7c35c4ec981e20c7c7224ec780660212762ce6d0d813b0e069849f0c913afe24b805508223afa760c0551d7f113c21a4ebd8e36133a75dc0c1015a135275cc00700c919e633c80a69d6f18641d84eb580aa04a238ece6d0e39192622880550c913ace33780a69c47388c16a4e299c5208b23afc7770ebe178a755c0551d553ac673686c880d738f40354eaf80aa01aa756c14303193aae01b80629d53034415086b89d4f015471f4ea587be0b52719c55709a51ae602a8e530e761ae41158011000a38ca729c0550cc21a247294e479c8e08ba375c7550dd53a8e34286909c6f005c0538e370c891b0e39d86c28dfb1d8c37e47098dde1c22358c6b1014d19c633880a69d433a3c1f34e9f9cde073a74ece6d0cd13a6e07881269d330adc1eb425f80e6097a74bc39d07c13a563be86e18eee1b82749c05501a206640e781271d231a14352466d8d861cec3364e638bde14dc36e429180ee037c1488e629d1f1da437a464b8c961c7a710c0a71c420192329c6530e513a366e7855a9d1717bc3044df18efa1cbe3bb872e8dbf37c436f47698ed61da233bc677014d1c8e3bb87229b8f0bac18446bd8d7a371c1684e8987c21bc637886de9d0f38141834e8585d60c1a741c1b507b53a0636a86fb0ee2364a73fc5ef1cfb1b5437d87710c1539ee17783a506b91de63bd87791c1139e6175835d1cef1b7c3bd87650c1139d625980c49ce712fc2aa4d9d815a02cc6ce4e6b85d639aa35fc261014e38dc35f4e718ee61af235ac7630d6939be3528e6d8ec61972732c0591cc9391602b8e449cd70c1c6f4835c9cd31dec36f4e679c0a1822363c6bf0d8e0b4a732c03500c5381e70386088ccf1dd43334e259c4a0b4a731c0490125395e039805903de395c1308e618d66397e3ba86be9c8f391c35a4e4380b2395a358c66f0ee61992327c7090c97029c32786788c871ac435c86430c9619643838e429cbb19cc0534649814e19bc33986430c9219643818e439c86019a72dc7630e05396636582d29caf07bc1164e55882210ea729c0630006049a728c6670d8f1dd43634e4f80fa393625680c49c9739240534e459c8a029a342c7630d0939263428e478ec619ca722c6751b7e049a365c64b0d95390e00384348d031dcc3404e4180ae00dc0688e3f80c638f60538e219c421962349c7550d2538be71786b09c77067c0934e398ee61ac2347c7750d1d1bfe3b986fe9c6f1dd43384e3587ea0f5a0b3c07902cd1a1e34387550d6d38ce09380631c631a04717c7730cb119f63ba867c9c5b192c35c4e2b81b2073a714c6b9014e192c33b4e2783de08aa712c0a71c471b14710c7730cdd3676023809282d701e40b543d58bde36721e9c3d5017e0f4a6e9c605069a04cc17d833c8dbb131c2cb8dd28cab195436e4e1f861237a66f486de9c3b07ec2f54e1b898e156270cc7290c16194e329876e8caf195c6f94e178bde382432bc6570ef138561ae85e10a2d384e099833e9c2302242494e0f8be216543034e0d829605da705c72905d6194c36983089c1317bc30f4ddf9bbe1b7a703c3091c0b1d9c367c7770d9d380e3b3860a8ca31da432886f507c1195e32b87650c1538063bc86570d9a0c226ffc5e1061137f62f7860a9bf7072c2ad46f18cae1bc26fcc72509d937de2ad87450ca61bdc1f14df589b2145a6f9c5f70c3d37c632b86f107c51b5e3bd86d69bdf156439187770e8137b60e583e28da31b441f186510de937ae3bc8de98ef61b326f3c2e90611379629686148ec31d842f147258ed61c926f1c7330e8e1b926f0c7210e5b1dec3964ddf8ef61d926eec6510db60c926edc69b1bb31dac3684dd7857a09c26eac52d08e212326e9c6071ba315646e7c7690ed61d0a6e6c5f707420c8a6e5c1f703ea0dea145c1f5051609c26e4c3b906ed371e3b986c49b8b0e0c1bd4dc38c7a0e2430a4dc18e0a36fe3aa86869b7b0e0417983109b7702dc05e802e9b7307dc2f54db792b60e0c51b4db5897e031239bc7730e6d36ce05580b903cd36c64998383142536be25884d49b5b02fc0f34dab8572171a6d4c4af0447018420b84448423088c108802e9b4f0e2c6d2c5310c29368e0fc82709b4316046c64d9f81ee04040c64d9d8c12366e30e8d998eca365e3bd87789b2b04040b24d938be6182a6c8c5df060d363e177839706b536360fc82bb0479) (q (ReplayFast.packedGroup 6 0x1ffc311886d0bde380c03880730dc21c8c2768f538bc20d823c5c52f0aae0704311886d0bde0e140ae818f008e182c082862310da17bc3c5806d0ece1d943918d9709da187c26b83950a560ddc07a82ff08da00ba5eec1050c4621b4038806f00e6156c2998537109a138443387670d321b84391817b09da1e6c2f0852f06c23d8c29348678c4637f443647b5857a0f5a3a1c7410e861c8c3b484ed0bba182a311cf530c7a205442e86230dca1a747a5879b10ce183c3c5806d00e201d403785ab0f6a02447aa884d08e2169c2488bdd04ce10a4215815b005d3d5631186e50e6601c403a8f5e8fdb3dbc18446238fda188c2a4884c8c473d4c3f686230c4e219c03880731ed616ac3da85eb0b460b9c1348f548fdb01c403a8f67109a21047a287310ed21fb27b6c46f005d1fb67b3884d1ed621a46c987ed0bfe3db42f54f6f8bbe182a7b6c07100e60b9c17c8f549ed73d4c42e88670c7a2054308860f00e201d426b851b0e621cd439787250d3e1d047a585ab0f361ed404888411ed313b427581050846064c24981c10982157a7b3c4e11ea6183c7b2c4710a493d8e0ae87fe9e9f01c40398383071a3d3a7b0ce8f07c53d4e7a9885c9eaf04440bd4f5380e201d47ab8f530dca1ccc7b04f539eae3d4c298879a9ea73d5c03880751ea620547a586970e5a3d86296884d1ebf3d144204f5b872a0f8a7a9cf570bfa01c403a8f530c7214cc7ad86970e5a1464296884c9eb7184c038806f02f605e40e0840306a21f4c08888409eaf3d7c3ff8f5b0f3601c403986151eae1ed41c68dc30fa620541758f4b06c239a434b4f5f8c2a0e0c7ac4f5d84d2168a7adc61507223d663da8f578b56219a7aac3610ffd3d4e0388073072a0d7c1dc87fe9ea309a41ba4f4f8ffe1f4c7a6c2eb06c13d2e038806f1e93072c0bc4f478ed2182a1b1c2ef074a0d8a7a2c4d90a353a0e15e83711d053d0e2fe863a9e8301643838e5b1c5a3974006822c998b01d42518744992714b42954c6398c6067c6494c6398c6316c0d38cc498c706940d081a918c5324e0d181a119253cfe06a80c901a6301a79ec41108a23cca770c1b101ca3b8279dc0570eba37040934f3982ea02021d6c2a307be0eb279bc03901a6115c0324f3585460f7c33b86ed075900fe066803f0d613cce21a8ed99db20192798c54709c21492797c1b301f2058a796c5211b293cae2e7856f0b6939560d2831f024d158672a82a703de01540398035031603b432c865b0c8238e4738867d1c4e390c13185f9063a0c7c2b08e6b06ba046437184db0e953ca60b1816702021492363c27503da1b1a717ce2f04593c9e18f8e9b0d0e08aa1fdc3fd07f61852792c4d90a293c8e0f58eab1c5e08aa790c2f106213c7e02e81b901893c761f783d09e3709cc1724f1787ae0f641c28f169deb0a9c0f7807300b2397433b86b50d863bd2780c0c91e013c6631e86369e2f0be41bd4f15876e0312789c2b7037a3b8a6dac1bd1b6938ce0f682611c660812788c40d08653c3e37786ba9e1b074404186670d453c1e25f8f069e170a842b885d10b6936d61628db49e131c742664e6f9cde0742783c6331df519b613d866c9e0b0bac1ad4f0386360f42780c0331da53bfe18386cf0de60f8277ec3f30c293bee16285c69df305b40924ef782523a8c0a94ee59dca0f4277ac22b04c60c6c779c35707a13b9e25e82229dcb0b1431a4ec9897a0312363c29f0d8e0982763c633058a0f62761c6811c753b061ab83dd07a13ad60cb816f006a018a336c03d03da020433682608d7b01cc13a81ed0d793ace7188ed29d531be41f14ea5883617aa73cced31c6238ea72bc2c50c520f6272ac0d3053e00dc13a81ed04c2391e3608e419cda3b4a719c6af0d810d0639e855886770cec2f383408d7b0a7c35e46b180de1ac2714c0591c511dee02c8e468eef17cc73c477580ea3b0a321c05b0c851dce0cc8e408ed7126c719476385463a923b0c2ad1d911d762508e548eb70664773475980c23b923abc1991d691d560cc8ea88ea31264760474f80de3b1a3a6c2a71cad01a602a806880cb0154032415180e20542115c05904550216037808484c301cc130415380e2054a0aac07102a910de02d8436886b016c21a408180de0202230c07508c110ce02d84328877016c21d443980b610e2118c059046108be02c822e8253015c094412b80ae04aa096c0570259049e02b812688c701d4231408380de020a131c07304c5119603a84648e971dac3b046db8ed61b6a34cc7770d31158e3b185628c8f1d8c32347478ec61d32357c7630d5d19fe3b1867e8e8b1dcc75946418ee61902388c7730ea11bee3b987108df31bec37c46e78df61b9a36ac6fb0da91a7e37d869e89571d1c255473d8e8e1d12399c7470e651ca63a387288e1f1d1c387469d8e8e1a72386c75b0e19178e3bd85e28ddf1bbc3ac473b8dde1cf238fc6ef0e3d1c6639d87568d5b1cec3a746a78eaa1a9a322c7750c8919363ba86ac8bc71d742f145638e96158a255c7190955005e32680168c8f191c00b46458c8a005a320c641002d018e068805500c5389e02c8e269c7703c402b8e3a9ccb065c7324dd780f6375a145c07b05153a7e0728dae9b43017c6d0423d80be08f2138c07b04e1368e03d8da2888b0184222409380ee024a6cac0791b29059603c816482c7) (ReplayFast.packedGroup 6 0xd4076884f1a152116030805f00ba05144228c7b19b630c401a80ed109f3acc3ab4845828a1594030805d0042008c1a88c1f18d2327463a803509f613cc0f58eab0bd6196432d86610d1a19343658207060a2114647832906060d5c1b78e6518b92116030805d0ec60944641435180c20d444228273109e018432c865b0d0219340948003002203b41028c2c908b01844228659109f3aac7ca8c2c908b018402980230d0204a4096800b01da03c418f8745184631041538f5918690d460a280b900c2008401180a1034a067c0cc8cf719a632b468484fb09e63c8c2f5831b06de3e7c1a88302902f17bc30d47ef88e216823c6c31f055a392a327c4c709b601845c9878d098613240a1814515e62cd4030805d161e0664076805f16ae02f405d80b90e060abc15382ad05422e5c5b18b8116d618cc1f7855507ae143c1b88ef716491376048849289b7130c26484c7089a113c223886f0c1a1d9c3b2876f0e46365c36b873d108a13c4275855b020a17742f084dd09b613640e0884f208e1fbc3c6805f00ba014c58a8b050a9221cc30f861b03360ab42ba864f08751fbe3c681990e0604a4345870908760d541a788170fde08a4810504780ba051a822ce8d0c19410e1c283d6a083067c7e1503f817200840b2900b02d53fae7f5860c95972b2c5728ac702e22b8a565cacb159a05cc58c4acb82ea05bc565503d80de01d456b848116e940ee8198b72902f204c2638816a07301845b9844d16f540de0308afb089a2bca799c015000a3cca58bc06100ba2c5c2268b0e967b018459e844d1669409e1c29026a06b208c088879295e30184578844f08aa3112578c06115e6111c5785033889e11546ac50318cb21bfc219502f9d56196411487449dff0ba477f502d84621a1c09343418c3e0d043c0502b87c240a637c87829e9f0e447a750278a5e05740c650258d9e0c22811c21f0ad540861cf8322a03f02f405584d4a03b017c02e83bf0675392632f8705089e392280dc59f0b090eb60cd83aca03338c40965017854238a2321c6430459405607f80f50319404e157822ca02312f4222500f81c60fd40f3500d8bfe18da360c6470d820982290c52102d5402e1c28da4a013144c0aa500780e601c45b28371164d3ade0d482b11d6d401615382309e63069409344698a5a11a47984ef7833e03c40b78ef6a0073d84306484183062102800c37f0c293ffe2fd86349ffb17c43034ffb8c0a17aa7f0c5dd0bbe3f827fcc5ff077e3f527fbc1af1f410a2e2d3828b0b413fd623884909fe709942d14ff18a6e14527f7c3a107c5084e03b807b042538be71780649fb302dc054807d00ee3f627f6cc891616113c6464c278a62123a610cc27184205c45d74feb8ece1b3c6e34fe99cfa0c22740ce8106113f9e1d283d49fcb1d9c3678e849fc713642764fe189da3f7e1848fdd8daa1caa7eac63d0c713cf624f8f3c8427084c14c4ddd9faa32ea192c5f3064919566ee877e864b0c9430586550ee13f6e03e807b0b4d3f6626a848e9faf14dc28b4bdf82ea05bc5ef4fd5981605c46734fd39c62049a7e8c6cf050a0c327e7c1fd0bd53f3639787410ab53f2e039829f0ced3f2625f86330b8d3f1e02c81eb0c813f1625184110aea10ea7e1c0f10e053f0603a84a10e893efe15681a91cb93ef606680d715993eee0da837102c53ee62fa861c9f6f038c0d780c49f6b038c0d880c4850f0acc1438fb383ea09c23bcc7790ec93ec67d080c500f20dea7d7cf611b253b6676c84329f5b039406e8bb89f5712642278fa99db210e27d3c03301053e962c0823c9f47067c07881508e3b1c742674fa180f60af40624f9f81fe0dbc0b5854907a53e7607680f117453e6e07f816a9f33191432d4f978de60f8a7cac0351da51c0e02b87029f27067c0a88ea302513b16762825e9f2309dc7c7c1ef04bd3e36028802e9f17180c2f54f8985c20e2404582969f0f0a7c0f6827504c13e16253856f086939460428e5105a51ffe25a87fe983f307c27c8c1a9c970664725812c9f0306d41b882bd07a13d661b88dd69ea7376437a4657874a195a7a7c5310122064a434c4bf1b55219e39e878090bb0484189484d89c2149a420c0f302c5188e3118868902b108c275428b857e0a2a3ffc41d08891f4e048829a8f3714dc2ad462390ba3d6403a88670ece1cbc038862310823d14426852d0ede1cf439186e10d3201cc7a787d30f3602447c08f691ea61ffa3e9c07100de3d2c0bd881502221f4c10f8f8386a20c627c0c52d012205740c84f778a5a17bc23885251eee16827bfc21b06293df60998f7b8c0a14327bcc60506793dde2d685330c353dd617483a106493dce17883149ee30e1c18946238c4621727b5c6e31bb2371a7b3c60502660cf27afc2691b893d56299852690db0e541bb4623908204143a181050c4621047af8f55109a156429988670ece1a64370872309da17844364f638a5a3d92436c07100de01cc0bd83610f361ffc297886c9ebf3d54270884c97bb1d042ac486d82ba149a311c623108120b62c785668f1714dc28c4623898204147aa884d0c461d0439184f108463752311c1051eaa2134311886d0bde01c40378bdd0f161e6c7af84f1105a181c3b3869902f520b6229882c9ebf188c43685ef1c313d5603880751e8a380e26c8df99bf21cc23c5c1050f16))) (q (q (ReplayFast.packedGroup 6 0x18462881830896113c0a1901f188d0c862a0873b0d15060e0c181430641104e02f8b5b01b22caa1a8c7010e261182190c32106a22bb4252818300be017420984510996407c60e8c33034e192c5dc8481189e094461d807500a63b52325d01f183e0324019805f1866014c6568c2e899702f40558c42882702f40558c5286430d4457684a50306113c2268afb15de2bcc2b28ae70826017457081a700a6132c32580db0641192e32584d08997132c5744af380de01d4563848115e92ba602f8ae903d6104c02e8ae1034e014c33c873b0a8638a430b80bd017615b42d785c715f92bbe2ab8c3695db060c1a88061203e2bb4625806115e611646268c3100ba306c0d3849b01aa014c5778e5d1cda15947558c2c9863017c0308c310542094461c4aef80c201bc03a8bb509023122576c1430305212e05c802102d60e140b2470f8e1e116a18ec72b0daa0c320c1d01f06a2017c02e805315de12940c18c3f16ee32346948451034e35bc2b281411a3a33bc01b80d11da6196437f8681025a1d5c0058013205e10ea0c1c35115de212c227844d15da050459780d90aae0504597805d1616069c81e805f16a212940298c3d0c2a060c58f878d10c203c418e812907aa1a2c39d8542987b0174585805f16a2014c430831d0f1a2df41ea8b6f0c522192577c35100c230f46b0814119d6155c0308b7315de33aa425c35100c2183c242852d08fe40fc7e18f9f187a35846af8cbf0a260504425855719d53f0e307852d207e11fc2428b7715da2dd458f85130282212c2ab8b2e9f3f006429884850c260d44299806100ba00842278451187e35bc092856506223e562f485e70a19194e32984ea9df3072c2af4ed581a60a84725c7450e06196476a4e4383de38a26b6c2a71c8534f612d8d8e8ef31de47454d098706058a681c27f1c4932b615081eb04fe1ac404284310cd21ad41164b4d80be0a8414f8b4c993b17cc62ace671bcd2be60ae82f906ed2bbe00c80d100c2017c02e8021089e11646448d651a4e06642b28d1b006e07ac755865b0cbe1934353820703a20c1477c483b9cfa371a327ccef089e33aa20acd01089e340a1a8c64f10c21054577885b0b2a17c430387670e460d44225883a86a30d440a1864f10c22bbc42d85950be2181c3b38723082a407c5bb8447107713c441d4aef86a2193c20a859d15f221840a18aef16f52be605e80ab089e11442ce814309aa35ba20acaf906a2105405e80ab00c2050c8198c5189aa2c5261ac3910f652be61a8806102862dca577c59710bd10563278351082a1e24030805f00ba014c0a1814116e6349c6448ceb01aa11640cc8d650aca346c75586590b3a1a0442f885b025a1314817441586a2407c20a4aeb8ece1b3c6f3441580c2050c6b043518c9e1054030901f189630f40308af308b2313406a8af100ba306c02f8c310aca0d44572c4c510bd2b8e3b3872309e1105605e80ab082a113c2288c43082a113c80f8c51089e30fc617835504a230d461d45e39c621d5a20ac0bd0156105481b8c52882b193c57c88610f12017c574805d15c22bb405d80b900a6163c209901f15ee12640a284f309f62b942f5819901b21e347258fc3063a2bbc18d8ae315fa18cc1b783da8827017c57482a106430944575431d8aea0abc72e8e5b0876004c20a84131c8a0c8418e86070bc61d9261bc14515c9193e05e80ab02fe193c61b8c5389aa2bda224c449171930de32780bd0156135461b470f8e1e1dba61bc17f02862dda5edc2ad1d95193e5ed81430c9d2f6e0bf80bd01562f6c61b8451188713546294c418d9e0c3261bc17f017a02ac0308c3697b705fc05e80ab00c22f6c61bc4d518952f6e327817f17b530be1278c2e986b017c61982a101a607ac02e8c1d0172051461581990eaa3aac765831b0cb2310c71c8ec7045a15d462a4c1f84a230ea5edc44b203e311c02f8c3300ba307401181450aca30ac61780d1033200dc75581eb0cb2196c340864d04a204b43ab820518760c7c078827304ea310c6128f59186d2e5e0198e3e8c9f05fc05e80ab0c9e135461f464f8282193a5c9cb9308ae112c6b24b939ab211446ae4b159ac221ce2258d5a8c9f05fc02f805d0042008c327844b08a2407c6b68d29191a33bc6ad8d6f09f613cc06881990aca34742f580371d5607ac32c865b0d0219343ab812d040e03c418d831f060a3304181836f1aa92106007843a8c9f018480f8d60830702e40108019030621041c0812482ff018402f805d0042008c26484db0c9e2dcc6938c891ac611648198d6502fe30f40a084fb09e633ac2b281990bd6346c01b8eab03d6196432d86810c9a1d5c096820701e20c6c18f8305197e0c0c1b78d5082ff193c03084db16e640cc02e8c8900be349c26184c9098e02e408280ed10e6196432d86610d02199c3658e551aa22c546078b93028e403c0bf8cbf033e04a25c9c05d00c23224082805f1a4e02ac02980191a8e0a841698273012612046af80750e8a067c0a3817f197d2c560308b73006a02e401180830e9e05b40ba817304e633ac65f8f59201e34f413b8d4690e701847ca8b728e2b390438a486f90de32b40b98be890df05d40b78bda908b1a04093464f8c9e136c26184c9098e050c422845500c201745788c95028a00d4076884f1a01211622c806100ba211464f8c4d028a) (ReplayFast.packedGroup 6 0x544675829119c60d9c030842504a2342a1b3c061006a2fa4064836709a219a404144d180c22fa40648b2486cf01845f480c900ba31a402f8cdb006a05b4437836719ee130e0d28bda86cf008405c816306ae01847dd8ce106ce09ec1258cd286cf017c0308cdb03de0a9c0648e4704bd0a460a1806100ba054463480ed00be336c67584c5017200840c582a10cb239c43408e5519ee0a440b6836717d221bc7dd816319c20d5c7c84367828613140a8806119d60a440b6805f19b6062c32d864d006a02ac00c809306ce342c212c45908ae341c2438d0086cf017c0308cdb06ce093c669436784e607ac102429180c2017463480ed020a017c66d818b0cb21a0472a8cf70cb6193433e866701a600d408b82911a0e0d9c6808457084a342c0418be9049e334c7e3807508fa34121b3c061090e020c5f4429180be018466d80d3017602ac00c80230982115422c84151a16159466981eb010608145f4827304ea122c0498ce104e23d641c2818c82a3050c262803500c2017c02e80d1203e054414883670146066463d8c9b1906115422c8afd0316325464f865b0cbe198c32686a70e3e075c02e806100be31ec2b28c7503d61344167820486cf13140a1806100be01741b38d351936353407685e303150d9e262814301a200d457e8ae68523054426280d1028600d4030805d05222bf426183671911130e1488afd098a11640a8814301a200d41b3806100ba094464f4291a03e13140a1805d00c2326c0e1c0ed01a200d44274151a03e13140a180d1017202ac030805f00ba008400c816d02ea05bc0a88d351936305c66581990126058c139835703860a441448d1f1a823aac0f582a71d89070e01080b902c60d5c02e80611936017c69a8d4d16c6062c76586591af239c47dd8f8f1a8105460a1817502da131406880610156017c02e80530032115422c87cf02a2322463d8bcf192a327c049848104e6094464c8c8316c601d424b818b0cb219843a286cb03860b420a8c02102da02e40a184c508aa11643e7816302ea054403080ab00be00642618d2717fa34bc69b809304a212046918d3300ea125c2b08afb06e2344c69582a30ee51586128824f0525130e0cc814302da0084262845508b21f3c0b7817501a201842618c0f183209446028b631d96304c7dd85611801130e05c802102ca13140a181050156017400c809309860a44144814708b211540308ae516d6120412887fd1a42350c03a87b296d7116422a806104a23622572c0610936125c3fe84810a46361a3fec06104a2362a261c4c316c602e4010816508aa018424085231b0e155c24d87890ff9130e5b180b9004206640b180d100c22dac3fe84c315c92dae03980751a7e0dc47658d7696c7018401082a1055a0a9c6a58fbb1a751ff60cc80d1006a014c71f47cf82de0344030805f00ba014c4378cb7197e31746638ccd03321204664825100ea125c65c818b054238f23d9c2a70ee50d9e0cc8ae682a3407c262814301a200d405d80b900c2017c5b4836702a201fc0ba87b316662bf469a8ccb06aa0d3c7698e790cb20c7c3468d791de63e8a3bbcafd0f31054680f8b6906ce13140a180d1006a02ec05c806100be01740298ed30cb2197c340868d0d4e2d8c0a88d351936332c3ad816f1f463ad474d831b06ae0f741e88d7882a313140a180d1006a3b4c32c868d00c2017422c8afd06aa0d4c1a788130f9e1fac43082e90eee3174192819701de05bc1cb81508eef034401a8ed30cb21a04055806100be0064076819915ce05b40b78093196e0e0c72a87770ff92d8e80f8b6906ce13140a180d100c21ecc4378c1703322bf40e84367898a0344030805f030a1ecc0cc8b63182e2ff422c8c1904a230143aa831b06aa0d9c1508ecb18250d9e05d80b906ce0f425b4c143020a411a5b1c14302ea06143d98199098a034401a80b900c2017c0108b3315fa34d45b1816306d60d9c6a08d79054e3b2a5b1c05f00c234d40cc80d1017602e4011838507220e2c1388d41054e3b2c35c8f031af12cce0cc80d115cd1ece0a1806100ba322464d8bcf15fa1eca0c2c0b90156008400c81851a12024a3d9c0bb00c2017401181750f320e141c882710f66320413b827b1906092c63a4b25806a390256dce9d03151316030805d161e050c5b98145166a066407681290d0a1a9480f8b9101b22bf40e8816d02ea131456d4afd8aae05fa262c0d900c20174587819901da04a434486cb1b7e017c5ab80ab00a600640498273164a2d8c57e8289098e13145b58789054219d2592c0d900c20174587819901da04a434286a50d06397c02f8b570172008403982a703de1c0c12f84c306ae07440b1816f16492bf60558019012609cc02f806116ae0a245b582a101ae0b4a265c17509952bee0558019051a024a57bc07303de191257ac03b0997032c041418382ea3c320a1c0bd01561354265818300c2050c5b98b71088e2dda0a1c1830996050a579c06116662ce42238b34889301842248b8b1722114c5ca444988922e3c2238b9c95e3111c5ad4ad995ba111c56c4aef96d2111c5b64aed80ba2c342a0c4471625112622684488287050c5788af68997407c2a08455099601846b0814318952ba618f875495cf39bc7694ae18cb23b4a325c27f010915060308183099635640a18c448997113c0c180bd0156)) (q (ReplayFast.packedGroup 6 0x2bb2040c17f028a017400b8151028602045808b0d030a2c4c243847915922c4401d849f0822132c33286fb08c1061600b805d00be2c140bf81510286126458b8afd01b2093c581804103d6094458482a1051e2b240c2818715fe0e440b78798851f2bf40a1817504fe30d43bb4081828a017401a844f08a2407c652824f18ee31b40688eab0cb2196c33384131c72017402f8c7d03d60a84116842f01022f440c28c6100e203bc7e3408182ea0202102c6690d5e08120c3c28f015601740298019030a024c57f8481030e03bc5888b010822065c71b428f81760174011807300de01c45838ac915fe0a3c1b5827088270944642429180ba2bb4225844f192d089e26c84ea83ab1c8c3a0855e838713443b7416589ae13aa00bc151028605fc0e181650522113424c84c1028a017c00b841316562d645ae8afd00ea07541288b4e83ab017c0a28b2b033203b401081290e061a141518b4d0d4a2d4c0e8816d02de3eec58e401782a2050c0bf81c3044e0594148844d093205140768053002e066406c8afd02521e2443086850f1a1c0c35282a103aa1126328860c802f12640768053166e2cf403a84110aca2ca402081eb002e1c5c2304291a03e0514076805f17322d6c59c849f082206641488b6d02521a2c384843b0ae609445ce42919732127c03a805f16b603b4329418384a20a420b2c22708f2070c0bf8145028603b424081650c8a060c59c81990891060e0a1803b038605fc0a280cf04a22cf40cc8afd030519160e1817f02a22b74226825115bd0596113848108f2070c0bf814502ca01bc56e8acd15fa1e220b2c227090211fc23c81c302fe05140a88143020a02e4010864716722cb45668499167a036c32281a7033e2cec58c85231096064c0b246458076017c59582a100a61ac413f86448c8f089c24084790386050c076815100be191c56e8ad115aa1264329c2a10ac1193629181648c8f06640a180ed089305d457a8667089119161278b288ac3066406b8702844f407c11344498d0604a2113c15103861914577817f028a2bcc06b8199028603b4113844915fa191c0ea44498ac20a840a28af301ae066407680b90042112472a831f0d121a1437686a5075a073c1ab816d02de058c5934449971a010c2068449028a2bcc2b08b8306aa066407680530f0a191c0e787cf0c9a2d9457b8670844f070c322815115de11240bf814515e60f741ef8227093219345c14227838619140a88aef02fe051457983df044e2b642b082a101ae06640a180b90156014c01080190ca6111c57e8b7f0fd607440b6816f01262c8c13981631f760d5c5b081ef04be1b0c7e547eb833203b432347b386363e02329c14515e60f7c2b082a101ae06645c187b30ca51f3e010816d02de3eec59347b387ba02ec05c9007069e0f42329c0ed0e05089e0a881c30ac21914577817f028a2bcc06b81990892050c076805302ea191c0e881cf15fa0f741ef8b8d17061034113864d817602e425384a5173e2e6c7e48ec70aee0ca427985ea8c8f1a9434281288c8b070c0bf901f04a211222b0c05f15e22d520e1d01f02a2050c0bf814503861582318c5e31d551586225844f08a200d4076806100be105466e8d0f0c622fb4127856119a918c6318824f19a918c602f8cdd006a014c0f5848104a23434672807508223e640c5456183d601bc0648eab0cb21a0471c8fc7025210bc050822c89b7183426c865289a31cf42af43fb8bca17a41a1417f82a2050c02e817f161603b480f8b77088e126481c8b7109b6069c2b08b6709a2191c0bf814300ba2c2c076901f16ee054424c844716e2136c0d3856116ce18c4341866716d240e402f8b51017602ac0298565168a07ac322841116ea11fc24083fb15ae033c78d80848c8f05fc0a8901f16ee111c81e8b708ac30174585805f16a20a8406d903d0e05136e0bf8151203e2ddc226805f16a2018402e8b7909b6218432387eb06760e542b0464790c22de402e8b0b00be2d44030831f0ac22dba318c17f02a2407c5bb844d0286017458580ed00be2d440308e5516de0fd45bc84db10c215863bc88650c6618c45be85750b1a216a268c041049a2d12113c03b00de03b40cc84cb019619a433286850c8e1d14113812682ff05fc06980c902a2113c22584d11a9235142438c0289a302f405584d500c205442278b1502fe0324608848b01a2193c05d80ab07f60b940488db282ff050c01a8ed302a2114422780610cb21bec0bf8b931ade11e46b584c5893e0d9e208846082ff1964340865b02a2113c0a1805f00ba0d9c5b4901f191a34a40768e551aaa13140a18151089e199c01a80b9004211fc2408c11010605b40b98db319820fe40bf44c582860544227805d191a03b402f8d290cb200d46b4807508223f1c2b28d1c87eb069c094436782a2112c227901f1ab5054605e80ab00c213141b3815120660fd20a8c4c500c20d9c05e80ab02a2359422c83f589aa35820bfd00102c505461b3814300ba018464480ed02a2358c0d38129098a0d9c030901f1ac203546df865f1d56159468d415186ce01840a8805d1912407c6b0858f00be349c299817f10c213441fa8395063e0cec3f543f580c2351c0e08d5107ea204c1f28e8f0c1913461b3805f059210962b28252810309fc0404367828a0542148c24b0ad10546262814300c2) (ReplayFast.packedGroup 6 0x3cce2ee84ea9e5b284c1d289d89e57181427282fd0bd507660c9819103b205aa709c6051c25309e0488c269e4f04cc19d4f1b82420c6257ec39d15fa0d7a3f5c05b0fd53c6650783a513a53c561d0839d139d30ce07a80f70bd5077e0ef8c329e1b14c42484ecb9d0a0e746164ec99fca3a2a763c39d16753b1627485269d7b09a475ac3910122085c14c4c978c5e17aa64ac3b51e292c3664b8b0d089e3252756c5ef0be62822754c0170f553a8e0ae852a9d4302bc05683d89d3708041294e9584660cfa746c4211a6d3a1e5028606842308441884e6f87420f82735d0290c3939261c283cd02ae0dda276c72109d921b63b387650e5e365c43685168e970ba42fb874a9be314dc6ac8df11be5391e2a886349b9f373c3664187811a061a720c149031938467a983089c0b01847644d9b9b36182a6ffc4e318c12f765ee85149ba3138c2f54dcf8e5a145a6e4cdef044d36ce299850c9b4705147564d8b869a3d9a6c4c5171b0f14cc31c4d778bfa348a564c5151592146a6b5c53717ba3fc26b4c3550179358e2f98e19044d357e6e8860a9ab313647eb4d4d885215aa6a5c5f30be227aa571ca0515c6181a6a4c1e107fd2cde298808d166d351e2fb861c9a8b2aa426c8a969a8734dc1ba4cc781ca331a502c5ef0be617c45024d41841a15aa564c14915911cfe2ac873f0a31264e4c98597136526f674589bc9a7f0ddc1bc807b1a6d2b262998ac89a7701e403d83789a6f0bfc180802e9a6701e403b819095932b246914d2b8772100a691c63d077218e2690c2ff0bd5347e301823b0b3a161a689c2e7060d342e815861c9a1330d41d0902a9a0b052428d4d0185f20f241bb4ce585f20f241ba4ce38de60f9a670cc530619336e02380df01252dae0e58b6a99ab3a343054cd3841a15a2666c6010bd521b6704814910d91946328860899970be41be4cc987423bfa64fc2c9193d331e2988e108da3072c3684cb981ba024a65bcfdf09e132b60e08f5a994b17c44b54ca3840215a2650c5eb0846059263bcc771b25327e0e083e699330ba4183441f883e17aa642c1111809320e1648292980b3f8460246d187421b42564c5e71591320603f829a98fb3aa43c14c7b842e0a4a425c84b0c7120a600b882898ef0ba47434c75811e0a5a630c5fd0bd52e565ca860a98bb17341f04c539c0a1832628c0c107b1313e2ad8dcf0c0d313637185ef1e8d312e0e584c70abd31261cb8fae988f005c4194809802e2022622c1cb18870e847d74c4182963d325eec72f17b930fe0a48f4c986330c430649bd9ffa26f261ec39101222c4261dc4e3005d30e6750860a986f17841834c358bee0e8430e4c3383b20312618c5310ece1dbc391873d1ed130be31e8634985b37a47824c1f873a3a2c6ef8f04983b371c7028e8a969b16445cc8b4d0efd306e2118b2c983316447fe4c179bd61872609c5af0b220f52602c60b15f71d9c367872315f5300e10084230ad5300607284d497fb16742c24bd184022e7e743860c8da31b446f34b9d8b3a159a5cdc1cb02f92c4616e8b10973317d42d7861a972b31043b34b9389b23fc25c6c11117192e460178301171f13942f54b8d8396379c5c5cf5307cd2db606d8ebc96d70f9c74786088e7f1cb439f4b699bb21cc25b3ce1909e12d96170829a96c7157c6e7860c96c33d346f48e8496bb157c2ec83e696b316742b44aeb95d6364a5a7c42b044215aa5a6c7691d152cf647e8111153d2cee2d78fb8966f10ac2494b2d842e15aa592c34d06752c8e1ce8e6a962f005c3e24b15842e15a2588c21705350c76088831c9613005c3c9431d863a13c2583c01710452c160e581769603072c5314aff85be0a6a57ece950c392bee6ff84ec8caf17dc32b4af781aa392257ac0591f7d2bce06a8faa95e3069c79d4aef894e3caa576c2ad1e4d192e01e864a95cf068c8044ae58a5a3fd256fc2b71f6d2b760788f92807700ec79c476b81b21daa3b1c0d70ec51d7602d875c90b714bc42d4185836e0612326c1b70c9921761c7885c899700ec26544dd8a62137256dc0d31f792b661618fa495a30e846f94acd837a3b1a3adc0570eb51d3e064874e95930dfc6e447fd8c7a1ff2244c1b70911084e1c6821290cb06dc79648618576368a42fc5750c85216e0ae8528909f01c40398f4c9097179c1ba4813877218da3fec3bf20191fae3398001001e3b623e7c5fd1e311e66301858a8f1b034c32147898bd20cfa3c2ce3100c91dde13a8ef08c873ccc3214653897e06f431985548c8f07bc80246458a922132290c04d02491226080852088271a1c096429183d60ab4115428f87b60f641bf837a831715e48084185896e148c2aa417f88de16820a8c1f30479050e1348292817b07841c5863d0805020675181548097012c04940538aea404a00bc05d002e05fc0a88053010205145804081817a02ac26a844f00ba051463640538102017400b817f02a2050c02f8185006a113c2288053203e31f46528bd104a2132c56d8c8480a7014c24584890521014e05e80ab09aa0344228844f00ba02f405c805f00a60a4463e8ca50902094430a8ca1190a01d424f84110542062c32c86fb0e8a11940cd819d0a1e3244651862b0aa9061e2988192830b005c02e817f203e2c4c58b8afd04a22c242ec885e8103005c0a880bd01560204211844b09aa)))) (q (q (ReplayFast.packedGroup 6 0xa9406d844f10be2ea486790d184822eba867cbad219e2ef422782a501b62e9c01b80650cb22bbe3888aeea19f0a9406d844f10be2ea4866c249175d432e09f8baea1933f6c2e785d117722eb415b8758a18f15d420684a708753dae7b5905e86cb0d941c88dd6a18b15dc2f54c218722021c0c94205840a30827cfc4ff09ea17aa284c5050a123872508cf151f3d275e4eb83a51421371606881ce98e70e0c6e24bcb98e609ec13a8bca98e72f1413b8c72a187126c7e850c1949e231c088898ca17f14c424650bd809e049285dc2af00cd42e66df812895db07ac5764dc59b8a06d41ba4df989b237e428a49cb873a0e844e54fbf8aaa3efc06250b781fe058a7c8c3a11f2142d64f88a29072e2942859c1cb1c1942c610d8b5886fb01f403d807906f20df430985e90a55377e6c98ddf1b1d3fbe7f78ad09f7f02dc059807d00f23efa708c07700f6184414c4de39bc6146a2d4c07d00f616a2611c2eb1c212b561ac83e095a701ec03c82f91b8921be4378c22959f2b4c8588acf04ea2b52858c27704f62d0a665c07b00f20f2466550af8d2a1c5c2324ed786fe0de25afc75d1dae2b9a569cad3168209fc5af50ad805a00ac18150ab8056139c69fcc93210214920b0c02f02c234fa854c3730bd539ae1ce8e6b1f31429e1ce90651f31429627e8146a1470b142d150a189723bea74ece9d0e9d427e2998f62a13b11ac2d0509b89321faa733c5f31cce32620a1c14311e929a65348111119d426606a90529ec317cc7b040a781b6029a84bc5bb0b45320e1cb8d8f07c2096c641509581a63aaa849c5bb0ff940e681c802ea09312fc824485b88e2216a7e4c5fd0aa618e2385c1b71f91161e2fd85bb0b0d116e22d870b044d386e31c85331c350bb61768308a1230a7c33a42d185a23aaa40bc537102d42361d282ef06b51936134837906ea03fc32685a6840b4244102908ca12305d4846422f855a08ba42fc4a710bd423e0cd80d90cf13a266c783971d11095611d8254a05318f481f86389fdf40a47f74c2398462ed2614c58b0b8d308e6148171184542365f2816f17b108160b98ca8819700f413f82050195422e0788128a1130e2c0c750879f9e09c2599c03316653ac67e78dd685a33ac41684c5b8336316a842c411093e10d2841c2ef06b942060db8162814f0a9405346bd975a2e9c35e8baaa0ff00b401583031d493b3e0cc8ecf024d41f6693831f1aa13a367468374802b003c00a8e289fcf16ac2da48f1895212742ac432780ae016419348c5840231da189c2f7005e0474189488187020c5a387c4410b15101e2d785911fcd0d1626a846b09210a4e387860682870a4c47888c5116e0d142d5888105ba050a1a2c21721010a4e84188f320fa1d9c367829307aa0d1420388f0868b080410d907e8527231483e87670d9e0e94452834511223a1410088f1080e0a4c2d583891101101e2d78b5911dd0a4e462907d0ece1b3c1d288a5068a2244742820111e20bac479834b072a1d946cb87230dc2205c29985ab11020b7458884070526096c1b081490ad6108c24088db0a52089c4724345870e086c1a2508391e623c42cb88cea0fb23c483e90818b56220283fce85112141f610b88f31d163c862c785689a930d346a44345868a3c8283dc0511f551e36150878c8cab17dc32a8df29c9b06ac03c80e51c9938d60d78e349c43015471050798afa088a83bc49f082210ca1fcc0f90c990fb61fc83ed0c2941d60d38126a0cb41943794e9b85923a6a6c3cd870ab51c2e391870aa0e70e546c3507181a60192837c39907c141b6153827d1c65376e6f38ddb02ed41ae37086f31f3141a61cb905ea0cf036c1f350658dc2417a831c471192534ae1aa8d2aa0c304446f3505f85d60d7282ec1491cf5416e08884f0a0af17f4030805d09c2415a82cc5330ef1415e2a4850c9ea30bbc1cb83229e370e0c7a84b1187122c42695c63d1a553c360488f0c9d470e3c78d464b8a5e3a8a0a1c3830285032e066864a8077032c01d415b8a5e056a79ac19b1e6941560cc8fa4a0a7115401c8064a0a31adc32f8ed3000a08b257bcaf7089e36fc3ab801300063b627e8c07120812e2e5c58dc699c70a0c7e88ce285b30b8416c80c48b8b17ec2e28636a09f080412d8294a09b04446e3504b9bb6371a7b0cf610c11412615c8fb4a07f0f0c1e080c49a570dfc6954e119c223e6281ec5371be52d960438b648b1b168c430858ca073140c79c50378bca179c08150079a6e00bc08d815909ca401a817c20d04660bec0ff502b846607fa810c33f067a08dc1eb501f8afe17aa809c20f0ad13e7e7cf8a64a01f00bc0ac8d3ea013138c2105007825e040a6e8c6051ba140164cf8227134d21b629b886c9ff70e7460b8e849feb09d41f04fdf8bbe187a7ebc2751e092e3e3008b8e9f5701f47d54fc9837a0dda7e3c39d06b93b162818fc282b7056c7624fc389c23fea7dfceed0a513ef615982b90b453ee602885669f6f06d40b54fab883200ba7d2c0ed02513a362f48e8c9eeb17dc7ba4f9f94760e5c5054f99873a0f8a7c9c2f11ff5193e3278b2e9e5b180c28185ea9e2b3c547964f91873a27127c7c33f1ed303f42f54f47889a11645b94f398c0a2e3a17bc2f505ee00ba281c2fb1e7113de28184f70bd53cee09781469e730bf40174d9b8bde366a76ac0591da9) (q (ReplayFast.packedGroup 6 0x2c3a282ad05463bc45d4471b8ada16043a88bb48d7b00dc21ac23f174d104e24e82b11cb908be2538575086906ce15c8e74835b0c7c209822e82a338b43234067958e019c75d8bb90d9206b45da81511752030422a845917662ef411184f90ada15e42808bbb177e2e8486f82af04623f445d881b51745019e75d8bb90d92019c24d8bbb0d7a2b1a033cac71d762ee436481511752019c038800100162e8c0d981b517422ec43c28e5480cf1c6c5d28ebb17721b240338bbd0d7a2eec75786630e3e06e62ea876a80cf1c6c5d28ebb17721b240d68bb502a22ea40608761177e15e41118bb300ce0ab45d881bd1776414c2ab8f0880cf3aec5dc86c9037205445d4819500cd1d8675d8bb90d9206e40a88ba9032a42ea38dcebb17721b240dc8151175206540d581af158e2e8c5d88071055a019a364c0d5158d06e6563856d035a2ed40ca80c10d9211143ff8417176e2ecc03a81b88d9305445d482ad04522ec484a86c8899b01cc03a832f175506e601c8e20835b3aec5dc8761174206b45d280d9093206cc5d18071032a05445d4805903722ec415687450e3606ec5dd8557158e113c26647619d762ee43b08ba50932036457b8ac68ec33aec5dc849902a22ea40d581af158e2e8c5d880d50ec1437e25290df1769443e6df8756a21b00e471f50df895212845df8bb7083a062a84ace311d5d1af60a88ba9032a06ec0de8ba117b62ec2197c59f176d06c63ff8bb682a33bc40a880d381a62b1a0a8c32f032a2ebc1248241158e2ef45d3805502a206c43308bbb0d9642545d882a31f822edc35e8ba1035a2e941ef877705562eac2cf8bbe8d7b2ebc84a8249177a06c45dd832f0d021af45d281ab1f3a0fd284ac32f0d0206540dc81b517423e74094432f8cb2054456342ab854a44320a8c151177a091c1218bad212a2e9a0a8cef1065e02fc0698eaf1d5611445d38bb502a216045df850105562e82197d0d1174e3bc456380370636034c76986590d021b245d78249065e2ef45d08e790d7a437c5d146c9837206d43648ba09fef43745d841b1837606f40d88ba10d7a2e92774c4a7095244045da42ab9dd206bc1558ba49dd33fdc0388ba303563ba45d24ff7958e2ec41588ee9174a06ac0d88ba3177612a48878037174e08fc7fb80d31759443e0d88bbb09520ac402b81951c7e034c778d11117593ba635e8e53a19a2ef2155c1bd177612a40da8ba3158e03441558fd08d7b444435e46c99c762e8a35ec6c9177e2b1c0688bb1032a030405f8bad05460f7c79e831b1dd2394c30b86ed0d960eb4778835704e621842e38bab0b020d645da86bd1746443c0db8bba9e7b2b1c5d883df054603448688ba7006e0b4413a8bab1b4236345da856d0b3e3cf45db46c9958e03445d89111175a17443b186c921a239b4889ceab174d44461228bae9dd303441ef8ee9075d443e068819508a212943f582a3047e2eb2886c5d105a93fde0388195221a3a9a155c0c1015a02e415582b1054a2eac5d88bad1fee06e4122814695c338a42ccc745000a2b82269c2af092a12ec25784b50b722eec5dc8bb708b20354787853d09a507ee1558bbf053e2eb42cc81fa9db311440528097053a1044887856d02a22e9c01b8ed8a21f025c79e910d806e43ea885c2a305622eb45df80e709663b32884c2471759441e1288baea20b115c881c445082e2eca30ccbbf0ba6127406d856d053a14045d08057034a08c45d482bb17563f2c38c85b90c32440627c8bba8463069402b831f205a397472286b5002208c2816c00b001a40b287fc2c121ae2ea280bc07303de405a791c29d056a0adc5d48bb103de0c7c11886871c752db62e98b6c95e72e8419a8bb08b332b1c2c08bb50af62ef4063803708a2019432c8e710b323e1c5d6459981ce2ee401b856d0b322bcc5da459981ce2ee401b857d177a1164871856d0cb2198471c86ad0a122ea42c0857d177e2ef422c85cf0b3114260f682a7045907ee563803701c62e940738bb9018e02bc0cc8f23175207ec284910083f7031c56380e71772038c5d28f231752066401b80af21fe2ed40fd9101847a0c6c80c8ed2a1ff038c5d28ac701ce2ee40638af683f7031c56380e71772038c5d28f23175207ec7cf45098932126c5da850917753c8e0398199054e3c8c3b98bdb0636126c24e8baf17622eec5df8ec187de2b3212fc29f04ea0b44760825ea1db43b45634f39858200a407f85eb1e72180411e50fd866e17aa78ecf1d175d43ee5d78241174d1c1e38287071b7e38b409490f9802208b287bc56d0b8d43d61ab816d02c543ce03982a91cb904ee09d8bae9d730a841538bad1d722eaa7c6cea51f1943c65d7832f174143be19a8ba8a1db43845d680db006e019432c86ff219e2efc25c9077176d43ae09e8ba0a1d309d45d550e79f5a2b1c870803721c54396008822aa1c7035403250e1889e2b1a86fc1ab174943761968bae9c8701cc72150db97563e045d150d9833a06645dd84fd1741435e56390d581b60abc227885e8e9b09d43a650d388f22eca717c001001a38ba787c075092e019a1fcceaf158d03e60ca8f07176206840d28ba31742148c1fc80f902d6402c313818495df432c5d047479e1e08b2169c5d3054a036c57782d30ade12643a387531fcd1d1e2e9856f089a1d1c2cc4aef854a2bbc36250cf975a) (ReplayFast.packedGroup 6 0x155c23d8bb8865f432c5d08067029240dc0298bbf175a12b4285831b02062ea418f8bb10b322eec069819f053a01c402b85850cf21cec338868f01d6127430b85450a260cba24ec06707b6167c1ab849c8b330094010802b003600a43198b9107b516168658ba102062ea4285831f17620c6c5d684ad00a62efc0a48129176a00ac00d8021004a019c252849f17762edc319859f051f0f6c69b828e8a172eb42568103175204a45da90cb1742008401280670a16125424c80c51f5a2b1c3aa8ba48a172eb4069858489a73c1c5dd44ad81a6014c5df81031752432c5d0819f02522ed414e80eb00ce0b1415f8bb117560c7c1ac86910b0a0554252850f1776170c739405382062ea48658ba1033e04a45da829d0aea129c02984ad175a034c285831f1d722ec2256c05302522ed40818ba90aea432c5d082b31e462eaa029c129176a040c5d4857521962e840758021004a019c2698053018e1b240698239018a2ee45d6831f096212b45d88baf17762edc1f78ef316bd014e0948bb5094e040c5d490cb1742067c0388057053a19dc71680530b322b1a285c129176a129c8658ba1033e0a740388103175215d43bd44d382522ed42538103175215d48658ba1033e01c414e831b0ef608e60948bb521962e840758021004a019c06386c9018a2ee425884ad17762bc45db410382522ed48658ba101d60084012802900ce08e408180c70d92034c5dc8bad056a3b340d98ee3047a12b45df8bbb0636091c5db8bbd0ade2bc2081c1490472040c8658ba1033e01c40948bb5053a134c5df8baf04922ef4563856f0c91134e03890cb1742067c14e8057029208e408186751b7e03ac01482c3047a0c6c093410382522ed48658029094e2efc161823d05fa040a11cc149219604a426990cd0471134e0a484d3058216d48658ba1033e04a45da80eb0af62ef473a850a8b6b04a486580d30a122eb4123823889a7134c7294585a1962e84038819f01d60a7472244d3829204a45da90cb1742008401280670b1e08e4161850909a6125424c80c517723eb428580e7174a19645d686811c760c6c79e44d3a19604a40a4858f04720b0c284856d21962e840cf807102522ed414e8649158d08e681b85848253432c5d08057053a37046eb856d02523b3c5d485810afa2efc5de84d3174601c40cf82390cee1b2c38c85b5176244445d685d105560e842dc45b5a1962e8402b81291bae3b3c5d484d31746067c14e8071047219dc38c857d177a16045df856d00ce43242da42399bae3b3c5d482390042009403380c70d9203142578bb889a703fc08084d29d9f432c5d08ecf034e4402767c02b004a008400d90cb1742370418f8bb1053a375c2b681291d720c6c0338baf1d9e2eb41f783d11a6e1d645dc86c91c862eac7c0810389ca040a767d0cb17422b1c6eb856d053a03ac06990b920a13ae615b82bd175a2eac0698e4282532b1c04c80a31bae15b48658ba1053a03ac0948dbf20a22ea42c08ee9177d39d632c8681025138d68658ba1004200940338e349baf00ac6eb84449c6b3c4c0738bb11d9a0c7c5d44e2986e22eaa70ec29d1b1a2eac0398e209baf432c5d0829d01d6125425d84b5095e2eec5db8bb9034e01d436487029b83370425d8bbb21962e8424a81a7095e2ee436480eb053a12d45db80751c8937065638dc1175a00ac272844521962e8407584f91776069c0938dbf01a615b48658ba1053a41445d484d30b0203fc5df8ba309523f426e0cdc117720084012806701ce06cc33785a29b834404364802b088a15b427290cb17420a7407581a709363914038902d17462ea407f84d28d0f41e45de46478d0e191a573d11117512b7e25d84b51776144c5db46918d221ad40f78ad9863e08aa3c2d0e110be2b1a2c1c62d0bd51426010802500ce031c36480c509662ee2283c13d1749134e2c185ea85c3090c5d3429d80520a7417084d3177e142411e8507174203ec07e901e8a0f02840758129053a134c5df802905c2142411e857b177a141c5da80971b7e197c285cac708a23aba284c2e122222eb41518ff68a0f0b8428384d3177d141e0148f2b15b1134e17082a51de112765738bb68673049c6e0907685c32ea41538bab055a2ec4170837100560094010801b1a6e00a419c8bbb09ca2e44285810286732ea41538bab055e2efc2cf8bb7055a2ec4170837117460d5c05280eb0a262b9c34a871708c50b865d482a1175a019c012829d06720ab45d88021018a0a9c5d580291bae0b8479583d0867300845d4823517720a845d682ad17620abc5df8097053a03ac03384bf1776127426983db1c6a0f5c18d82fd174a0f741f785571f1e0ce47678ba089a70abc5df84b9176e12f45da8411097e2eec1538bab055a2ec405280eb06ae0dc45d18513215e2b9a24ec2af0b822efa11ac2af177e019c2598eb8804f15c4157822d0d761c7c37784d2804715b436480231742141c3008fcf1b7238745d58ba717522b1c24e8508804715b401182351751008e01186c903d20abc0138073175607d45d38ac70ed708b424ece390cb23aaa013c2af093a1b240f48e288047009c01181a7033206945dd8ba5176212ec56f476180ae01648778ba0865b185c5d281990636031c0548bad00ce03a45d7832d1762442c1ef83af0dd239b412091128ea3069402b86c90cb2))) (q (q (ReplayFast.packedGroup 6 0x15c15c8bb9018a1b2422c84bd09722ed419acbb71d7e1c2433183f8848b09140b1432f976a2ea4150805b0d92125486b8bbf097212fc5db8bbb00ea1044870832d1cba396c219432d833a069c8758ba485a30b240f990ed174d0a3e5d685db01a60a3c0f981f9174e1b1c5d5428f896a2edc25d8bbb097a2efc11e82c1158e116414742c1834e06a4579428f80aa01d4152849516d909161ab83ac81cb2ef411c8bad175e09245d4824f158e2e9c0728ba5048a0a3a159c59f00ea2eda14ec579044615aa147c2a101a604fc5d087731d56002c2f14245a1be2eec029813f1741039607284b309a9090620b818a8473441c5de41b381a206165d2813b828a2eba094cac701a22e9409d8ba101a62eb415a8ba9056e2ec415c8bbf0ae202540d640f99ce204a407c8baa8253128c88481f900ea009416480d30252090c6c683350ec22e843a2819f174605467dd8f5906ca0a6a094c6ff0ada15f45da8411087503e607c9108820705ac5d140f99f0e0b82075c4511f09015e07381b280a72e9456380990146029402b805f00a62ea45d68baf01d62ec4760831b0d7103ae04c80a300be02065ed8ba880af3f6c033805705723b8a029c05300ce017c0308ba9176a1d54574849f06362ec45db8633030a0f6c7ce8ba306ae020202bcba5158e2eb4029849500ce031402b8ba901d603e4196849500ce15547e1832b175d03e65d883df158e02640528f3d21a22ef45d3857b05a2363487440eb974a2b1c02b8ba9092a18cc0758185176e127c5da85811df503ae033863300a63e745d1808106ae43741ed405780a6019c3aa8ae9175e0c6c5d88633159a0f6c1f9835700ae3e745d180818146194c28780810ead015e329851d2001014e16182c517522ba45d8402582522ed40298ba301fe040401284a7094a127c5df8bbb176e17ac3168184804b014c5d190cb17420a740758021004a019c11c8bbb02a209145df84cd097e031402b8bb91f5a388c5d285611759015e0a88239177609145df84cd0482432c5d0829d01d6015c5d281990e05015e0a88239177609040948bb521c22b1c02b87090cc63aba02bc129176a040c5d490e1004a00841228bbf04722eec8248bad158e1e342b690cb17420a7402b815104821334339907701f22eda122c15104722eec0108053174609145d68e23177204a45da81031752090414e8784848b04a45da8103175215d411c8bbb02a209048658ba1053a0084012801503322e947708ac721aa2ee20a8c103175204a45da90cb17420a740a8828f177e15d41188bb1056e0af45d68bab21fe35b45dc86bb0e123f14863824482a3030c0818ba904722eec0948bb521962e8407580950d92034c5dc8bad1c6a0ae41598127177e2eac344857502a10a3e0818ba921962e8414e80eb058a0afc5d88bab034a0c7c76d4103851e0ad45d680d321962e841608bb1034a0aec5d5807302050a3e11c8bbb00a62e8c08080ff21962e8414e80eb005209041478bbf203e133411e831b1c8a069479c8bb0851f0a3c5638129176a4444867428f84722eec12090cb174200840128bb91dc22e940cc8ac702522ed48658ba1053a03ac38187eb00ea112c122d0d3176d0906010802500ce031c36480c509622ee211cc32f175208e40698ef08473014c5d18533048208e418d8029065e2ea4160823d020203fc80f8245175601cc1474103853a040a122cf811d0618f47ff4239865e2ea412082c121962e840d38129176a014c5d1810101fe0a74075802920ea1a2c38482391c8a003c21d856d21fa08f211cc129176a034c2848239175a0fc45df4241865e2ea40948bb5004200940338241048a031c36480d317722eb40d982b5177e08e41f8c56f048e2ef2122cbb1048a04a45da80eb21962e8412090750d161c24342832f1752069c0298ba301fe015c14e80291c8a43cc0078bab08760aec2b68f79047909161208129176a03ac8658ba120ea1a2c384832f1752069c14e824507e22eb421980d3001e3912120c32f1752432c5d081a702522ed414e831b22222eb45d780d304820fc45638ba7006e01943318e1d1c421c242b6884087e309245de8451158d0cbe1978ba502522ed424e8bbf0aea432c5d0829d07e2034456343f1834e0052197c3f1175a04a45da849d177e15d428590cb1742019c256832f04720c6c18f8f1d1761142e8658ba101d60acc15b8bab17620c7c3239074895b12745df83f1175a432c5d080eb06ae12b415b8bb1063e3adc7779074895b04a45da849d177e15d48658ba1034e014c5d1829d00420cbc3648bb91c9a2edc383875c893b0fc45d690cb1742069c14e80eb05721424266870288f715d400a43f181a60cbe8658ba1034e04a45da829d002a15d45df84cd051f432c5d0829d034e040e0758702802b3d0400a843a80a7040c0298bbf21962e840388129176a0a74010802500ce0ae4284828f018a039c5dc849920810a3e0298bbf21962e840cf807102522ed402b829d092a12e42598679176e2ee4384841121c210ca081cbad01a6432c5d0819f053a01c402b85850cf21cec3388e5f02062ea42858baf063e2ec418d84ad00a62efc0a490370056006c010802500ce16645dd832f17560a3c0818ba903de432c5d08053177e067c14e80670c2e18a42a285430a262edc131835707a20fc41f48ba50c2a) (ReplayFast.packedGroup 6 0x2e9c0938e311d55034e053800b00020c6c8658ba1034a00440638ac701a62eb40738bb908aa3f4c03240d3814e01c45d1800b0636432c5d081a500222b1c012806701a63eb45d283df024e3a4c344816d0dda0912069c31b21962e844228ac70cb24262053c31b21962e840d28011018e2b1c02a87451cba1964350868501a6029c84c8bb281a7432c5d081a50022031c5638055004a019c5dc8fad01ce2e945d68e3b07be3cd45d190f51b89029e8658ba1034a2b1c02a8011018e1d1432c80b1015602a401284c1222203a45d7832b0662015c5d3803721ce38845da84590d0d015e0f98f8c8047432c5d08bb1034a00440638bdb158d00562ab85428023004400a8bb5025200542808bb48023040c5dc80f9002a2ed4011805717520a8456380d300222ecc01c84551c4238bc03a856d036100460538bab00f6040c5dc80f9002a2ed4030802300ae2ea41508ac701a6015403384170022397403a8bb7096a3e840628bb1057e186400a8bb500ea2edc25a82228023029c5d5807b02062ee400a8bb500c2008c0338011088a3e840628bb1057e1862008c6b5158e015401180d301f2015c5d482a1002a2ed425a8bb700ea19c434784bb17763f043628103177212f45df85d305aa0f7406180a71756019c0c28bb10346185c1ec87b506360d5c1b8822b1746004456f81548347008c02b8ba90542034c563805501f200545da84b5176e01d433c86ef02062ee425e8bbf0ba616da0c2c02300ae2ea415080d3158e015400a8bb5096a2edc25d8bbb1f821b140818bb9097a2efc2e987630309029e0818bb901f200545da802300ae2ea41508ac701a60154033807303de390c7e58e5d0ada1b0c38c8e6d21322ecc20b9011088a2efc06185d3014e098c2db83dd073a3bd45d84103802a2ed4563802301a6040c2b68da9176600e438a8015176a12bc081856d088a102c0d18bb701f211820d9c1991749040e0d18bb7002a2ed4257806700c208b40d98fa11756015c5d481ef01f2008c15080251ada1acc72f871304c60d5c231850f029a040a116c1a3176e01d4116802300ae2ea415080d303462edc03a8ac700aa03e400a8bb50ada36a48868bb2845b03e4011805717520a8456380d300aa2b820d9cbb10352066c5dd8e9f1749068e00a8bb50ffe15b402b8015176a008c0d18bb101f22ea415080d3046214045d041a3802a2ed425780f900c2008c02b8ba901a6019c7d08bab0ffe15b480b813d8a0204a627c8ba1034e2eea07cc49501f22eec24d84d5177103e600a806b89f22ed200ac06b1772005486c8ba5027a2e840d38e9f1775005607c805d002a127c0948bb6802b01ac5dc802300ae2ea415080d3002a11ec2b980e5177d04a60358bb9158e019c72781290896434a094c06b1772008c02b8ba905422b1c069885f177e039415f8573175635b435d8e390e12196421b800720e103e60358bb90046015c5d482a1158e034c5d08baf01f215b40948bbf01ca0eb42528bbb028a014a094c02300ae2ea415080d3094e11ea07cc02300ae2ea41508ac701a6015407c8bbf0aea129c3118ae081f301ac5dc802300ae2ea41508ac701ca15cc3ba8bb70b3e2eac6b68e390cb23cdc869406b885a008c02b8ba905422b1c069806721aa0cbc2278499177e190c2b680f9175601ec15f80c500ba2e8409482b300d504a60d281a3176103e602b8ba9158e008c150849901a6113c321856d21aa2efc216832f01f22ec4162812903462e8478f80791746065c28341a3834e134a094c057175201cc24c8ac7089e008c15080d300d7015403540f980ae2ea40398499158e113c01182a101a6015403581a515dd015e02b82bb17560b0c5df802301a643345de85d121a21b1c5d3405780be019c02b8bb91c9e2edc09480f9176904a602b8bb900be019c257812881f3015c5dc805f00ce03e45dd84b102533f6c06240f980ae2ee40118ac701f211445de80e5177e0cb415280d3158e015466286590486444a07cc49f00ea015c5dc805f0046034c5638129177a03945df82a501f2388401b82e081f32b1c0d48bb101f23b42094c023158e019c7ed80c509662efc2b782a5065a1dd202bc05f00460b245638067219a2ef47ed8459018a015c1478bb505a62efc16884bf097208f45dd8bb706360b04878833920ee000c3848663004d015e5de805708862ed202bc56d158e116401180d305a62efc25c83348047008c5d64027889e438a011c23915ce008c7ed80670ae215cc5df8bb505723812011cac70046017c03081b317522ed42288baf04962e9c0f5803700ca196437f8e39045a029421c402380ae2efc7ed858f00ce068c0118ba90b12009c33780c5175604a415b80731ada2ec435a84f91dd22bd45dd40238346015c5df8fdb158e019c7668023176a08fc5d381b3050d008e24a82b51fb600940338759087e2ee41b28031004636ea1b2cac7056a3f6c0338759177211642e786c90e3a438a0d1c1a315cd0a1e5638451006e12547d441a380ae2efc7ed8ac700ce0abc013866f018a2eac0948d6d1c7219640d18bb5094e0eb20d1cac7220a2b1c03280392205009e1578fdb158e019c061849506ca0eb45da8759097612d45dc8bbb176e173c22c8f0f004e068c0d481ef17462ec45d58371050e07ac5d343ad88a2190a1b2c1b3158d015e7ed8ac700ce)) (q (ReplayFast.packedGroup 6 0x6f431981f303f608c41c5819301e60ecc7db823500f218140dc8f071f860ccc194870f1d8a013412b41b9858a06f431981f303f608c41c5819301e60ecc7db8523091208d40dc80791e0e15e486282fb023e00bc21080571eb215945b242358c6608e42c783950b5a08d211ccf070c660b1425f806100be18046144235802e311c1ea883684630b140de863303e607ec1eb822d82ba194a115c49915ed07ee0c79089208507ce2978652837318cc0de82c5097e36d47d080791e2e42242978e7280a7015c2b58ae500920a3402941b38c7a100c20090490c6d06c670481a38efa1b843978e14830b01fc5e58c7104fe31fa0b5cf330c150556252843a82a33b9431c413d872e0e945224027804e12648184047831e011c0c6413b809a01240c841298466384a093c0f71875040e1a7823707763c9a07ccf151415039629b8fcd0a2d038e2d38481053103860168271057e05fa069c3531d45031e64c8deb1869029e1c682f7062d02961c38f82813717c4552809b0be6347c4f940a384b60d6a050c2f10692384a04dc09b0bde17cc4fc834f0bde17c455685f313f208ec42c88570bda16742c5870f0142140c10e8256814317bc2f989f90bda140419f409b8be216ec55240838cca1d3a040d08d00d716b412d85a280cf035c712406584d2169a02bc4710b4d014e04980e11ba900c6307848d0922009607080928023085c5ac40078936033c28981530d2a1a4c38b866b08ca001c041400b8b8e12e42d3400380622ea48888025063600c45d48ac70276000c0088bad01d20a9414f800b177e2eac5da80e51b1a3b642c7857f20362eda012c0311752432c5d08ac70276000c00880c7004a019c02b8bad01d20a9414f82a300162efc5d58bb1176a03940fc84511d5e014c32c8ec31745015e0188ba90006432c5d0801100ae2eac0fd843480af015c5d880311752432c5d08ac702760044063802500ce07e40298ba30d7a39e202bc01101ce2ee40188ba921962e845638003014a028406386bd1da619643a8884480a70dc47dd8f5902d614bc6104031975e000c1568bb1055e2efc00880ab046a2ee41508bad158e04ec5d280c700622e9c75586630e3e09445de845900a63b040dc8bba80a7000c8658ba1158e00440638031174e3aac32c868101420c6c096403180060a841258bac8017000c1518bb1053e2eac1528bbf05422ea486e8da0800700440058053176a000c02b8fac8007002c032801101d200c45db8ba500a62ed48658ba1158e01ac5d480030cb21a0471c87ff0ada43e43ab4031a1962e8425184a10061000e5d2806b1752432c5d08ac700ca0044074800b00a62ed40638ed3014e000c5d98da90ada443c828406ba1f62b1c0328bad00d6004406380af00ce3aac32c86611ce21b2c0408bab0eee026c5d840818cc21b2c32c871100ca2eb4035800b00a62ed400880c71b1a36842b6857d177e2ef42e882ab0ec60f745d88ea10c2e16ca032c00b0022039c0328bb880d7002c05190cb174200440638ac7063601ac35c8ba880d70c6c05190cb174200440638ac721a22e9c80c8eaa80cb014c5da805789364402029d0cb1742004424c84a7094a2ee47d68031977e014c5dd402385e62202005d0cb174200c40d9803100d6196437f8e7121962e840cf8ba3004602045d4800b00ca2eb401280d306660cdc09e8bb500ae2e9c7c38bab03f2054202bc0111f5a02ac0548ac7004a015c5d984551e21034e008803100d6196473890cb1742067c5d1802301022ea40058065175a031c0578ac7004a019c0698bab013643ea069cfbb03c63e0204dc1ed04bd00c601180811752002c0328bad21962e8400880c7158e015471f8031000600e401b8e4517662e9c18d80f88017432c5d08011018e02bc563802500ce01cc03a8071013600040058bab176e2e8c76981f906e23eec32c8f5902d61a0428f812718420fb478140818022031c0408bad01a60f7432e8011018e2b1c769806b0002038a069c081175a008c8658ba1002202bc563806701a6038c0cf81a703322e8c5dd8ba51f5a01ac32c8e39027a2ed486a8bbf159a18cc18d83d71c4e38a2035c01121962e840cc8ba51f5a069c5dd80c7158e3abc870806a81c702045d690cb17423b5456340d3a1962e8400880c7158e01cc038809b17562e8c3d986b88103008c8658ba10022031c56380e3174a066435c8baf06360fbc032807300e2436a032d0cb174200440718ba50332031c56380551c95008e8658ba10022031c5638bb1034a02047788011018e2b1c8658ba117620694040802321962e845d881a5158e015400880c700ca1d1432c80a71766034c0188037174e03e60f98011015e02ac0548ac7004a08f42b6802f1f56105c5db8243176a1dd45de40d3a1962e845d881a5158e015400880c700ca38fa053cac70072029a032cbb121962e84000800d00ca2e9c05386591c722b648688ba8814f00440638ed3158d019600590cb17422ec40328ba9063e0a4435b8dbf1e6101960088023014e2e947d68ac700e62eac0078001018e36342b68baf04922ef42ed845900ca196433086ff0e221b2c356871b05aa166c5df85b918861fc2053cac70016432c5d08011018e18c2011d0cb17422ec40d28011018e02ac56380250636008c5d480a700e601d40058bab176e07e40698bb320f6) (ReplayFast.packedGroup 6 0x8e44bd432381f20e0c1c8838d116a221c2448d62851f0e0c1c8810911660e241c1838d072204240f88611144208e60e5831b1b263ebc621876f072a102c39e8fc90bfa37ec299815083e322bc4b98111141d04261c4838d06460a3c19280f905de17cc30587670eca1dbc37087230dae1cf41938499021204440878989130e1f0c4c1814b09b2089c36e84c721060d8411c840f0a6a14e42af83a303e2072471b449987220e341c488c31112089c244cc0318ed0a3e19280f907120e44191838d070618442f9860b0ede1cf43b386e10636292452388c102961224841828f147a0e542fe8e1a89133c64244432581f20e241c883230be60e3419284991186222426c8c770c160804251c7670e46127640a856a893304444c544898a6e06c2192c389149a0c8e17785f304e60e5c6c98faf064a1d9c3b290550dc21b5c3418d8f0646397c23dc2a703de0982236c39705de364c7d783250ece1dc40ce80ed20aa1b8437c86851b1e420c1f086a500e60a7c0b78ef701ae158429a81d088cb267c29b899c87bf1cd439986e70f020f7a222ca7111ae266c2228a7688c70f8c7478e8a87e7096c1f9444582960fde08883f6888716fc2d0443f8296373c6e341b1829606c221dc95f113604444e3440b930222f40888a28851f29644c78a51051e102a21cc2d11dbd08561058215005d0b4616888c9074a227221bc4970d6110d61f186f30dea1b3c3b487ec88673f8c0a587210e5239a43b78f6f06b9102e7058fe287eb301450743f385920a521efcfdf1f8d0f5e06884c287a30e5c84141ad834a06b2168c39d072e22b20fdc1cb1f3103e61c183910c260f5c168854b07060e4407c81fb0c0a184c1c4834f204242dc2388eea864331341dd42d18c2613847b242b9851e37f486041fb8c2618441ef40f987060e24309861101f215241f9864481f30e441c68383071209cc20583d1057207ec1cb839d115a42d40888c0501f107ee21a83d104e60e241c1838d0722102c0fd82d1064227a42198a9686430e441e8843503f60b44139838907060e3420581cb114210cc47042d19532072c47141fb886a0ae41e8827307120e0c1c683910816143c0fd82d10222072c6028abe85a30bac48088ad180a0c946c98ef705a107ee21a82b907a209cc1c48383071a0e4420584e10a1e184c19081cb039a071c1fa905f0292149c29981fb1c2e22aa1fac27307120e0c1c6839108160ae417583d10dc61da41fa8dfd11550fd637086f30dce1e0c37186db1bb23dd46e68c3506120f847d282af0b9a0fd2190c2eb0a1e10dc0fd8533033a21340a490690dc61b9c6ec86db0f060c247ba8c3509520c8221bc8a5022230144fe443584e60e241c1838d0722102c15c82eb07a21384287861307c61bcc37b86cf0dc21cf4184905f0292149c299855b086a044447a81fb114910d654c81fb13d10ae61e8827307120e0c1c6839108160ae44b8888512d2072c18b896e85730f44139838907060e341c8840b072e0ae47d784331132072c4db42b9871a270c1e8827307120e0c1c6839108160bbc30989b5112e072c15c8533109a05248358fc687a30e241c683d1131a0e341c483d112c2263c13983830722102c219c5f7074a184c70b860b0a661d9c42686e120b90fde82582aa87a309cc1c48383071a0e4420582eb07a229944ec90c11e2a10cc29983f688670e241c8838d218227641758613109a052470f908287a30e241398383071a0e44205861309c20f4444e8c8513a50f462f9860b10761d9c3b2828f0dc2365c1d28e7b07a237ca205c40b141e25cc4578111180a36c2205c40b1302221c4bd895f0742072c7d7897e881713842058433022210d445e4433980a28c42198a3a8817102c4e34435913622ec1d0909f1c2d10ce21982e90bee1b447f488ba8867271c60289ce881728a451388b3188a2882200ca25117204444be41fb872e0bbc0fd8ad087f303fc69f43f79c0237ca1face590d110fce2fe8639036a05421f8cabb160223f211ecd8d047a0b0c2d143ef84022c8a1f6c16f1f310fae1ce8e1687bf13842a486450bfa18e463081b5216d0f5e27e8f2f10990f460a48f5487770e7482f43ad81fe05a21b2c3a51be50a4e2cb84c705250d2606080c3016e34dc28183d0868311b4855433f8706193219cc1991b890cde1c2900e866b1294820433385fa3e3a190c3211f4908a60cf908a82ab01641998155045238fa199c7090cc63b4a198c6850d6a439472a432f819a340a196c3eb07ee1852195c5e50f110ca681d8d60862f3e647478dfc85e7156428a84c108be42fa170c6db06450b561a581b285a714b46e142d18ece1b8484141b38c7a06ca160c37318ea34da15dc53706810ae60e58fee856f13647f18517056b041472042b387120b7463d42ab822205da150cab1029623fa148c06f00aa03245cb4013819200cc76986590d021bfc0378055034e12941fa8e3f002604b4114843a851f294408888c8850f16ec2d0427f81f60c0a131c5a70b420afc2e3425f80e61afa0c2c18517962f2212bc26f03fd092e175830a836706cc31c4245877206cc691423183ca08c2051c395014508e6177875e846b1524116c4e11ec507ee32a877d0f061b3c37086f91b8e3e6477b8fc683e73f946fe41b9858a06f431981f303f606e411683da84630b8c20441b9858a))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc4bc80ef12ed03b631c873d01d903be0e58fe30e8637ec3cd872b0a66260437c85fd051d039607c838d006a03944d3899f01de1c847f140ef8c260e3407c803500d2039408389a7133e052c3968f4508be03bc3b38699036205ea083c9a7133e136421184ef0e521dbc077c9930c19039603480f9071a0e240778987039600d44ce83170e8626bc2af85fd01ca041a077c06901f20e341c480350c22052c07781cb021226147f18de11be904260e585330a6e263c2fe8639072a10cc4c240ef9c1a1a6c34f869d0e4a1d2437b8fe3130a0f8c1ca839701da259411c817481db14cc6fd40e58baa26aa034c38d0722222c1c8838d111a0e441c680f9111e00d47f187290ede383c0088892807706bc7e4403581ca04cc1c6803b0c0a03e41c881c302120e0c1c4834f057207440e080ef052a0c840a58c59163e0434076812b006a1a6c3418dbf0e4a19f432f811900d2115c11343219322165400889a8852b18343b38699021a052c4c38295134d043662c8b1f02f203b4095803501923aca077c03b071a039430280f90722070c1c4888911162244447810d113203bc08341d181ca04cc08281d085730eb40b381b51ecd0a5618b8107135d06c603f849082eb26941ce84650361039601d8109071a0e44442896501f2259c1c4896112d2072c0e1814b09b203944b885fd020e00444b5859112d9045e82f8361072a0ebc190851880770e2401d8109022e274c30281c301f2291c1c888c102962044406838302ea135c2ee82b9052a17ac20c8b4f0a050ae62d3828b0ad2096c2c78e771e9905d61c4803b0722045c08489d3026618140e180f9148e23040a58a4907061844795829502d20c943a087670572185c0ba86e50e66145c29986350b76293460c8a4a875f117c0e2c25b0b4d05d60a5880b101e0bac82f8361072a0aa419085590ab603640e28175075e1ba437586850cea1d6c24b8bc10902317a15cc391071a0e2415c43eb8b1e2c52192c6e10e5e417c28b8395064314cc29b863914a10a562b585670402163c1494117871203e41c8803b0222045c46142939fca1832067c39d08c500ee0e182eb01f20e4401d80cf0222042c1498295073a0c5c1f58dfd0a760c8408681c7039a1d9c3b8807102a61e5437086f90d260d6c8488e96852b235c47684890b2a004447d42938722033c088803b01f2070c1758109052a228c46680ef0c1a2e7c3b382010dc2028c07c839111ce17c430687670e4623342b5842309d623a426b86dd052614cc2168f7c852b033c08bc11103860bac08b8488814718442dd900d0146168a08bc0ef0722234c2c8801111a103be1c885970b2a004447b40cf8076070c07c8391019e2364465810d11c603bc2cb88de821b14dc1f540ef807618343b886f90ede1cf43b386e103860bac5cf80410722042406788a1119609cc086839520be0d6c1f080ef03da0a7c08b867b1ce20982086c6050722184470d88de820f18343b7873d0c22400c839855a819f00ec07c81c3021218440e58317019e279c5488a670c0a041c30690030ede0e5439e8d86820f165c54640cf838600ec0e58317020e043407c839102120e34308827302960c8c1ca839907360a541f989db104a208422286050c7214cc067840f07ce0c947a443f38396052c19183990b2e0fcc74286d30d9e1a743798f4907ce033472843f38396052c1918399072a0c5c175861107e6182c2f684990e82156c2998639154112663708e3306c10fce0e582eb0ece1dc434c86e10df23d241b083e703da032a14ac1cb05d618345cf87670ee2080434c86e10df23d241b083e700fe0fca01dc1c301f20e4401d82951516052c46d4295872229a407c81c305d604444728295091318343b38723044e300c5cf42958b2a0044477403b872229a407c81c302121844190803b072a0a5408888a511ca23d430284d90c7214cc28b87311bb21da4742860d086f08047904295838603e4082839114d200ec1cc83950642042430888db13d22a6408681070c0a403414a840b838204cc0e8c34f028d00ee190827320be0c8c37186e50dc21da434e87330de6182c70783e10bba026c06b85170a36067425085430e721cec33386a9007607447ab801115250a5613980f907222a2c41c883d11b6052c30886390a66103c175817900fe0a541f386f30d9e1b84397840a852b184431c85330722236c07c8a8b02960a547a686e30dca1da439985170bba18242dd85d70b2a2ad214ac2c904b60a541008e850d9a1b5439687710a2e177430485d71529103e175869b0d2e37643968e6908173a1428b836109be07b43604325859214cc1c888cb01f2299c0a582eb00fe0c942ae87410d9e1b84742904f06c10c962ec8a6c819f072c37986f70d321cbc39e8f490a3215740678436864741941f142398c0a18e20f8c4c70b2e2d8a0e1c38907060e341c881f101f20424308843b0c0a070c4bd888712f225dc0e584d90472108c275872b0e461be43a08dfb0f3614cc4c0828f9eb618e211cc38d0706070c1c8810908760e341c187c10f7a3cac2b58b4f041e3db414541c383860e0c07c8391022222d426c88b107060e441c684010b2e183410b84a283870e0c1c88389071a07c42008383072222cc51081cb0022285451184c703863062084c28f07120e0c1c68391021207c430883230222) (q (ReplayFast.packedGroup 6 0x328c73341fb8072005c3f38121162e0ba441785f30b1e09441278e07206a05542d58ea883db0b240aac3910fa504861a980388157018402f805d06563dea01cc80903da02ac1189047020a311c00b878700c2017c02e8b0710521d0c0908b09039637ec6328ceb19ae2cbc0fd855f094a069c20680390fce03540aa42318156411c0828c47162e301458341fb80be017419d8395002e018402f83e320061bd42c787690f32182c2f8882a8157202402f805d01560cec1958395047102ae00b87e7188e17cc0e08809017202ac030805d1052079c66a853303f62c5c7ca885c83db07b4118805d00be0cec1ca832b101208e60e0806110523df42998df68463311c8238b07020a08c46028b168463017402f832b1f2507b611881c1188e005c3f385f30c161d9c3918b07044e209c62380170fce17cc404860b0ee21be43b7873d017602e402f905710520f6441b83a11b36157c0f68b6f1a4a43541f24231960e411c0828c47002e1f9c2f98b6683f717cc30587670d9e017c17483071d3630e20f6c06100be017483e8c8e83a309bc1bd41c986fe0ee469d8244836740fc0d941c786aa08c20e1c5a10b4e0afc84341739a422e42001c00302e605c46154003800605bc5f641b1990a29b20d7c009053506866e89038833f01c419a417d8bd605de27484e7005d05d62218262825b148485e856a8257019425c8f5c823329045428a87132e307c50c411584ce168a085c10b033e06640d28caa8217042c0cb81a118cd042e62d8c56820f0e0c134829681f3032442f40e788720b4445e40dd9b26366461a40a38cfe0452041c0e709a901a663e8b3a8097123c025848c806b099c81540098722002401a88e101f20e44004803511d613640348729042e1272034c391001200d447e8009072200d408c801111f20e0c45d87811d8e24042fe86e5020e01a4085811311e61e7c3d080f911d6184410b8b150ad623542c78423098e089c22d87270e4610bc218870d0e82117470d855f01a23b4c1ca81c70cb23c1471f825d0c8101a61c88009006a0e0c45d810700d21b4c6e3406980120e4407c8035010623aa01ac00901f204640838383006a01a451840838e523f8a034ca971552052c3088111209a028c36686d313fa1cb4734869d0c0a01a201ac0f90012020c53a8217006a03e400480830232072c0838aaf098e157c3a0856b0e46108c82d4083810604640e58009070609cc0a580dd0e461d0450d855f098e36da06ec035020e04447f14083820e00d408881190396002407c838305561a6c6ec87251fc6413451640358232072c00480f907062a3c513814b006900ee2fa85370c3d00d61c1839101f200241c48119144e00d41a782b902660c6c083861104e6429c1918ca918b22a8c1cd803b03ce03740968b1f17b21a040414035806a27ba08cc0090712296c08c80f90712002452b411987120024527810700120e441c6838904e604646d8814b118d046626c8db1118e206c86080ef1fc6417c7a687210e560aa4396869f0daa145c155824b0a6a14e40e481ed04bd04367ee8fe28213261c444814b12e5041e07c838d072200241c18389020e26fc44b898d136a072c08487410aba131c4cc410992fe225c4d6814b0e5e37d44d14107871a0e242998611001203e44d689b50a6e270c2fe8639072a0e4444b898d03963e5c1c6838312fe0e4444b814b0dc21cbc1ae835f0bc20432077c6e30e4a3f8a051cde71bd20f4204dc5330bb21572034d05f07762c141ca8abf155235146c44035872e1b7c1e84009813603bc0348009006a3fac2cb859500220e2452f409b81de01a400482eb006a03e41c886111b8e1b343968e69020e04240518e070bba026c08bc14b1e9a04361d7851a814703bc2ca85970c220e4407c803500d2002408381091b8e1b543b886cd1cd21cb4175883b1bfa17742f6809b02960d7428b83950a6618e40518ab88213371c36786f30daa1dc4369873d0d3a37f45828ded107618346fd83950bda165c29986390541041e03480350012371c36a877101de0e446028e0f00222372077c069006a00240838dc70da61a7407780f9072204348598108821b00d40348391180a232a084c611180a371c36786f30da61cf446c81cb1bda07ec5c58395152217f431c85330aba1764546410781f20e241c880ef00d2002401a8611180a371c3668e690e5a0bac52388c1020e052c3028116820f371c369872905d63f8c74089d281df0e2451f806900120bac01a80f901de04240a5810682130e4446740ef81de01a401a800905d603e4083c09b1fd103be03480350012371c3668e6905d60d741ca83bb1e9a1cb4308825b14fa17f431c85330a32117c2d340a385d641a41dd89fb01462af2004c0690706002401a8c0514410026077803500d20e441c18c05001222ca077c38300d200d41c483f48013072c00483e718721bcc066c5df204900260e58435072a0e0c30880cd0bae00245ca830d0bda17bc369873d1bf614cc31c8a388013175c0e58435054603bc30585df06121b4c34e873d02ee05f47a58dfb0abe068424d832f0012032a077c7670d321b3c0be82ed019503360e5843505460e0c139860d19c21d9c3b786990e7a05dc0be8dfb0abe068401e80cd0936176440086b081cb3e4450e4069806a03e41c683830712184403480e512f6) (ReplayFast.packedGroup 6 0xb247de80ad1b56091c2b085550406096c18c803b0b962e0c6488c151af2004c696403b87a600ec1f88ce68077281430387670eca1c8c6cb84f1057e00ea2c4c5a3058615822bdc5690b3a08f41388fbd04a50b963ff8581087a098a0fcc0c30162158417281f904a5115e597845719d1001e6318c87197603c4003420981863142101cd7f1b0a113c5c44005840600141044523946629741cb89fe85c302bc05885c6824717dc30e82e10efd02e62918aa0814f02e405381228ae7284457182188a832e1c6c1844f1af90c665c28d7b089e36020dfc139037d0afe5128e891499086685a8f19073a0e844e341238246086415f43118b4e15cc2d041238632048c18885e90bce15ec0e14457889633aa05fc457165d02b605f80ad05c911ce2e08472888717f42e08e46857f15ec2d085a7057e15021fec4430a810e1e30783fd211109c61388560814b3f6c1c380a500be086c6a640e181c2161623785a6888f1614223844b08aa35e22c2cd7516fe113c6b9442d971e10b401745818ffe40442d0457d81121352223cb81088e2e0a2a0cfb30b4d114e58684530a822c3a2bdc07d08de017a239c4730b4115ce15f82708ac3002c2d1455d9a36113c68e445788ae33ba010c02116b62d542238b568043008422a844f1a5d00860108d3488a711542258c9a87db0fb42ae845908a62dc22aecb7b08aa3572266c4cd0ac10ca6194855d10e62dda2b0cb7b1ade113c6b2455da066111c5b8445788aa33a21f6cd6f16ee115c6ad43bb87760fb46e345439d0a272210fc21b0ad5029e1c680a70426087c81183110246150a1d8c14b0761156e2ec855e8aa33f8c4d541c79fc6089c08281c6814f087c6a6821f04262d3c053454586a63dfa05cc21b017105be1cb83d102de3d822a1c429055514ee2528b5889bb083c2b5440d89ba0b54613403b93d227ac4f8803b13cd009e20680268a4716ac4a544a1894226da1fac55307e9106e49285ab14490df620d89b886d327342d58916802b126c00a422b81a208aa1a0c52d06810b061b482c0853b12f414e43259a760c92013c44f004d00560ce801482c30df40b043cb855e217a197cd3b065d0c860458afe852b0f341e5829480bf0d4c155805e86271f3c2a88320838f108c0e3405f862600a402f40178c7a17f400b40a58432048c052452185de0d8228fc2e9139914760da8e56800f35546a98d571976001c605450b89ca14320afc15f0a1614a42f4870a8a17057c29545098be63292283c3ad13be16444f0450394d6164453644d382960d82266cf4716ee11446b044b58bde1872257c22713550cf607e833c832701240268192895b077c0c944a79ba200ba20dc5ab121d105e20b84a4875b18147ed858f0ad2159c7958b1519a612941d683db08360be40e144a5843a083401744a3885210ca1f4c3e91df912864bd839d13110ef61a68131877a04c419d449d9c3213aa20bc4170acd1266214856688cb02c406081e6878f37f43b886f90ece1b841ce81f31fae3a5a11cc465047104de09b81be878b0f141e380c4891f002414c44898bde14dc6af416981e605a2232ccad204d116e7fc84bf0ff9111617183fe88733a147a98e96886b0e746fe87710df2366c2e883e088670aa40d0442f855217aa19bc3370b0d10b62718ccc854b175c2e48d0880cf0a9403341a3874a40f429b814b034510660488531031d07ee37c83e4838f14c40fd413d8b7a16fc06240e581ca2744072813d1419039607283971f22279200bc1c7002d103e0578dac881317ec2dd863a85b3055c16c43f58aa203121f9c10507cb3d3c64f8154866f218484b40bb872202ea0d9c2e3066d005e00b81b282fb005c0be4177802e05da0e4c0170391068600b81a082e7005c0b94215802e08521a4c01706910b0600b82c0814f005c0534127802e049a1edc0171f190eb600b907a8737005c7964161802e05821afc0171f7d0d7600b8b90866f005c76e4335802e40a2197c0171a850c9600b8e8c85b3005c16c4321802e40fa18bc0171c990c4e00b831285ef005c19b42ed802e401a0efc01703bd0b5600b8faa85a3005c76242b7802e3252155c01705ed0aa600b85028543005c69b4297802e3ed214ac0171f610a3e00b8db4818b005c062402f802e00ba12ec5ab127d0846794852881f317fc07c41fb87220244786819108be34120b1c3971dfd04962d5893681f3005c1df82d48177024414c40b986a636f2055c05706e2418a050c4bf1dd901862dd8f5c80bf005c108405d8b763ffa01cc52d08e23d8c2948da709d2058a010c44b1a61006615780f8802f006401c801705ba20bc2d587aa8033311c030805d003202ec05c805f014200e40a083ff070e102431e83db043636f200cc0610072008400c81250716078420483ff0c7a0e5400b805f106e20bc12c8c1303f501861aa803880bb311c01c805f00ba20a40a381c103c2005c411879304b2163c05587e70be6181c62787670a661b3c0308f7120c21f12055c03900be0174592901d01560e5482c883683af2cbc5bc855716ed0186030805d1f29074e29b82b6812b075c04a81d2848b112c6834239870a2be2118c07500e2317a0fdc59d105504861cb8ff51b1d00e601c834f002e20cc0908b17002e20bc3f3880900c2017c0fd82311056162c2c485fb0b5a037441b42318b22))) (q (q (ReplayFast.packedGroup 6 0x9fe105820284971be436a86e7077507de3048e8b0be22a0a02dc1f704fd013602d8075093e397200dc049009a006c0c9813b03b209b418b4187870618f41dc81870765012e296821100950716175814b049603bc22f81c506c105d62d381751f65092e088814b04962da47a24203870611547ae8269169e161419782a1058a3d7c63982031b2a325a2f1cb2d0852004402b87ef08e216f41088265054e309a22dc23505c909062278d50833f1d9c3b2872f1b2e067a0f5c45b00a5069e67780d503d6090467a82af034e15b43b541a799de0354100805509f21ffc6788ced093601d42f6850118ca178c0d38e3c8bdb0abc14e8cf48bc7035475545db88b211345c040039596000c227886e8baf303c56b844b1819175658f8cc1089e32fa2e9cc0f15ae113c60844b380aa016c5b9421b965e086c5f243d580e2104a153c4b30b8d097e1d683d480b301640f7c1ef054e097a001c0031962000c5ef8c248b9710a421584328b93404c01782210ad1171629b8def1fc5023e588808f0252128c59645bf82ee3dda2decb4f043d0cf619e85ea8b73244c2d589be897b0d1c54344178a5a11c469f4255809232e211dc1111c06148a098c59d1a3e08ec3cc84bd04aa04c40d942558476180c2ce83330f32105c12a45b78ab2219c5cc45b5885210ac15443df873a14dc291814b07bd16ce54e811111f1166e4a48111110516662dd858c8b17052c4d642fb8296417a01ac2fb006916262378f0c8b070e2c0f0811e8afb0be478d445b95ca15442be8dd480332cc45f38cd919ee006467f420b85f20f2478d4035841600d21e0cf6308e20c521dfc103077e116c31e8fc903660f0406243c588d60f12094c2fb025115ee17c8232892305dc7b1428d851a12422abc55704da15ce23581de8aaf0e1429885568ab7099c05d4315862a1682056c46f005d02860568385014102b62988385015a18522abc11f0236057a056c15d0159154623585510b41046e0ac811b0319154623584b3217d0b6606c8e90830f0b64083415f82fe168c137802e827b04f409c411f823e061a09cc5a30b4209b409c40a18a6211c43f7885b02ba057c05042b59b8e0ad482f44af895e0bda2a2c11d2139148e0a58d58840709a4101451fa0c2230a257c26f065d12b664c890688f716b47ae419f902e067c7f8445588e20192221c2691e3604ac7c482b68883287c83088b4885b09a47ae85bf0405107e175851e802f18f4221801684af0bfc12b44158ece1dc436786e10df20eea1c9c00907250f662d5890a86630c7c198413585fa04d200bc355002d0f4e69984ac82eb030c0ba40ef822203ba198c2ad06610b0603c82c0878307941ff43b384d20cfc425438f8be627c216cc26900ca3b5c7ae84b905b10e36856841e870301e403e852886f70e14672435385f20f241a78f66868f16ac4a042338466095a1a1cb6b0396156a19dcc33025909562ce825485e310b401785e908821432170c2f90766362a155ca2b044e289214fc4af13410a2e0888fe115f6181a13dc5491aed09de2a889a084c3314c83041dd83ba07940b8421188e21fbc296806504c612fc0608210846f0e0c13480e2843f11c43f7805704ce00bc0bb8c931ec603fc2c1421b9d3a3c02109c2a71c65081e300835c836b21ec48c9061120d012e23887ef04c60b84259804a833f117c0cf413f827e14320cfc5ad0b4104d62ff8134830b099c07141719fb6047209ac3cf026a0d0a0b4ce271cc211ea0a8c7ff2022169209cc46b018904de84b8eb1081104762e185c1018903de31e83c10b89034e1b083af1e8902b6238852d0a52189c3f7409788e20a2a042c41f0921017e06283f5079e04da027c42b0ad500f61648c80806708cc11b82708047169c2d085c31f65005631085a08027059c0da81b70c7100160028213071a087c214842b00bd0016858821b000a0d1c7b982f11b7a02947ed821f009e004c2ff811d063208cc12980ad1d3204e419d4013809e30cc0948318800b086c0098fdb043e15a4214842b055600146de80230492095c01780f718c1001610d80d3014a3f6c10f842908560aac10d81f900260c141a9805f0a8a184408e831903d208d463081690bfa185c0a0813909e605440568ebb1b3a094c6c68171000a00540198b0316862d2458d8b4b15b60a7c0cf40339e7e00cc78086590cb61a043338085030a09dc1148cb4802b2fd45fb8bd717f22f1456d829f2185001600286ab0d5e39c400a866904f600f4042809704c100161038005006e2b3a00ace710e6e3e1c6038c09002a2f8a0b8c37b199e32cc68a8bf3168231c468b855702e22cca1bdcbff019634e218cc0e1005d0c5625f8262861f148c4e589d6848b105422a824485eb3e6473586f30b5a1b8469e85a285cb11a42388262857f16ac4ac420386ea0f641ba81b506f5004e1a9801283f31ffc77385a08027086c00940a7828e00ee2328c008027029c1c68013062a0e0417a857a8027029c1c78013061e184c7ec8381071a2d642b5842b0852029408285690b1e108c2b9811d005e080c0ff825b028207e41298263059211c401d85ab125a246474489228027029c5ac8381071a0b942b5842b014a0e3c08285690b1e108c2b9811d0406184c7ec8429005e0c3c0a084f703f2094c1318cdb010611c400942039b1a1622009c58f07a6) (ReplayFast.packedGroup 6 0xf741aa80210032009c25f807701b205b40cd8e2b0d4212cc5be8b75009a331203bc355004e2dda026c2af0562176c5a982470a81011616d82e306aa078400c802700420e2c20182dd0c1e02f41af81b7037613cc27d84f902da17540e1835715ba3fb201bcd7116fa113c6b340278962020a00cc2e31b5e009c00c81e106aa2cba013c01906aa009c27c8b72804f009c00c8355006e01145be856f0aea2dec1238b50808b0d54013801902da0f7484287050d4e2ddc715819909fa2c2a01bc0370ada42143808713098900de4348f070179009e00c802106aa2dd200cc4fd008a00840f080190132034406480d51a1a2fb403b81b3097612fc6838d1108220d4411780eb19ba091c687401983c20d540a38045004205b41718eaf0cb2196c37f86670032009c01b8079030206cc147804d097633b47d38be908220f2c0758be1048e2fba01bc0190042078401b81b90b4100de0138eaf0cb21a040f08045004201dc0d98495097600dc657822918d500de1aa81e11d5e196437d836719d5009e757865f0d4e0d540b683dd039e0ce40cb8c591d5e197c353816d07ba0ce400c865b0cce196437f81e106aa051c022802105c601e40c081b3051e12ec6458fa717aa2f3c20883cb01d62f1c1238bd280333abc32f86a70cb6199c32c86ff06aa07840a3804500420e2c0b682e305b60f7405e84030c1e0d7c25d84bf004e042c0c080190672066c7d38bcc8033013400c81a51f4e2f0a00cccf919ee006420880eb048e33f2013c355017a0b6c02282e303c20e2c201860f06be12fc25d84951d5e197c353865b0cce196437d8147004205b41ee81cf004e0604026803719f20d9c67b404d9f4e2fc201bc05505620a446628bea804f3abc32f86a702da0f740e78355017a0b6c02282e303c20e2c201860f06be12fc25d84950cc61c7c7368055004200dc013824701e201341188c6d082631ba078ccfb19fe33f42e784ce808b00840f0835502da0f740608195037a06dc0dd80bd09f20114757865f0d4e073c67383dd1d5e197c35381cf0cb21bfc736805505b60134635823118da31a4209908521ee31ba026c3dd1d5e197c35381cf0cb21a343408e6d19d633b4654804d1c760e8c7d14037806e011606880d519dd00de757865f1cda1a9c0e78ce7055a130c635804d18d100860f08355071601f425b81b3032a06f40db81bb017a100c1c3848108fa0114078824d048e0ef40104027804e034406a8cdc804f0154757865f1cda1a9c0e78cd919ba329c1ea8cde8043008429984f900be009c01b8c8d18f2322406a82ad213500de0818d2719ae08ac69440279a3200dc0134103863e06b44f28b4d13c5008627c82450042114c1eb844681e307841aa807d096e06cc1c581b7037a100c1c384810acd01161ee816d06aa078422f807d096e06cc0ca81bd036e06ec1c584030c1e0e1c240847d031a0414022810302622c2c0788b1916422c7471583310d4903c60788e2b16622bb4595413196b62e0c5898aed164d040e0f0835500fa12dc0d981bb07ba05b422f8195037a06dc1c584030c1e0e1c240847d031a04140228b7702da07ec5a38b3f16062c6c16c8b28808b14cc11f8247008903c63528685045101165978b77168a2c7c5b88b0b07da036402280f1039e1a9435186fd0d1e109c6fc8152811f040c7ed834b011d04a60d9825282073f6c1a582e102060efc094813104e10ad601782a91d29009e6a88d4f004e3552149c59b122507ee126856683c7078c06241b18bfa30ba0c4c59d066d017e02f8005132e163c54283ad0ad2080463b89e080bf2a140028997062e28641758bd1062e286400282b51482265c0d888d3150a0a4c02f8a6d180a183408281fb0ee1017e49e8a85000a265c18b8a19056a29045ac8a7f0be218243b387710dc21be4216839508863d340a4805f0382046614083e680bf04645438005132e2a1418b8a1905d617c47038105077627842ff81b111a614c4418818d0312184404486390c6e12fc2e1805e888709f449e442d9fae19421ddc3171432001415a8a41132e06c44698a850be6399c1cb8c9d0c123d8408287670ee2070437086f91e9e048449e431782322a1c0d888d3150a20c418b823913c215ac050842314e6358c5364239870a0f2411c8ce4862f046454381b111a600144cb8a850402399c4f0838519ca07d4680815905f220c410e84a6856b046454381b111a609d631e8da68233046452080a5132e2a147458275040229e43b386cf1d0a28640d888d3150a02845398c37033d09d608c8a41014a265c0d888d307162a1474587670dc21b3c30b88310a6209d450c8c1d020a07840c682b502920e541d28f4d13c2096c1a58d4902620b6c2b04275950a04645208e8b0ece1c8c0d888d30ad629b421184f1044e041453981e1204d08e6027826f1a9a0bda08cc3dd0c2e18fc53c8a851d161dc437c87651b2e1d9c36781b111a600144cb831702320c1c1868e850bc20b9c0828a19070a08e44368a7282330f745428e8b0ee21be430b81b111a608048058a1902323a5c12d8275017624f218bc9e107420eea0d8c31703622a121cdcc2d1b8d0e0e5a7838308aa09a47ae80650b0a0cbc15090a11ebe110c639842d1b2a0e6a1ddca85096a38242d685370fde29ca1d9c217046f08dc2b54317800a265a162cebd0765)) (q (ReplayFast.packedGroup 6 0x268411a89ab09b201fc4d986110fb21c8c397829f0122108c2b3856b0b1e30c4046801b1e56035407084a481ab339417c826f094d006e11a89ab136601fc4d084d90e5e1c8c14f84230c7a262c2b3858f0c1a1dbc39e82f30c2230c4046827712da11b44be801b0b0a168c314832e80370224307801b0b3e170426a848c80ff185c307863d136608d44c5889503961f543eb89ab01aa0c6c1d6860d20061d9c3b787710d321c8c39e86f9053e3be46fd83e70846130424d80db0a720a8c249867700fe1bb41d8817881ab26ac4c58895039626843eb87d912da17cc6c98c491f5e358c66a8c390ece1dbc4be81a9073e108c29985350e461cf410185670ad609dc77c810f0982036c7538493049e09540eb40cf8396400c306839501da1dba05dd0970b1a14148434099854a118a048c4d9038d022e29883910122026405d4067952e019c4f480d5128a00144cf808b153217cc41f8015019e236c30487670eca399c3708d97040208dc0058a21151603460a58e7a81172a5c03389e90be603544a28005133e022c510801511b6033c7338c550c1208043b386e102de29241c48dc30a5a2a2c0a58f4d04b60a6424185a6819f03541f58944811703544a2821701aa08dc4a2406781a22a5c1d6808f1492022c51080670b5a020c54c85bb152617c430487710df21d9c39786e10d9e03544a2883f05d6381c0828e850402033c1f2825b0bc6236c06c8360819f16b40418a990bfe03544a2883f0b4e117c00a85850b7a2d3c46d8a8b0552052c2f584d70a35020e1ce825e80cf2a5c0478a49011628840338a99000a267c2ff85a108be168c12d80d5128a20fc00a87ef02fe2d3c46d8a8b0552052c2f58f4d09ae378a033c3ad01162884067839d0106067412f8e8b0ee21be41f085cd10720354254883d00cd022e06a8945075a20fc10582690afa2a641ca8e8b04be1dc42d686f90b4a0f84164810701160f1206cc14b151503562d58a9481a300144cf40c98c7a204a05fc3130361006e137826d20163f6c1c2817f0b4211ac00d82a1095e00bc3128295186602241e9401b809e006c59b40998322096c61f4083875a1de2005c05300ae099c7bb842b02ed001e10b8569042e15ac00380090015019659e89be80171854245829a800f01942d0824704a2085c2b584290316001c00585e909ee0caa005c2d7042e15ac2148b4f0022002c2e385ff1fb610ba005c4bf1ef9001e10b856b0852062c03282df04a20b5c16e8b4f002a00440028273010636ac0058211054e21a410480b7018204ac133828902ce00bc0f3812f1e76041410d800714220394187821901ce30142ea81cb0211001e6ee80068107085c2b5842905be094416e8b4f000a0054041862f0c66026406083490bd6079c27284f7025a051a04cc2170ad610a40c5806505be0b5c5a78fdb0b4e3c7c133850b005d020e16f8fc902e1019610b856b08fe002430a40158722005420c8f4f01e6019200ac141002901960328b4f1fb608542ad802e80cb10a42c4401580ca0e442988091032206ac7ed8b4f0c2a3af461e863f043e07647cd81010bd6188400a8ff30ae501960488531005a00ac00f8429081a331c1a240459d7a0e0a013d04d0d9a1cb47348f45075e3d32010c02700ca008451a804510d609fc041403d83961be434f83e7007a2e6a041c02700ca008451a886b070501de34d869d1bb21bdc08c830c80cb008451a8ac10b563af44ac4021804e01dc0228a610042280c1cb800500ca26ea03bc04514c200845018397000a26ec47c8ab703960f8c37986cf0105019603b825b1e0a1b8c3708dd90de6085c1f98dc680430084013811510d62d3c0bf84328043008456185ff004e21ac2e0806501320e4403b859f04ce2d3c2988c271e1a10a42da802f1802367c2f54099800a26ec47c80991e9a052c555802700422b0c1ab886b017b0d042de4099800a26ec3718dd9010716cc6e34065808a298400289bb04b6019403b88f9156e072c191814b00ae2aaa032c25b06b2019403bceb5004d01960228a61000a26ec47c8ab703960fdc54e402180420114530830501063a1476586cf0de6019403b4083810601145308099017a25641678ac0817b020c10081ec81330c1403b4083808a29841ce83e108721bcc10086e11e0a096c13e8959060a02ec03b4065808a298474b827912b20e440324077808a29844dd88f90b66308c0e58ab680cb3e6474b81c1059210640aa814907dd01361c48f1b04d23d74032833f0b0a179c1bc8f8909720cd46d582c0808b01340228a35004e21ac5a78f1b04d21614150404d808a28d401383b5077209a42b04045808a23e40138389009a001431e89bb1bca2aac54e814b038a03bc7a6820104b60156071856a809b2b0c02288f9004e023c50182111556068c55b4045808a09d45614045811e280c2fb83a515822adc54084c70576116c555403781fe0c0a013c2bf1581008600289ba80330b0c6c68560800307841aa8019004e0004010824d048e02fc3278cd1165e069c66b4021800207841aa8cf303c20064013800109f20084228844d167100866838459166900060008531065900061aa8019004e05b41ee8045092a12ec25f802100aa0344026819b039e018c35080010e8a0ac401b404d8042011425d83550032009c1208d5480430d545b780450976) (ReplayFast.packedGroup 6 0x6e40cd800f0be2188c2f782e12126201a0dcc07100e62d84100800f0be206ea0d8c5ab0f4904060cd8101036106ae370869900e201bc42781b883531cbc370807100ea06a40e3884f0355071e39786e10ff2213c0d441b1800a06c43b387230d9e1a64047807100de1f5c3f88c99040215ac2118847044e3d5c42880a10f3906ee5ac86228363200c00287670dc2213c01b800e83573d143fd41a980e201d40d541018ece066c0d481b1037600140808015037b1b840388073037a1eec29087be838b16b42d141bb83621d946cb806d000a06ec2d681c50f761f7c0a780f30f7d07160d880150ece06f403680f2837b1b84427869900e201bc3c88f570ff106ee0d887670dc206f43b386e1109e1a64038806f002a06ec7ab8f5d0ff106f6002807100e61eec3ef8f5d06c61efa0ddcf5d0f2106e67ab8790836301c43b3872f0dc21a6403a806f0b5600140d6c7a30f5e213c7ab8f450f4e1e3c05087b083571f1c7a287c88353023c0cdc8190362066c00781a9103e06ac2be839508f6097a0d5c1ad0ece1b840d541a9835a1d9c370819b000a082c0d441ad801e04640cdc19b103206b40d8c5ab0f5106b618287e5001e01b400a81530dc6080c0d441ab800a06a63e1884f0fed069e00287c6833b00143ef400f90e2069c007806d0bc5003e0ce87a1001e207442981a91e96218a0d4c07100ea1a5c3968f451091069678585710e8d066e00287c2801f01c403a806f0336214c4248f450e6a1a7c0d58805001e00141dc87db1eae35a43d0400f834a01d4038819b10a621247a287330f0221dc0d481ab100a0b843f985f70c3616b439884d90e9606b47ae800f001a1edc0d885630ea506c604f809d1fcd06b60cd807100ea214c4248f4510ee1ccc3c081a9173221c20d5c07500e2066c42988491e8a1cd4373884f034906a603a80710336218c42988491e8a1cd437385330a6e21dc6bb8005100a213c3ed419b83361e840cec0150339069e2d587b68337066c0d2c0050fb5066e0cd819d8f6e16ac438419b909201c40378f570d2e39a442784551009023629890bf0926023405641998b1625fa05fc307028102b603e80ac816302c42fe8335017e170c1fa4197856e0dda0cac25b09a5062e127856683033a14072417f8b5624d2058c0b1016e170405f41798b0a402c197851d0b4505ce00a800a82cf177c0aac3ad0c11054e2f98dd90ed2326421b860881e7011408080f2829f0e946a3410d821a379a080c63d0201046e1c2811a828300dc4df41318c020bc2096c5f705e904ae08884d9029610fc8398f6a820717cc66483a10402040a084c0f902123cac7ed82f90c0a374425282330ad610ac1ae4119875a1832087c05f021716ac00a893e8213017c047863f02160eb4003810f021208045ac81f70eca365c2d58941125a3b1c49d410f8b56248a085c08f0c7e017c003825c82133b241a341079512235c6428a7082073c8432840f980be03e42d58b15123103e64f287e90b1e017c4f18e8b0ece1d943678d9701f2227c08182010b56246411b800b138a277401389da81f3005407c4103913e0c3408889da81f316ac48c40f7875a3a2a078c9b3020e039407c89b101ee26d4081896901e2001c31e8407136d041e07b80f104d20aca081c08f01ed04061c483b9058903de07b89b101f3004407840f781ee26d42c889b281ef15b44c480f104e61f3407b89b70bea26d44de87670eca1dc43708d970dae1be407c8969186a2b442d685b1020203947cc8e971b1e3d440ce80d703dd04067ae80f081f326cc2b680f7136a26f43b28d97136e2cec07883950afa128207bc9b301ee26d407880150fa230643b38723169e03b460d900481ef03c43e880f3802a09fa078c0f1121903262ae8b4480bb16ec2fd80c900b903c62d589b281db0d0410f40eb90ca42a2073c4990b9103960338a17146228bc2cb800512f60a2c45b85ab002a24a206ac4a50ad5034e2c8859500bd033e002899881473ee42b4407f8bea342a013c14b004d010e495895d073a24ca01fc285061500de3ea87d7134200dc4d584d9003625f4067898b136601fc3b3876f0ee21a64391872f0e7a1be414f8277007e034c06a80db008614d428a84970ab1010e0a7814d0086028c72e40db839a419c2af40d5806e033c03f87670e460a7c211856b105a006c4c5897d0732112416582171221034e01b80cf00fe1d9c391829f084615ac39786e10ed2006c4c580db12fa26ac4d087d901760f447a282e712da117c6ff8f2b042a008a01fc14b1bf6072c7a485350a720f8c1f38399050600fa067c0d30e4a1da400d80db019e01744dc8037053e03547fe40d3803625f4047896d05de036c01b89ab134202ec0a58275112902ee39886e301a5017631e85bb01ee01742fd80ba819f0e2406d863d003625f401b89ab13421f6413a8895029601fc3b380f90dc21cbc2fe896d1bea41cc841401b819e0e1406d801b1b49036e4e08037135626844d980911bf9033e44a89a1006e26ac26c89b300fe1d9c04887230e5e270414f801b084620b42b3856b019e262c1bf83b91592117c2d081dd049a1012067c5fd019d036631e800681ab108c4164037846a11c402b852d0fb207ac215842909c20b441728eeb0c0205cc2f58fcf006d024626c819e8037006c3b3807f8c1a364c1d6896c8037)))) (q (q (ReplayFast.packedGroup 6 0x30c7f985a30b420af413586370c7614c459b86110a6602b461984e50bd6405407f81c10322120441685670ad6093c27c8329208a017c2d589388187030c05784d4839b073408fc37b04da0dec13783851a02056417c8e4919960f242fe853104720f6c2a880c50112331c042811f034d073608c87670e4617f400a8fdb01c207240e781cc82cb05942f541cf802a03847ed8f2b09490736027856b055232820e4c005002604643b886f90ece1b3c00581c9006e251c5128e851b8e0a04082840b07cd0726033800502321dbc39e87670d9e071c2d589091b8e041449a84c70816157a0e3c5ab124906f600283d88377275428f8986837303d430487670b561b3c0da41b79fb63a1418680f3087504864a88a2b13ea048452a41b38d9e1c8c113809c8363301408888790b5622a20d6cddf0242084c7a841ab8b56017a0d4c9ed128e0484512419b8a06034c2cb8a9a83030604007c00f12110606733812993da02c62d5891a80b7044427640138c7a001c00940398bd607fc272802e804b001402d8f688027023c2fe80130392051469540138bfa02c42b5863d1fb6004c31b86350b42168c1e184b708fe21841f481288027001413a805d01623c8407a856b084603842c0804f0302017c002803704ea17f419d863d0072004c30387670e460aac1aa81dd030e2a3401288de830f0a2c11388e88303001413a805d01623c8407a856b084600e430487670e4606042d58909044e242a0c0c0b11e42001413a805d01ea18243b387230ad6108c02785fd007218f40c081870b5621fc113887c830f18243b386cf20c216ac13a80050bfa0cec02e80e10b0218f401c8013128624d4492835503ba00960a58205004a17520c0c5ab06d2246c43c812b123903d62f985f11a96142414588a68163083405880e11fb6139425240b19fb617f400285eb060602c41aa81e501e903060608544810b3a940424039807201ec02b403980720d542a6854f036611c40c081e5023a1fba0c0c3ff0c66168201cc63d04f6060431c83c3007106062f28f6280db01b401b40f982323a1a045c18101e1015607c89628017067400580111495002e5268187149a002c2d78a51000a26142d681a5041604545078a4f02321d9c3678e850402066a005ca4f00aa29440d28a4d04be0e5400582f90b563c6c497400b80aa0694528825f149a283c1d38187141e069408c87651b2e1d9c3708a51034a0eb400289851d92080460e81050116230402082eb04e620440058a471c66134a02ac1a5149a204400289850b5624bc00a8b4f041623040768a0f148e0bac0a58a4f02321d9c36786e1060e3d34100825b001201520d2ca4f032b274c0d28a4b0bf228f45268593102218243b386e1033a00144c282e903522d3c7338201002a001c59683b31182184450780ed01c6065452341a9833a29340d28a4b13a620445288407008a283a0d3c385095d06965268011030d06760c38a4c833715ac2d08f2b08560b520c3c5ab125d059e10e804e81eb03d479d400d801a3a9a0aac00d211d04960068674822f21f42d588de820332fc65e844b163d03de734872d022d01c6038805e817f3214546409f9286321443f4071824a29d40388015119a3214533409d9932150a030c6090ece1b3c74288b5190a287a029c1cb16b901361dc805300c20132043c5ab12a501ce7428e67139101c6002899080df2acc558806f000a26bc4768c85152101be2d5801512a901b620f80be80a70ee41c5863d030e09a44258f5d010e0de40db811c801f16ac0a0400d801e014c3b3811900a61d9c0078d9300da00341d981b080db1fc402987671b26003a006c00d00da200c007800d00da1f8c02987670be618242c788070b22188c008833680db014c3b386d9001e040403685f31ea21824112858f00de067400285870fae1644311406f80e6003c080806d1b1e054c371406d80a61d9c007860d000a1eec0398071086e2d82006c0530ece003c0368e8b001a01c40398101001e17bc57e80530de63a5c2e887f0801b01c40398101001e17bc57e80530ece1b64006809f013a3d4474481a51d1501b60298767001e04043f18e8b0efa30d43798e6f0ba2200a029c005035203dc0b3805300de04041ee806d040503de0b38ebd00dd014e03780530d9e003c10580f702aa36443ef416780a6003c0b386e10d9e0404038819a82e730cc0c8416782e60552037c053001e00140d48167035a01bc0d341a9801e080479080530c19069e790860c82cf014c367800f0f46326418381670f49066e0cd83d1109e06ea0cdc7bf19321f8a0b9c6e10d9e01c403985df06c20c1c3df4075890215aa029c7651b2e1b84036819b00a601d407987f880eb213c0d340538eca365c0cd800f00da001400a8b4f00a608dc0d481ab01da05cc3ef4053802a083c110800500da03cc0d481bd0682087c0bb80530b6a3e2c1e0406f8b560014106821d00ea01c43978f450d3201b403788510fae11c40bb8f570622192c3ce41ad8f5e16ac423419b8e5e1b8434c807100ea01bc00281ad0b56211c2d5872f00e201d47a2819b046a21420cdc87500ea01c43978f45001e21442708f768203003c080860b001e066c2f985ef0be2188c0dc81bb000a424c3ef41bb800a1eea0dcc00f0be2188c2f785f3033606e40dd87f50fc60ee42dd87ce8377) (q (ReplayFast.packedGroup 6 0xc6018801300de001401c87cb12ce03cc6fe89790ece0bbc1d286e11b3601ac1ad403980620e24009806f004a00e401ec597001d00e62f78fdb01e600e4100806080733a2c3b386e10d9e15ac07980e304b600e484684408073228c14589e6806300940078597037a16ac48e887f04c2250a012caaf004a02fc474402d918a3c82012c0051355007e07f9062803b031c2e68cc8801f06ac00e831b003e0424001800e803f003c02f801d000a241c1d980031336007c0478982803f25d400781190eca365c0418ec70b5a347c4ca401d801e001400e800300a9007600e83dd001e017c00280030c7e001c2d584bd120e03742e68102803b017c2d5800f000a00742f9860b001e001400e87670d9e007c10082170959007e3b28d970ece1b84367800f02ce001400e805f1fb62d642b584290006007c0128941126a24ec0da8b3b080e0e540d38922804b15ac3b386cf002a009445f906100150096211800f00261d9c39186e1071208dc00a810701c6096c84688b120b6285200fc90713360ecc4ba8081029d007602a801313a1003e067805f001e042c46a400f80be003c00f8a89003a290c12587831d8e00842d58011127d007e007835702da017c41a85ab127e02f40078a75004e29ba007ca1b00be003c12e401d80be097453d8835003a2a240268a1b0c7a02944cc810f11aa0b4c53a85fd025629ba00ec10f11aa02944cc861714de003c50d823b14ea0074270854b1ec500762709063216e3334172400f906a03ca001c5fd1fb6000c08c87670e460074007856b084616d40b2400f8006003c0b38fdb0bfa083410b831905fa007c1a78332803f17f42f584d7003a000c08c87670e4613ac211856b0486159a00ec16700063f6c2fe801d040215a42b585b5085217ac00f83c90af600bc07e833d04920fea00fc01d040215ac21480031fb616d42b481670bfa072400380350c2200bc071832104ca030406283cf026a092419e401d8026002c033802b000604643b886f90ede1cf4002800f003a0504029888c803b019c08c876f0e7a1d9c36783ad1d0a0c1c51288b30bbe0d0a007c353000700ac0098005003a01cc00f800300ce06546a5860b0ece1d943b787710d9e1b8436b873d004a3c840168031007200f46f3800e807b182c3b886f90eca1b5c3b386e1008206b40e384008073030c4f640319e421be47ed85e3000e1844071825b006200e445089e71882271a01ccaeb190610044598c4b142900b67908181000e18440168031911a25944bb816f007900b673381b6804b080410b80308007007c211802b000a01cc001858f1e422c5410080d306fa31dc18e88a6800717f4002801d003e108c01580130c1a1d9c3b886cf0dc21c8c37c84eb044e13c426b8003005208347e784170b4e01c42408025005a04842d5809f121500b610680070c220612012c5dd00da022c24781d6800717f400f8423002618343b3872309d6135c2f58fdb02ce001400e907f005e03fc11386cf0056418c0dd80250006080410b81b307b201b2001c145030617f42f58fdb02ce001400e801f20fe00bc07f807303f208f4015833b027e000c2438479035e0c42001c553000a004c1c9906300e2059c7ed803907ea05c47f985a31d62024c0168003114500e619080e90902070a016c071015e170c7f982c70126096c0018ddf116900962fe85eb1fb6059c002801d003e41fc01780ff20c601c403981f901f608f4009802b0676051c2328c01081e143426682970849007e0b3802b0026001400e85fd06763f6c039882d0ad6159c6a08b2d049e0474011838d0ffe00bc1948025014d007600f826f0b4600ac00280131fb617f417f80f30b4e348426b81e9005a0074039820d19a63504790829d0072108c23c848101ea09243048767023a1c8c06485d309d6032c033819516d6045a00fc01f1fb617f40b3858506b9047602f81b902fd00c60cd8180803f3f6c2fe816706ba11bc01585fd04d2007c6ff84e306da10a4018842109f218e2039c5fd0b7616a484b85a117fa1074039826f02ce081a039c011031100ae298811d00e617f47ec802b027105ce2988089198e063a09dc2ff03a104e629883850ad6402c0278429034e18a42d0815f090205ca015c531023a01cc1c285fd1b9604ec09c8193005611cc2148c010119064e039811d070a372c298813b1fb217f41ae41398a623f640c7818d011230cc06084d5005e10a4046411d839a01cc02780798a62055c03c838500a2064c663811d02710736039815702b201e40e680130bfa057c08e8085811214c40ac8079070a05e41378373010a00ba0d4c079070a15ac0bc842904de0dc417b4073846a00540e6800500e6163c79083370402034c1be8c770a0e165c50040738c1a01cc3b886f90ece1c8c37086cf039a004c0028067011608042b58423044e25342d5812080e718343b886f90eca1b5c3b386e1002600140e68073032a06040d480c3838e16ac48d89090be632746ef8f51008241b2039c60d0ee21be43b387230dc21b3c0e68013000a030c03881cf0ad6108c27584f10bba075c01b812100e5075e2d586dd123a249c2368930839f0014100807303230f640a040c38ede1cf43b3872f0e461364113842305e614cc0e680c3084615ac7d985fd0046425c2b58005071a3f6c25287ff004a142a061c5fd0b86) (ReplayFast.packedGroup 6 0x3f6c02f8005006e003c00d8597041a3a2c2d580531211017e00281410006059c00287e100be16ac48a8035965a00d4251405f800a16ac00f891480af3cac7ed802f0b9602b4804403180621682028cfc3002501361338056809314940094045859a41ba01dcce300ee2e6a01cc07902f100ae00d8201000a003c01580450ece1b3c0338e85007231dc4f689c70b56398c48d8455002500ae00d82010c1a1d9c367802b1a263e7a015c01b009a15940078329003601240268565005600ec2a88c008057006c0268565040218343b3802b020a1b3c007806100bd013600d85670146108c26d801300223f6c6f28057012e0dac0fa817720c5012600d8201001e18343b387230056041402485670846014427584db09ae004c03184cd09f2140427f8f9f009a14b41c0884d1b7203fc0984063890a11e4234852518024292026c4690445012600d85650c1a1dbc39e87670d9e0a2c100800f020a0124030855f00be131c0f08c770099018608282010382051c68984f68093041400d8565040218343b386cf1d0a0f7400780e506fe01840a3805f0a0213dc04a83290d461a3c3338e65099604042eb837306de012423e832480c3000c1ee81e10285017e0a3850108ad015663b89ec80a717bc07880910dba004c2998490805703345ca401f842e006e01580130ad6108c00f80151e42136c09480531e42003c2b584230056004c26d80450ede1cf43b28d970ece1cbc00280671cc60504421801b1939014e790856b084600ac00984db003e005402f404580063a2c1c786088057000c2b4805708e2007c00a80a1062207f427087ef218a0f0200fc00f000a014c00f8fdb0ad2013c001856b08520a8402a8013008a3c84211860d0ece1d943b787230e5e365c39e85ab044e00ac03340558096015c3f7826f02ee431200fc0531e42000c2b58423003e18343b386e10e4601540098227016216ac030894a80ab000c02a856880c321f4068892480bf000c05c401f9fb615a4027856b0852000c00f8013001e00140298f21084618343b386e10e46089c003861101c6096c02f8e6300cd017e4d288e3188228a200fc04b00ae1fbc1338577005e05dc00f817c80a7003c7908005028201340018ead0c121d9436b82e9064e1dbc39e8d970ece1c8c001856b084615a4790805311be061c02ac59d0095014e7908c9d0ad20a2c2ce800315421cbc02580130036019a026c9ed051622a2020c52d002500f62ef85ef0be60c1c4b840398006269464c89f08057000c48d89090f5a252c575801b8a6e195c29b903d102e12243cd83ab075223c42648155024a1c5c3498e650f16145c26f8460803308b400940118026004405185691fb611c43f7805703ea05dc7b184bf0c4e098a008c0130022184405185691fb6126423883fd19a605840bb80aa8027004c00d8015003200e452a40198082059c7ed801b002a001400c802b13ea26ac4a8803d0ad6000c2da806f078e28ac2bd81a0807b010400c802b13ea04643b386cf000a26ac0b38fdb005b0804106830705ce0682015c041003600ac01e820d04020064016806f0b5601040b38fdb0036005448e83ad1d92249c17c81a0807b01040b38fdb003600547908b590ad610a4001806f01f21d946cb85ab129e304c7638395034e249a016c01b002a06f200cc04100360064015806e80330c6c02081670036001400983a1003226ac0a986e30dea1dfc1f18c35038216b42d185a104b64234515838518ee08042b581a90a6212040c740198082006c00a80050032040c1ec401980820e84609801b002a0014167890b129e054c5ac877f040230d42e88e668027014c020801b011e30f4009806f0bde0064016803d1e42080473e809c807b010474587670d9e1b8404e8a2b12a227d413e908c80330064016c02d0082004c0378e8b0ede1cf43b6870d0ece1b3c00d808f187a17bc1ee816d0b56253448e894319323274089800f04021b74263856b0a7a157c211806308b900b601e80408033010404789f5005a0104009801b011e27d40b38fdb1cce08045ac856b0a62013400c842903c2046c12b802e80a700144d5801b187a0f62026c5a10aae168a020caaf0036005404340258eca1dc46cb86f918ba12d200dc005003626ac47480bf155d006e00d8025000a261c4618a57190a002a00dc04d000a006c44781cb00e207c44d6401b809a006c02088eb0036013402088b500a60e746cd84350b9a1122029c01b009a0104037800311d501060e5807103e228b402084c70396371c26886d2809b001407880250036039452988e500a601340374053954e014c4f9841502322aa2029c04d00de092c3c18c350b5a168c12d85cd1d1101360018aa8807316ac498401b800a013401c8053155e02fc00d4053804a0014029898714ae32140d2405380aa017c029800500c203c408183b3059e2532030c3a10396026202fc5ab0766247202ac06f0006014e1d98086809b23a4029879701e500e601c80550b5601344a9405580722aba029c5ab10fd00e601c804d95a603ca01cc0050322027c01c85ab11d100e62d580be804b023c0124031822a02b2012c0250062021c01889f711d600144d68041009a17dc01c404d81b201ba020c111151d00e60028031135a27dc174885501e628b41d2803904b6168c2d68c17061100e61d2839b1359))) (q (q (ReplayFast.packedGroup 6 0x18e0318027008101ee26e820f030901e6214828d1a99018e5a7904d004e1b340698e690b4e096c1338f4d0292015e03c80d900d600ba02ac0cd003100ee3788f048037013466640138002004c07680c1012e02ac00d80b10196021a00dc0130036017c01680ed018200ec08680548077004c076801b00be0304016810d00f5006e00980ed060a01941708013012e004c07680ab0162021c05f803a802716ac07680c30116004c17c8dd10036135c02b830d040215ac03185ca80af3cac04c808b0da61ca4277804b88460352009c0ed0096004c2d580a701320184048809320c20e8436686cf1b2e1bcc62e8c34802703cc02b80ed009616ac05380990186025404981cb1bb60524086801280af03b402580f300ae183c2fe85ab014e026406180951bce072c5c686d30d9e1cf437983e3072a026c31c40578b56024a025c04b01da015c02a85ab0132043403040578b56012c048805700f7006406980410146029477685a7062a180407540578132025400f85c480ab03346bb404b81da16ac061404780a2044403640399e4a14640a5803480632d64010401f812a039c04b40018a62007c000900b007218fa00fd00b007218fc75e801f010e00962d58094803f3af401c808305c205640a480550a6e007c016805f1ab217dc39987810b06186c2d68030803f3af400f85ab0131007e02a85371d7a0b840ab81491fb6356439987810b562e6403080211be20d540f0813d072a1112000c38502763f6c00081e1008e0bb42148024800302141c28fdb00f6063c000847d01120e1409d848100960c040464001870a00e47ed808500f6007c02b80e3076e368c00083fe80af02141c28fdb00f60634023818f0276015c06f807d07d2049c01c85a706da17ac13185a10aee15fc12c407d870a3f6c042807b031a015c1c2818f01be368c1ff40579fb6021403d80c5056e06fa00fc03900ae007c03e80a9016602d405b835f0141007e1c280570c2a00e4042801f018e028425f85a0810b0e1413690a306f1007e02b8079070a04ec042818d008e00bc00f84fb1865021631f807b83b6078a03cc09f017a036201cc5fd023e3af47ed900b007218a431585a30b4209bc7ac807a807309d41c280391c920ddc1ba826d04de03742a8856b018a01e4042403985fe00e406ec42908560bda01cc2ff060209d41c2856b011a03741b9803881bb0e142a8817309a901ee2fe838504da01ec2cf863b0c6a0f34307846b018a02240ef818e8143028402b80dc81e716ac0304083812216ac04140f180e616ac038406f80de0c22076c005000500a606980410622036402480292101006e302801a802701340668012801f117400740e98862003a073c4c7001d038e28785548027149c00940dd8a52004a06cc52b0025034e2388012818f11d400940bd88ee004a052c5470025028e2a5801281430574009409f89ce004a035c4e90025015e2978012809b1384009404b86fe065a01ec5fb0b3100c67ed815e805717ec09b4003800600c40354003818e02f4079803d02da2d3c0768013013e00f400180a501e2072c0a080c7165a003c21184c70055000e06380f100060364035403d807a0054063403181e2000e06380bd028203cc00a8b4f0c2e000c009852d08e2013402581771dd60fe406940038766027c00a80a30a6e143c05e803d0006068c29183df01421ccc052834d0f022d3c79582b919862e6407380310ca600842bc8dd300ad034e2708ccc81a3029c0e58092819f01dc04e83a500d901be17582e900dd03362a480128197072c01d400380060662021c00300850326001829280cb000c032402180060082063c0030b71030e001859a8183000c59e40bf80060fc205ec0030fb902e60018a128163000c53140af800623ca055c00311f9029e0018882814b000c4c640a3800625fa050c00312dd027e00189a2813b000c4f740998006252204bc00312b5025600189568127000c499409180062572045c0030f71021e0018aba8107000c5624081800628ea03bc003154501ce001892a80e3000c51b406f8006273a036c003144d01ae00189c280c3000c48f405f8006281a029c003118d014600188ba809f000c480403d8006225a01bc003115500d600188e0805b000c54f402b83aa089a012c43d08ce402200fc15b0025006e17c85ea8007007c001831b009d000e00d8f21043a08341008003075a3f6c012802b00ce27c42f7802d060e17843058765033e365c2df8012805b006c1d680031cfe27c2015c01b105a108c01586d30daa1ca43b8816a8057006c7908201105a108c00183ad004a001401e83070bc2127200dc01b02321d9c36780251fb6059c0168fdb005615ac21185b509b60142015c00301723f6c0478167033a00dc100856b006a128a00dc1290006006c49085ab1411006e012801b04023b24012805306d200ac02ac0a10025014e0d88024809f006c1008c77004900ae00d84db0056108c0c54037806e37f43b386cf02ce3f6c01281f3060e0b9c029804f1449014e0b38fdb0b562494027c063034100de012801b040231dc0588054806b0eb4012902f0af6096c60f841a804b009400fc217000e007c708804f00690096030808f0232017c00280370b562414012839d1206014c031c26f205d014e0028909006e003c0b38fdb0232014c02f406182ce) (ReplayFast.packedGroup 5 0x74003806d008e014400f85c50e561c8c04086d50e82156477c853301723fe40374007803a00247ed800d000a000c00a8025000e008437186e50e661cf401c855f0a6e004407781cb00ee005c00540118e4a37640068005000600541d980350022089a010c025003a001c006800f000a000c00a8b4f076600840568023006a0bec0a58f2b072a1cfc04e80cf0a660e5c2fe8fd50015008e0068b4f004a003c01080ad08de007400380050006005426c8d6b17ba14cc011825b004e03dc02d4027809e13942fe9097025e1604286402385d60d6c7a683950296013c27285fd08123d0c097859f02a21432010c025003a001c7ed800d000a000c175800f002a2d3c2d3825b06b63d341ca814b006a13646b58bdd009e14cc2fe86390c1e18f403c80530866363c01b4007803a00340028003002a0ecc012845f0b4e096c00386e50da63d340a58513006a3724008c4230ad608040084007803a003400a80250e521cf42ac855f0a6e14440038b2d0c1e108c2758077006a370c0e5800a803f01b40238fe2803b039c01240119d0a011c186400980120032007c00900f5003607685ab004a007c0068099001e0084008809104ea009a008c5b70a6614dc00c400f8b560034047806105d20094182809900ba2d642ce8b9d010608042118c99196e1b3436980c90e5a1ca42988da7071607840e98010801b16ac04c8005000600ac0b68001003a00340c48020801b16ac04c8025001e1764002802b02da000c000801d00aa13642fe80e100e6024c7ed856d001a160401184a508be13940978db317b900ae0138002801f03b4007801301e1003e2d58093004a003c06880c31715003e01285ab0132024c1ab816d003a003c010803d050e007c22f80d309b22f7429984f50055003e1ab85fd0a6216ac04c80e105d615b4006820100463a140b1845f01a61b343678dd900c2136439686f3017614541f081490a660e5409986390b023e547b386111b45003617585ab013200942b4856b0b1e108c00f8cb7022601541138dc90e4e1cac39185390a6a1c3437c8741001e011406d800c804b16ac0128015012900762d5809300e6020c00e86e30dce37643c18e851d8e0804018401d8b56010c041809300e63c1482f825b0b4e0714069814d003a020c12d81c50b56010c04980e100e63f6c030803300423cac29d403384b6169c23585a30b5615b42fa806900fe3bec0198ffb01ae05a416682010cda01d45fd401d84b6169c22f82eb0b5600740968c351a12048c06b87810bb21d3402c853f01d212aa012cfdb004a001400183b300fa019a013c0a7002601cc0138029809a00a203ec0af01ca)) (q (ReplayFast.packedGroup 3 0x3e06980190b4e0c4418a81fd0035002e07680070162001c00682eb002a0004005802d012e020c07085fd00aa003c18386cf1bb21bcc05d801104f22b52008c007001a0bac0058015012e000407080830bfa003c18386d30e521b347348055005a3f6c6c7805f1e56012c113400f9fb60804140827d0ad63a24215805f069e3cac09982b4801b0004038400b802a0e7404b800b050209f401d8e9680173b2c13c8438801300547ed8007005a0ecc00280ab00e2018c0014007801a3f6c5a7800f0012001c02080d30c2a16842d3805700f200bc03580ff009217ac25f86270c02098a003c00d000a000c00a83b3004a) (ReplayFast.packedGroup 2 0xe0004055802d000a000c03280090026025c03882eb005213640a580f70d2e1b3401f817a8003002c13a8007001a0054000802d0106021c0078537002e2e4c22f81750ad6108c11387211b2e004200bc7330f0200461b2808f00bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26859 : (runProg 6 (evenMask 217) (s26859,get4 s26859 0) p26859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h84 h102 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4409 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5500 u120 120),Z864,Z864⟩,⟨Z1654,Z6975,Z1654,Z1654⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z268,(R Z4930 u112 112),Z268,Z268⟩,⟨(R u54 Z1089 54),(R (R Z5700 u100 100) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u102 Z1957 102),Z7231,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3422⟩,⟨⟨(R u65 Z431 65),(R Z5056 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z6749 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7461,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3644⟩,⟨⟨Z683,Z5339,Z683,Z683⟩,⟨(R u126 Z1533 126),(R Z6849 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2658,Z7788,Z2658,Z2658⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4473 u100 100) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z909 114),(R (R Z5544 u106 106) u112 112),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1706 u113 113),(R Z7058 u28 28),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z3242⟩,⟨⟨(R u7 Z314 7),(R Z4956 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5787 u106 106) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z7278,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3469⟩,⟨⟨(R u76 Z478 76),Z5221,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1361,(R Z6770 u68 68),Z1361,Z1361⟩,⟨Z2334,Z7550,Z2334,Z2334⟩,Z3707⟩,⟨⟨(R u7 Z719 7),(R (R Z5379 u106 106) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,Z6884,Z1560,Z1560⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4571 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R (R Z5595 u100 100) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z1805 107),Z7138,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3317⟩,⟨⟨(R u71 Z331 71),(R Z4981 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z5866 u120 120) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z7357 u28 28),Z2030,Z2030⟩,Z3521⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5257 u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1392,(R Z6794 u68 68),Z1392,Z1392⟩,⟨(R Z2423 u43 43),Z7668,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3759⟩,⟨⟨Z758,(R Z5416 u120 120),Z758,Z758⟩,⟨Z1588,Z6901,Z1588,Z1588⟩,(R u117 Z2865 117),Z4260⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4666 u112 112) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5645 u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7183,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3357⟩,⟨⟨(R u71 Z364 71),(R (R Z5019 u106 106) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z6731 u68 68),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7427,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3591⟩,⟨⟨Z644,Z5314,Z644,Z644⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6821 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z7749 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3837⟩,⟨⟨(R u76 Z796 76),(R (R Z5451 u100 100) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6933,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4422 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z5507 u120 120),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1658,Z6989,Z1658,Z1658⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u102 Z288 102),Z4939,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1105,(R (R Z5707 u100 100) u124 124),Z1105,Z1105⟩,⟨(R u102 Z1965 102),(R Z7250 u28 28),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z3428⟩,⟨⟨Z447,(R Z5198 u106 106),Z447,Z447⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6753 u68 68),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),Z7471,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3651⟩,⟨⟨Z699,(R Z5345 u112 112),Z699,Z699⟩,⟨(R u126 Z1541 126),(R Z6855 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2662 u113 113),Z7801,(R Z2662 u113 113),(R Z2662 u113 113)⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4486 u100 100) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z5550 u106 106),Z935,Z935⟩,⟨(R u114 (R u102 Z1744 102) 114),Z7075,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,Z3246⟩,⟨⟨(R u71 Z318 71),(R Z4963 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5821 u112 112) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z7297 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3475⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5228 u112 112),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1368,(R Z6779 u68 68),Z1368,Z1368⟩,⟨(R Z2345 u125 125),(R Z7592 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3713⟩,⟨⟨(R u7 Z725 7),Z5392,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1571,Z6888,Z1571,Z1571⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),Z4203⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4583 u106 106) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1005 84),(R (R Z5610 u106 106) u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1821,Z7152,Z1821,Z1821⟩,Z3322⟩,⟨⟨(R u7 Z335 7),Z4990,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z6714 u68 68),Z1182,Z1182⟩,⟨Z2048,Z7377,Z2048,Z2048⟩,Z3547⟩,⟨⟨Z599,(R (R Z5275 u106 106) u124 124),Z599,Z599⟩,⟨(R u76 Z1423 76),(R Z6799 u68 68),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u107 Z2439 107),(R Z7692 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3764⟩,⟨⟨Z773,Z5423,Z773,Z773⟩,⟨Z1592,Z6905,Z1592,Z1592⟩,(R u54 Z2879 54),Z4283⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4703 u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u117 Z1058 117),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1899 102),Z7195,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3375⟩,⟨⟨(R Z386 u68 68),(R Z5033 u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1239 57),(R Z6735 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z7445 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3609⟩,⟨⟨Z650,(R Z5320 u112 112),Z650,Z650⟩,⟨Z1479,(R Z6831 u68 68),Z1479,Z1479⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7754 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3860⟩,⟨⟨Z811,(R (R Z5466 u106 106) u112 112),Z811,Z811⟩,⟨Z1633,Z6939,Z1633,Z1633⟩,(R u121 Z2963 121),(R Z4324 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4432 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z899 114),(R Z5514 u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u1 Z1672 1),(R Z6996 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u102 Z293 102),(R Z4945 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1114,(R Z5767 u106 106),Z1114,Z1114⟩,⟨(R (R u102 Z1975 102) u118 118),Z7260,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3445⟩,⟨⟨Z459,(R Z5205 u120 120),Z459,Z459⟩,⟨(R Z1336 u122 122),(R Z6758 u68 68),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2306,Z7482,Z2306,Z2306⟩,Z3661⟩,⟨⟨Z703,(R Z5355 u100 100),Z703,Z703⟩,⟨(R u126 Z1546 126),(R Z6864 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2671,Z4067⟩⟩,⟨⟨⟨Z35,(R (R Z4504 u100 100) u120 120),Z35,Z35⟩,⟨Z943,(R (R Z5570 u112 112) u124 124),Z943,Z943⟩,⟨Z1771,Z7100,Z1771,Z1771⟩,Z3256⟩,⟨⟨(R u71 Z322 71),(R Z4967 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5836 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z7302,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3498⟩,⟨⟨(R u76 Z525 76),Z5239,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1376,(R Z6784 u68 68),Z1376,Z1376⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7607,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3737⟩,⟨⟨(R u71 Z740 71),(R Z5398 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1579,Z6892,Z1579,Z1579⟩,Z2842,Z4223⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4639 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1014 84),(R Z5616 u106 106),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1828,Z7164,Z1828,Z1828⟩,Z3333⟩,⟨⟨(R u7 Z339 7),(R Z4997 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z6718 u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2054 u38 38),(R Z7401 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3566⟩,⟨⟨Z620,(R Z5289 u120 120),Z620,Z620⟩,⟨(R u76 Z1432 76),(R (R Z6808 u28 28) u68 68),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u107 Z2444 107),(R Z7734 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3818⟩,⟨⟨(R Z780 u12 12),(R Z5431 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1600,Z6912,Z1600,Z1600⟩,Z2885,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4723 u120 120) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z5671 u100 100) u106 106),Z1070,Z1070⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7203,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R (R Z5039 u112 112) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z6740 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7450 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3614⟩,⟨⟨Z654,Z5326,Z654,Z654⟩,⟨Z1487,(R (R Z6840 u28 28) u68 68),Z1487,Z1487⟩,⟨Z2620,(R Z7762 u28 28),Z2620,Z2620⟩,Z3864⟩,⟨⟨(R u1 Z830 1),(R Z5472 u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1638,Z6945,Z1638,Z1638⟩,(R u57 Z3020 57),(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4459 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R (R Z5529 u100 100) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1692 65),Z7020,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3231⟩,⟨⟨(R u7 Z306 7),Z4951,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),(R (R Z5773 u106 106) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1984 7),Z7272,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3452⟩,⟨⟨(R Z464 u12 12),(R Z5210 u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1340 u122 122),(R Z6764 u68 68),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7522 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3686⟩,⟨⟨(R u7 Z710 7),(R (R Z5361 u100 100) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,(R Z6869 u68 68),Z1555,Z1555⟩,(R (R Z2689 u20 20) u50 50),(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4561 u106 106) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R Z5585 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1790 u43 43),Z7121,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z327 71),(R Z4976 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5846 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z7346,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3505⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5251 u100 100) u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1386,(R Z6788 u68 68),Z1386,Z1386⟩,⟨Z2405,(R Z7633 u28 28),Z2405,Z2405⟩,Z3752⟩,⟨⟨(R u71 Z748 71),(R Z5409 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1583,Z6896,Z1583,Z1583⟩,Z2850,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4648,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z5631,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1837,(R Z7178 u28 28),Z1837,Z1837⟩,Z3351⟩,⟨⟨(R u7 Z343 7),(R Z5013 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R Z6723 u68 68),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z7414,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3574⟩,⟨⟨Z631,(R Z5305 u124 124),Z631,Z631⟩,⟨Z1461,(R Z6812 u68 68),Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7741 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3825⟩,⟨⟨(R u76 Z785 76),(R Z5441 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1604,(R Z6922 u28 28),Z1604,Z1604⟩,(R u54 Z2894 54),(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4922,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1080 54),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u102 Z1951 102),(R Z7217 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3390⟩,⟨⟨(R u65 Z424 65),(R Z5049 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R Z6745 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7455,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3619⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5332,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1497 u125 125),(R (R Z6845 u28 28) u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2645,Z7777,Z2645,Z2645⟩,Z3880⟩,⟨⟨(R u65 Z849 65),Z5487,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1642,Z6956,Z1642,Z1642⟩,(R u57 Z3033 57),(R Z4383 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4411 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z5501 u124 124),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1655,(R Z6982 u28 28),Z1655,Z1655⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z269 u38 38),(R Z4935 u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u54 Z1092 54),(R Z5701 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u102 Z1959 102),Z7241,(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3424⟩,⟨⟨Z436,Z5194,Z436,Z436⟩,⟨Z1282,(R Z6750 u68 68),Z1282,Z1282⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7463,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3645⟩,⟨⟨Z684,(R Z5340 u100 100),Z684,Z684⟩,⟨(R u126 Z1535 126),(R Z6851 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2659,Z7789,Z2659,Z2659⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4474 u100 100) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z910 114),(R Z5546 u106 106),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1712,Z7061,Z1712,Z1712⟩,Z3243⟩,⟨⟨(R u7 Z315 7),Z4958,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z5788 u106 106) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z7284,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3470⟩,⟨⟨(R u76 Z480 76),(R Z5223 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1363 u28 28),(R Z6771 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z7581,Z2336,Z2336⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R (R Z5380 u106 106) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,Z6885,Z1564,Z1564⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4191⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4577 u106 106) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1000 84),(R (R Z5596 u100 100) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u107 Z1808 107),Z7140,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3318⟩,⟨⟨(R u71 Z332 71),Z4983,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5868 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2035,(R Z7359 u28 28),Z2035,Z2035⟩,Z3524⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5269 u106 106),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1393,(R Z6795 u68 68),Z1393,Z1393⟩,⟨(R Z2426 u43 43),Z7671,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3760⟩,⟨⟨Z761,(R Z5417 u124 124),Z761,Z761⟩,⟨Z1589,Z6902,Z1589,Z1589⟩,(R u117 Z2866 117),Z4263⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4667 u112 112) u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1049 u53 53),(R (R Z5650 u120 120) u124 124),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1895 u38 38) u53 53),Z7185,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3359⟩,⟨⟨(R u71 Z368 71),(R Z5020 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R Z6732 u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7437,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3593⟩,⟨⟨Z646,(R Z5315 u100 100),Z646,Z646⟩,⟨(R Z1473 u61 61),(R Z6822 u68 68),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2530 u50 50) u53 53),(R Z7751 u28 28),(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3854⟩,⟨⟨Z798,(R (R Z5452 u100 100) u124 124),Z798,Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6935,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4429 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R Z5508 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,(R Z6992 u28 28),Z1659,Z1659⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u102 Z289 102),(R Z4940 u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1107,(R (R Z5761 u106 106) u112 112),Z1107,Z1107⟩,⟨(R u102 Z1968 102),(R Z7251 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z3430⟩,⟨⟨Z450,Z5200,Z450,Z450⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z6754 u28 28) u68 68),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2234 107),Z7472,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3653⟩,⟨⟨Z700,(R Z5349 u120 120),Z700,Z700⟩,⟨(R u126 Z1542 126),(R Z6856 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2663 u113 113),Z7821,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4494 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R Z5563 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u114 (R u102 Z1757 102) 114),Z7077,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,Z3247⟩,⟨⟨(R u71 Z319 71),(R Z4964 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5830 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1998,Z7298,Z1998,Z1998⟩,Z3488⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5233 u124 124),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1369,(R Z6780 u68 68),Z1369,Z1369⟩,⟨(R Z2346 u125 125),Z7598,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3715⟩,⟨⟨(R u71 Z733 71),(R Z5394 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1572,Z6889,Z1572,Z1572⟩,(R u62 (R u54 Z2787 54) 62),(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4622 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z5612 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,Z7153,Z1822,Z1822⟩,Z3326⟩,⟨⟨(R u7 Z336 7),(R (R Z4992 u100 100) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R Z6715 u68 68),Z1184,Z1184⟩,⟨Z2049,Z7378,Z2049,Z2049⟩,Z3550⟩,⟨⟨Z609,(R Z5276 u106 106),Z609,Z609⟩,⟨(R u84 Z1425 84),(R Z6803 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2440 107),Z7698,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3769⟩,⟨⟨Z774,(R Z5424 u112 112),Z774,Z774⟩,⟨Z1594,Z6906,Z1594,Z1594⟩,(R u54 Z2881 54),Z4284⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4704 u124 124),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u117 Z1062 117),(R (R Z5667 u100 100) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z7196,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,Z3376⟩,⟨⟨Z387,(R Z5034 u124 124),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z6737 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7446 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3610⟩,⟨⟨Z651,Z5322,Z651,Z651⟩,⟨Z1481,(R Z6832 u68 68),Z1481,Z1481⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7757 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R Z5468 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,Z6940,Z1634,Z1634⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4442 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R Z5519 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1674 1),Z7002,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z3209 126)⟩,⟨⟨Z294,Z4947,Z294,Z294⟩,⟨(R Z1124 u118 118),(R (R Z5769 u106 106) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1976 102) u118 118),Z7262,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,Z3446⟩,⟨⟨Z460,(R Z5206 u124 124),Z460,Z460⟩,⟨(R Z1337 u122 122),(R Z6759 u68 68),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2310,Z7494,Z2310,Z2310⟩,Z3663⟩,⟨⟨Z704,(R (R Z5356 u100 100) u112 112),Z704,Z704⟩,⟨Z1547,(R Z6866 u68 68),Z1547,Z1547⟩,Z2672,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4506 u100 100) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R Z5571 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1787 u43 43),Z7102,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3257⟩,⟨⟨(R u71 Z324 71),(R Z4969 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5837 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z7308,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3500⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5245 u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1378,(R Z6785 u68 68),Z1378,Z1378⟩,⟨Z2401,Z7612,Z2401,Z2401⟩,Z3739⟩,⟨⟨(R u71 Z742 71),(R (R Z5400 u112 112) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,Z6893,Z1580,Z1580⟩,(R Z2847 u53 53),(R Z4226 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4643 u124 124),Z88,Z88⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5625 u112 112),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1830,Z7165,Z1830,Z1830⟩,Z3337⟩,⟨⟨(R u7 Z340 7),(R (R Z4999 u100 100) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z6719 u68 68),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2055,Z7404,Z2055,Z2055⟩,Z3569⟩,⟨⟨Z621,(R Z5290 u124 124),Z621,Z621⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6809 u68 68),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u107 Z2446 107),(R Z7735 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3821⟩,⟨⟨(R Z781 u12 12),(R Z5433 u106 106),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1601,Z6915,Z1601,Z1601⟩,Z2888,Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4726 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R Z5684 u100 100) u120 120),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z7204,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3385⟩,⟨⟨(R u65 Z418 65),(R (R Z5040 u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z6741 u68 68),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7451 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3615⟩,⟨⟨Z657,Z5327,Z657,Z657⟩,⟨Z1490,(R (R Z6841 u28 28) u68 68),Z1490,Z1490⟩,⟨Z2623,Z7769,Z2623,Z2623⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R Z5481 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,Z6947,Z1639,Z1639⟩,(R u57 Z3022 57),(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4461 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5530 u100 100) u124 124),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u65 Z1694 65),Z7046,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z308 7),Z4952,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),(R (R Z5780 u106 106) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1986 7),Z7273,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3454⟩,⟨⟨(R u76 Z467 76),(R Z5212 u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1341,(R Z6765 u68 68),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7524 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u7 Z713 7),(R Z5362 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,(R Z6875 u68 68),Z1556,Z1556⟩,(R Z2691 u20 20),Z4103⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4562 u106 106) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R Z5586 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1791 u43 43),Z7123,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z328 71),(R Z4977 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z7353 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3506⟩,⟨⟨(R u76 Z578 76),(R Z5253 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1388,(R Z6790 u68 68),Z1388,Z1388⟩,⟨Z2409,Z7636,Z2409,Z2409⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R Z5410 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z6898,Z1584,Z1584⟩,(R u117 Z2862 117),Z4255⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4654 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5636 u112 112) u124 124),Z1023,Z1023⟩,⟨(R Z1839 u44 44),Z7179,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z3352⟩,⟨⟨(R u7 Z344 7),(R (R Z5014 u106 106) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),(R Z6724 u68 68),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2091 57),Z7416,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3575⟩,⟨⟨Z632,(R (R Z5310 u120 120) u124 124),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6813 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7743 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3830⟩,⟨⟨Z787,(R (R Z5444 u100 100) u106 106),Z787,Z787⟩,⟨Z1605,Z6925,Z1605,Z1605⟩,Z2897,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4925 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1082,Z1082⟩,⟨(R u102 Z1952 102),Z7220,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z3412⟩,⟨⟨(R u65 Z427 65),Z5050,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z6746 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7456,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5333 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),(R (R Z6846 u28 28) u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2646,Z7779,Z2646,Z2646⟩,Z3881⟩,⟨⟨(R u65 Z851 65),(R (R Z5491 u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1646,Z6962,Z1646,Z1646⟩,(R u121 Z3055 121),Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4415 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5502,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1656,Z6985,Z1656,Z1656⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z270 u38 38),Z4937,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u54 Z1095 54),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u102 Z1961 102),Z7243,(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3425⟩,⟨⟨Z440,Z5195,Z440,Z440⟩,⟨Z1288,(R Z6751 u68 68),Z1288,Z1288⟩,⟨(R u107 Z2226 107),Z7468,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3647⟩,⟨⟨Z686,(R Z5342 u106 106),Z686,Z686⟩,⟨(R u126 Z1536 126),(R Z6853 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2660 u113 113),Z7790,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4475 u100 100) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5548 u106 106) u120 120),Z917,Z917⟩,⟨Z1714,Z7063,Z1714,Z1714⟩,Z3244⟩,⟨⟨(R u7 Z316 7),(R Z4959 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5818 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z7285,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3471⟩,⟨⟨(R Z491 u106 106),(R Z5225 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1364 u28 28),(R Z6772 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u125 125),(R Z7588 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3710⟩,⟨⟨(R u7 Z722 7),(R Z5381 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,Z6886,Z1566,Z1566⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4195⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4578 u106 106) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z5597 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1814 u100 100),Z7145,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3319⟩,⟨⟨(R u71 Z333 71),(R Z4984 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z5872 u120 120) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2036,Z7367,Z2036,Z2036⟩,Z3545⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5270 u106 106) u112 112),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1421,(R (R Z6796 u28 28) u68 68),Z1421,Z1421⟩,⟨(R Z2427 u43 43),(R Z7689 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3762⟩,⟨⟨Z762,(R Z5419 u100 100),Z762,Z762⟩,⟨Z1590,Z6903,Z1590,Z1590⟩,Z2869,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4670 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u117 Z1053 117),(R Z5652 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1897 u53 53),(R Z7192 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3372⟩,⟨⟨(R u71 Z369 71),(R Z5029 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u120 120),(R Z6733 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7439,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3595⟩,⟨⟨Z647,(R Z5317 u106 106),Z647,Z647⟩,⟨Z1475,(R Z6824 u68 68),Z1475,Z1475⟩,⟨(R u114 Z2602 114),(R Z7752 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3858⟩,⟨⟨(R u76 Z801 76),(R Z5453 u100 100),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6936 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2956 121),Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4430 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z5509 u100 100),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u1 Z1663 1),(R Z6993 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u102 Z291 102),(R Z4942 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,(R (R Z5765 u106 106) u120 120),Z1108,Z1108⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z7252 u28 28),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3441⟩,⟨⟨Z457,(R Z5201 u112 112),Z457,Z457⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6756 u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2241 107),Z7474,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3656⟩,⟨⟨Z701,(R Z5350 u124 124),Z701,Z701⟩,⟨(R u126 Z1544 126),(R Z6858 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2665 u113 113),(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4495 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R Z5564 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z7088,Z1765,Z1765⟩,Z3254⟩,⟨⟨(R u71 Z320 71),Z4965,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5831,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z7300,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3489⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5235 u100 100),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1372,(R Z6782 u68 68),Z1372,Z1372⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7600,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3733⟩,⟨⟨(R u71 Z736 71),(R Z5395 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1574,Z6890,Z1574,Z1574⟩,Z2825,(R Z4213 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4631,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1009 84),(R (R Z5614 u106 106) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1824,Z7156,Z1824,Z1824⟩,Z3327⟩,⟨⟨(R u7 Z337 7),(R Z4994 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R Z6716 u68 68),Z1191,Z1191⟩,⟨(R Z2052 u38 38),Z7381,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3563⟩,⟨⟨Z615,(R Z5285 u112 112),Z615,Z615⟩,⟨(R u76 Z1426 76),(R Z6806 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2441,Z7713,Z2441,Z2441⟩,Z3795⟩,⟨⟨Z778,(R Z5428 u120 120),Z778,Z778⟩,⟨Z1595,Z6908,Z1595,Z1595⟩,(R u54 Z2882 54),(R Z4285 u112 112)⟩⟩,⟨⟨⟨Z194,Z4707,Z194,Z194⟩,⟨(R u117 Z1064 117),(R (R (R Z5669 u100 100) u106 106) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1902 102),Z7197,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3378⟩,⟨⟨(R u1 Z389 1),Z5035,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R (R Z6738 u28 28) u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7447 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3611⟩,⟨⟨Z652,(R Z5324 u120 120),Z652,Z652⟩,⟨Z1484,(R Z6834 u68 68),Z1484,Z1484⟩,⟨Z2613,(R Z7760 u28 28),Z2613,Z2613⟩,Z3862⟩,⟨⟨(R u1 Z817 1),(R (R Z5470 u106 106) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,Z6941,Z1635,Z1635⟩,Z3018,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4451,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R Z5522 u100 100) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1675 1),Z7004,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z304 7),(R Z4949 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5771 u106 106) u112 112) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,Z7265,Z1977,Z1977⟩,Z3449⟩,⟨⟨(R Z461 u12 12),Z5207,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1338 u122 122),(R Z6761 u68 68),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7507,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3665⟩,⟨⟨Z705,(R Z5358 u100 100),Z705,Z705⟩,⟨Z1553,(R Z6867 u68 68),Z1553,Z1553⟩,Z2674,Z4089⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4508 u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R Z5579 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,Z7111,Z1788,Z1788⟩,(R Z3258 u125 125)⟩,⟨⟨(R u71 Z325 71),Z4971,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5844 u112 112) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z7309,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3501⟩,⟨⟨Z531,(R (R Z5248 u100 100) u106 106),Z531,Z531⟩,⟨Z1384,(R Z6786 u68 68),Z1384,Z1384⟩,⟨Z2403,Z7613,Z2403,Z2403⟩,Z3741⟩,⟨⟨(R u71 Z745 71),(R (R Z5401 u112 112) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z6894,Z1581,Z1581⟩,(R Z2848 u53 53),Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4644 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1018 84),(R Z5629 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,Z7166,Z1831,Z1831⟩,Z3339⟩,⟨⟨(R u7 Z341 7),(R (R Z5000 u100 100) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z6720 u68 68),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7406,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3570⟩,⟨⟨Z625,Z5291,Z625,Z625⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6810 u68 68),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2451 u112 112),(R Z7736 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3823⟩,⟨⟨(R Z783 u12 12),Z5435,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1602,Z6916,Z1602,Z1602⟩,(R u54 Z2890 54),(R Z4301 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4727 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R Z5685 u100 100) u124 124),Z1077,Z1077⟩,⟨(R u117 Z1911 117),Z7208,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3386⟩,⟨⟨(R u65 Z421 65),(R Z5041 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z6742 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7452 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3616⟩,⟨⟨Z663,(R Z5328 u100 100),Z663,Z663⟩,⟨(R Z1495 u125 125),(R (R Z6842 u28 28) u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2632,Z7771,Z2632,Z2632⟩,Z3868⟩,⟨⟨(R u65 Z843 65),(R Z5485 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,Z6948,Z1640,Z1640⟩,(R u57 Z3029 57),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4463 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z5531 u100 100),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u65 Z1698 65),Z7048,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4953,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R (R Z5781 u106 106) u124 124),Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z7275,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3456⟩,⟨⟨(R u76 Z469 76),Z5214,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1355,(R Z6766 u68 68),Z1355,Z1355⟩,⟨Z2325,(R Z7526 u28 28),Z2325,Z2325⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R Z5374 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1557,(R Z6876 u68 68),Z1557,Z1557⟩,(R u114 (R u84 Z2696 84) 114),(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4563 u106 106) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5588 u100 100) u106 106),Z969,Z969⟩,⟨(R u107 Z1802 107),(R Z7130 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z329 71),Z4978,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z5851 u112 112) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z7354 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3517⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5255 u100 100) u120 120),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1390,(R Z6791 u68 68),Z1390,Z1390⟩,⟨Z2411,(R Z7645 u28 28),Z2411,Z2411⟩,Z3757⟩,⟨⟨(R u71 Z751 71),Z5411,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z6899,Z1585,Z1585⟩,(R u117 Z2863 117),Z4258⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,(R Z5637 u112 112),Z1034,Z1034⟩,⟨(R Z1844 u44 44),Z7181,(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3353⟩,⟨⟨(R u71 Z362 71),(R Z5016 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),(R Z6726 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2093 57),Z7418,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3579⟩,⟨⟨Z635,(R Z5312 u124 124),Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6816 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7746 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R u76 Z790 76),(R Z5446 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1606,Z6926,Z1606,Z1606⟩,(R u57 Z2940 57),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4927 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1083 54),(R (R Z5692 u100 100) u112 112),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u102 Z1954 102),Z7222,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3413⟩,⟨⟨(R u65 Z428 65),(R (R Z5054 u120 120) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z6747 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7459,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3635⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5337 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R (R Z6847 u28 28) u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2649,Z7780,Z2649,Z2649⟩,Z3882⟩,⟨⟨(R u65 Z854 65),(R (R Z5492 u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,Z6964,Z1652,Z1652⟩,(R u121 (R u107 Z3056 107) 121),(R Z4394 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4419,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5506 u120 120) u124 124),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1657,Z6987,Z1657,Z1657⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z287,Z4938,Z287,Z287⟩,⟨Z1103,(R (R Z5706 u100 100) u120 120),Z1103,Z1103⟩,⟨(R u102 Z1963 102),(R Z7248 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3427⟩,⟨⟨Z446,(R Z5196 u100 100),Z446,Z446⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6752 u68 68),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),Z7469,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3649⟩,⟨⟨Z692,Z5344,Z692,Z692⟩,⟨(R u126 Z1539 126),(R Z6854 u68 68),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2661 u113 113),Z7800,(R Z2661 u113 113),(R Z2661 u113 113)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4482 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R (R Z5549 u106 106) u124 124),Z928,Z928⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z7072 u28 28),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,Z3245⟩,⟨⟨(R u7 Z317 7),Z4961,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5820 u112 112) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z7294,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3472⟩,⟨⟨(R Z514 u12 12),Z5227,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1365 u28 28),(R Z6774 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u125 125),(R Z7590 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3712⟩,⟨⟨(R u7 Z723 7),(R Z5390 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1568,Z6887,Z1568,Z1568⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4199⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4579 u106 106) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1003 84),(R Z5609 u106 106),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1819,Z7147,Z1819,Z1819⟩,Z3321⟩,⟨⟨Z334,(R Z4989 u124 124),Z334,Z334⟩,⟨Z1177,(R Z6713 u68 68),Z1177,Z1177⟩,⟨Z2047,Z7370,Z2047,Z2047⟩,Z3546⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5274 u106 106) u120 120),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u84 Z1422 84),(R Z6797 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2438 107),(R Z7690 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3763⟩,⟨⟨Z768,(R Z5421 u106 106),Z768,Z768⟩,⟨Z1591,Z6904,Z1591,Z1591⟩,(R Z2876 u120 120),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4699 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1056 117),(R (R Z5664 u100 100) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1898 102),Z7193,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3373⟩,⟨⟨(R u71 Z370 71),Z5031,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z6734 u68 68),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z7444 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3596⟩,⟨⟨Z649,Z5319,Z649,Z649⟩,⟨Z1476,(R (R Z6829 u28 28) u68 68),Z1476,Z1476⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7753 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R Z808 u112 112),(R Z5465 u106 106),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6937,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4431 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z897 114),(R Z5511 u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u1 Z1669 1),(R Z6994 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u102 Z292 102),Z4944,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1110,(R (R Z5766 u106 106) u124 124),Z1110,Z1110⟩,⟨(R (R u102 Z1974 102) u118 118),Z7258,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,Z3443⟩,⟨⟨Z458,Z5203,Z458,Z458⟩,⟨Z1320,(R Z6757 u68 68),Z1320,Z1320⟩,⟨Z2295,Z7481,Z2295,Z2295⟩,Z3658⟩,⟨⟨Z702,Z5351,Z702,Z702⟩,⟨(R u126 Z1545 126),(R Z6861 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2666,Z4055⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4502 u100 100) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),(R (R Z5569 u112 112) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,Z7090,Z1768,Z1768⟩,Z3255⟩,⟨⟨(R u71 Z321 71),Z4966,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5835 u120 120) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z7301,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3491⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5237 u106 106),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1375,(R (R Z6783 u28 28) u68 68),Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z7605,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3735⟩,⟨⟨(R u71 Z739 71),Z5396,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1578,(R Z6891 u28 28),Z1578,Z1578⟩,Z2830,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4638 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1011 84),(R (R Z5615 u106 106) u124 124),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1825,Z7158,Z1825,Z1825⟩,Z3328⟩,⟨⟨(R u7 Z338 7),(R (R Z4995 u100 100) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,(R Z6717 u68 68),Z1197,Z1197⟩,⟨(R Z2053 u38 38),Z7399,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3564⟩,⟨⟨Z618,Z5287,Z618,Z618⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6807 u68 68),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2443,(R Z7733 u28 28),Z2443,Z2443⟩,Z3799⟩,⟨⟨(R Z779 u12 12),(R Z5429 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1598,Z6910,Z1598,Z1598⟩,Z2884,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4722 u120 120) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z7201,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R Z5037 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z6739 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7448 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3613⟩,⟨⟨Z653,(R Z5325 u124 124),Z653,Z653⟩,⟨Z1485,(R (R Z6839 u28 28) u68 68),Z1485,Z1485⟩,⟨Z2619,(R Z7761 u28 28),Z2619,Z2619⟩,Z3863⟩,⟨⟨(R u1 Z823 1),(R (R Z5471 u106 106) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z6944,Z1637,Z1637⟩,(R u57 Z3019 57),(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4458 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z5525 u100 100) u112 112),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u65 Z1689 65),Z7017,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3211⟩,⟨⟨(R u7 Z305 7),(R Z4950 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5772 u106 106) u112 112) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),Z7267,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3451⟩,⟨⟨(R Z462 u12 12),Z5208,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1339 u122 122),(R Z6762 u68 68),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7509,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R Z5360 u100 100) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,(R Z6868 u68 68),Z1554,Z1554⟩,Z2683,Z4092⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4510 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z948 84),(R (R Z5584 u120 120) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1789 u43 43),Z7113,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z326 71),(R Z4972 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5845 u112 112) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z7325,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3503⟩,⟨⟨(R u107 Z538 107),(R Z5250 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1385,(R Z6787 u68 68),Z1385,Z1385⟩,⟨Z2404,Z7616,Z2404,Z2404⟩,Z3750⟩,⟨⟨(R u71 Z746 71),(R Z5402 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z6895,Z1582,Z1582⟩,(R Z2849 u53 53),(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4646,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5630 u124 124),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1834,Z7173,Z1834,Z1834⟩,Z3341⟩,⟨⟨(R u7 Z342 7),(R Z5001 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R (R Z6721 u28 28) u68 68),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z7413 u28 28),Z2083,Z2083⟩,Z3572⟩,⟨⟨Z628,(R (R Z5296 u112 112) u124 124),Z628,Z628⟩,⟨Z1447,(R Z6811 u68 68),Z1447,Z1447⟩,⟨Z2463,(R Z7738 u28 28),Z2463,Z2463⟩,Z3824⟩,⟨⟨(R Z784 u12 12),(R Z5436 u112 112),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1603,Z6918,Z1603,Z1603⟩,(R u54 Z2891 54),(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4731 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R Z5686 u100 100),Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z7210,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3388⟩,⟨⟨(R u65 Z422 65),(R Z5048 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z6743 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7454,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3618⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5330 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1496 u125 125),(R (R Z6843 u28 28) u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2644,Z7776,Z2644,Z2644⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R Z5486 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,Z6954,Z1641,Z1641⟩,(R u57 Z3031 57),Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z908 114),(R Z5543 u106 106),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1703 65),Z7050,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z310 7),(R Z4954 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5786 u106 106) u120 120) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z7276,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3458⟩,⟨⟨(R u76 Z477 76),(R Z5220 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z6769 u28 28) u68 68),Z1358,Z1358⟩,⟨Z2330,Z7547,Z2330,Z2330⟩,Z3696⟩,⟨⟨(R u7 Z716 7),(R (R Z5375 u106 106) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,(R Z6877 u68 68),Z1558,Z1558⟩,(R u117 Z2761 117),(R Z4113 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4564 u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R (R Z5591 u100 100) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1803,(R Z7132 u28 28),Z1803,Z1803⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z4979 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R (R Z5852 u112 112) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z7355 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3519⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5256 u100 100) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1391,(R Z6793 u68 68),Z1391,Z1391⟩,⟨Z2415,Z7667,Z2415,Z2415⟩,Z3758⟩,⟨⟨Z754,(R (R Z5415 u120 120) u124 124),Z754,Z754⟩,⟨Z1586,Z6900,Z1586,Z1586⟩,(R u117 Z2864 117),Z4259⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4662 u112 112) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z5644 u120 120),Z1044,Z1044⟩,⟨Z1871,Z7182,Z1871,Z1871⟩,Z3355⟩,⟨⟨(R u71 Z363 71),(R (R Z5018 u106 106) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R Z6729 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),Z7422,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3589⟩,⟨⟨Z641,Z5313,Z641,Z641⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6818 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7748 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u76 Z795 76),(R Z5449 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1614,Z6927,Z1614,Z1614⟩,(R u57 Z2941 57),Z4311⟩⟩,⟨⟨⟨Z247,Z4929,Z247,Z247⟩,⟨Z1088,(R (R Z5699 u100 100) u120 120),Z1088,Z1088⟩,⟨(R u102 Z1955 102),Z7227,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R Z5055 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z6748 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7460,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3642⟩,⟨⟨Z680,(R Z5338 u124 124),Z680,Z680⟩,⟨(R u126 Z1530 126),(R Z6848 u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2657,Z7781,Z2657,Z2657⟩,Z3883⟩,⟨⟨(R Z859 u113 113),(R Z5493 u112 112),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1653,(R Z6972 u28 28),Z1653,Z1653⟩,(R u121 Z3057 121),Z4403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26859 ok26859)
