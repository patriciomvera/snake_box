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
private def s26726 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 810733702350274588) (lf 548869) (lf 548869)) (node (lf 12148170915) (lf 9372062984415078187066) (lf 12148170915) (lf 12148170915)) (lf 999920078253867210) (lf 3522869)) (node (node (lf 115460667555987) (lf 9372062967922403770396) (lf 115460667555987) (lf 115460667555987)) (node (lf 69823216705583) (lf 8486511196778003169364) (lf 69823216705583) (lf 69823216705583)) (lf 61029942616135) (lf 3440993)) (node (node (lf 122058542669978) (lf 7822239241346715402292) (lf 122058542669978) (lf 122058542669978)) (node (lf 56630687883331) (lf 180244) (lf 56630687883331) (lf 56630687883331)) (lf 1728691) (lf 1035922479140667403)) (node (node (lf 12550758563) (lf 864791188845625398) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 104464745218086) (lf 62128917192777) (lf 62128917192777)) (lf 3260675) (lf 126450682888203))) (node (node (node (lf 1409392645) (lf 8043618171436002656284) (lf 1409392645) (lf 1409392645)) (node (lf 12617949348) (lf 8043744292016778559552) (lf 12617949348) (lf 12617949348)) (lf 69825498701915) (lf 3440961)) (node (node (lf 50031738740763) (lf 7822239236948668891180) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866551) (lf 9371954913417183887446) (lf 140200551866551) (lf 140200551866551)) (lf 66528037642343) (lf 3473779)) (node (node (lf 6644129827) (lf 864790089333997620) (lf 6644129827) (lf 6644129827)) (node (lf 1477237857751474246) (lf 262166) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 16712130743) (lf 1008905279020367879)) (node (node (lf 97318390243469) (lf 9371900852629469298742) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 104465416306736) (lf 14295916739) (lf 14295916739)) (lf 3244303) (lf 1117009263874179083))) (node (node (node (lf 1663115) (lf 1008892084880998428) (lf 1663115) (lf 1663115)) (node (lf 1414162721943142426) (lf 981901273039798344) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122610245099727) (lf 3162443)) (node (node (lf 8043618171440365453450) (lf 9150449846254446313516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691421873) (lf 1035951067114553440) (lf 106115691421873) (lf 106115691421873)) (lf 1957999) (lf 3441023)) (node (node (lf 1417381) (lf 8043735278220454035508) (lf 1417381) (lf 1417381)) (node (lf 14027366541) (lf 7010528444612839030810) (lf 14027366541) (lf 14027366541)) (lf 2105565) (lf 1035927976698888203)) (node (node (lf 7449468967) (lf 1116992771199991862) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 122059079008326) (lf 52232641372183) (lf 52232641372183)) (lf 3277083) (lf 1144034160575987723))) (node (node (node (lf 1433759) (lf 9150548916650155622428) (lf 1433759) (lf 1433759)) (node (lf 12685107357) (lf 1144037459110920264) (lf 12685107357) (lf 12685107357)) (lf 193520556818464) (lf 3490133)) (node (node (lf 990895282651873420) (lf 9371900847131911159852) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624729795) (lf 8191048000041778364428) (lf 13624729795) (lf 13624729795)) (lf 7584210993) (lf 85769423388683)) (node (node (lf 1450151) (lf 8486511179185817124916) (lf 1450151) (lf 1450151)) (node (lf 6375989319) (lf 891809487940616224) (lf 6375989319) (lf 6375989319)) (lf 140204310257855) (lf 954868679756480523)) (node (node (lf 11215908654132681342992) (lf 8265096210403906191418) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2040021) (lf 3227943) (lf 7822194192156302082076)))) (node (node (node (node (lf 548875) (lf 7084369465202851627036) (lf 548875) (lf 548875)) (node (lf 12282388627) (lf 1008911876090298432) (lf 12282388627) (lf 12282388627)) (lf 15101305051) (lf 3522871)) (node (node (lf 29139004465157) (lf 810742495758942252) (lf 29139004465157) (lf 29139004465157)) (node (lf 96114251522628260181950494) (lf 1035944470044786772) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 56631493189671) (lf 3228003)) (node (node (lf 53328528777233) (lf 819754095744565300) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023044291) (lf 11140382740) (lf 127008023044291) (lf 127008023044291)) (lf 8121147495) (lf 1116987274916986924)) (node (node (lf 26941055131661) (lf 954863182198407222) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 114360350015526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3449251) (lf 136348770959432))) (node (node (node (lf 4630683653) (lf 9371783744745506291740) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 8265123235300205346880) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825364451415) (lf 3178821)) (node (node (lf 102815008792731) (lf 9371765739143089799212) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551833759) (lf 1117010363386036310) (lf 140200551833759) (lf 140200551833759)) (lf 1621357445551800392) (lf 3408249)) (node (node (lf 11476983971) (lf 8265006135112823734324) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 13556596758) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781975) (lf 98963563118603)) (node (node (lf 846773498580123788) (lf 963870383332311094) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134419) (lf 122057602613296) (lf 14430134419) (lf 14430134419)) (lf 3178773) (lf 1035945568885194763))) (node (node (node (lf 9887652990688889487364) (lf 1144000075715379228) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015911276715) (lf 1117009263874179144) (lf 105015911276715) (lf 105015911276715)) (lf 140202699612319) (lf 3342667)) (node (node (lf 18143888236557) (lf 981879282807144492) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441922748) (lf 1144037459111051360) (lf 140750441922748) (lf 140750441922748)) (lf 69826438291535) (lf 810733698323546123)) (node (node (lf 30239724199971) (lf 9150539922645040398388) (lf 30239724199971) (lf 30239724199971)) (node (lf 114362766885004) (lf 8191147086930162090010) (lf 114362766885004) (lf 114362766885004)) (lf 2089087) (lf 864793387331960843)) (node (node (lf 16040468655) (lf 7822284280641524072506) (lf 16040468655) (lf 16040468655)) (node (lf 14430134471) (lf 122059750096976) (lf 14430134471) (lf 14430134471)) (lf 3440925) (lf 1117015860944044043))) (node (node (node (lf 2214731789) (lf 981870488190664732) (lf 2214731789) (lf 2214731789)) (node (lf 12685058221) (lf 136347495825480) (lf 12685058221) (lf 12685058221)) (lf 17248821471) (lf 3424599)) (node (node (lf 2214846491) (lf 8265123224305089069100) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 7010510422517748121612) (lf 1613893) (lf 1613893)) (lf 7584161873) (lf 810742494416699403)) (node (node (lf 15637815461) (lf 1035926877858742324) (lf 15637815461) (lf 15637815461)) (node (lf 14027448523) (lf 13959299104) (lf 14027448523) (lf 14027448523)) (lf 1153061708849987774) (lf 981890277923356683)) (node (node (lf 12953460911) (lf 9371900854828492554298) (lf 12953460911) (lf 12953460911)) (lf 52232909905995) (lf 3162411) (lf 8486276978811053899804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264961085922410414108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482805) (lf 1144019866924679232) (lf 1482805) (lf 1482805)) (lf 15101305045) (lf 3506491)) (node (node (lf 10182836931262867980292) (lf 8264952087519248678956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117051) (lf 9372062998708729348180) (lf 140200686117051) (lf 140200686117051)) (lf 135805726957799) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 837768491569725492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200178887) (lf 13288128532) (lf 126458200178887) (lf 126458200178887)) (lf 8523800663) (lf 837768496066019380)) (node (node (lf 26941055082509) (lf 100063074910262) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 8191246172719034187814) (lf 5839167571) (lf 5839167571)) (lf 3383707) (lf 981901273039798283))) (node (node (node (lf 1138699) (lf 8043645193033766928412) (lf 1138699) (lf 1138699)) (node (lf 135252682399922) (lf 9371927879724791709760) (lf 135252682399922) (lf 135252682399922)) (lf 105785658228184424395685918) (lf 3211591)) (node (node (lf 120409073885339) (lf 8043618180232095678508) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371810785588751483038) (lf 9150593986731289870426) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 2040041) (lf 3506553)) (node (node (lf 1351717) (lf 963869282075738164) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 15972810774) (lf 1663171) (lf 1663171)) (lf 2039929) (lf 1144013269854748683)) (node (node (lf 3288719403) (lf 9150566945342316298294) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 111063425695806) (lf 1744981) (lf 1744981)) (lf 3211543) (lf 1008926169741606923))) (node (node (node (lf 385041) (lf 8486457122796149047324) (lf 385041) (lf 385041)) (node (lf 855787295844221098) (lf 1117010363385823304) (lf 855787295844221098) (lf 855787295844221098)) (lf 8265145767599913156766) (lf 3244369)) (node (node (lf 1279039888305635340) (lf 1116987273641525292) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1597507) (lf 9372063008604333998182) (lf 1597507) (lf 1597507)) (lf 16040911055) (lf 85771235688476)) (node (node (lf 11745419427) (lf 963869283820683316) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 122056126218266) (lf 1695823) (lf 1695823)) (lf 1720444884563509310) (lf 981886979388424203)) (node (node (lf 12819226791) (lf 954865381221662778) (lf 12819226791) (lf 12819226791)) (node (lf 15101255893) (lf 130856782774366) (lf 15101255893) (lf 15101255893)) (lf 3211553) (lf 1117019160754192486))) (node (node (node (lf 5436088337) (lf 1008892085954936860) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 8486466160781729382484) (lf 1564735) (lf 1564735)) (lf 6913024035) (lf 3440987)) (node (node (lf 2080595991) (lf 9371927868729675431980) (lf 2080595991) (lf 2080595991)) (node (lf 14295802051) (lf 104463000387596) (lf 14295802051) (lf 14295802051)) (lf 13577312605488242360368) (lf 864785690750451723)) (node (node (lf 1400875) (lf 1144013269855240244) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 93469494558756) (lf 13893198023) (lf 13893198023)) (lf 17249067233) (lf 105560632983563)) (node (node (lf 3691421747) (lf 9150548933142830039098) (lf 3691421747) (lf 3691421747)) (lf 1558297154224209946) (lf 3178801) (lf 6862999529118679597084)))) (node (node (node (node (lf 1335443) (lf 9371765730346996776988) (lf 1335443) (lf 1335443)) (node (lf 169328347742228) (lf 8486457142587358347328) (lf 169328347742228) (lf 169328347742228)) (lf 1810589) (lf 3309887)) (node (node (lf 10256777044238822162438) (lf 9371756731943835041836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200686117039) (lf 9371927891819419615318) (lf 140200686117039) (lf 140200686117039)) (lf 1071984270166769830) (lf 3482023)) (node (node (lf 6644080675) (lf 8264979113515059462196) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874311) (lf 84664543035414) (lf 57729796874311) (lf 57729796874311)) (lf 7986667575) (lf 954862082686615563)) (node (node (lf 97318390292621) (lf 8265096208204882935862) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 111062083518506) (lf 5839151123) (lf 5839151123)) (lf 3260685) (lf 1008922874092453972))) (node (node (node (lf 614411) (lf 9371810766343270563868) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 9150620994035402981440) (lf 34638576050203) (lf 34638576050203)) (lf 123710025195679) (lf 3342663)) (node (node (lf 120409073868947) (lf 864785691287486508) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356162593) (lf 9371981937213971415130) (lf 35738356162593) (lf 35738356162593)) (lf 15973564586) (lf 3416479)) (node (node (lf 1315079681447600132) (lf 98963563282484) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 14027415693) (lf 90170288537626) (lf 14027415693) (lf 14027415693)) (lf 25233924200) (lf 100064886849590)) (node (node (lf 3154468903) (lf 9150593966940080570422) (lf 3154468903) (lf 3154468903)) (node (lf 186922681532436) (lf 130854635290686) (lf 186922681532436) (lf 186922681532436)) (lf 3326231) (lf 119854284357643))) (node (node (node (lf 81605370723245044590002182) (lf 8043744272225569259548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 855786745484361882) (lf 1117012562409111624) (lf 855786745484361882) (lf 855786745484361882)) (lf 9371950412022486253726) (lf 3375445)) (node (node (lf 121506572230797) (lf 8265096202707324796972) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 9395421196) (lf 5033746499) (lf 5033746499)) (lf 140203773452463) (lf 981870486713761803)) (node (node (lf 1035927981531652258) (lf 8486484157588052852788) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449747535) (lf 11006148640) (lf 7449747535) (lf 7449747535)) (lf 141304358887615) (lf 1116994970222805003)) (node (node (lf 35737416622125) (lf 1116994970222919738) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843415) (lf 8560289158177139441734) (lf 1843415) (lf 1843415)) (lf 3195173) (lf 1144050653250650123))) (node (node (node (lf 1812127763) (lf 9150620974244193681436) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 8486484175180238897236) (lf 69823350956091) (lf 69823350956091)) (lf 1900708) (lf 3318163)) (node (node (lf 6375858207) (lf 9372062976718496792620) (lf 6375858207) (lf 6375858207)) (node (lf 47833655337027) (lf 122055186694156) (lf 47833655337027) (lf 47833655337027)) (lf 679987) (lf 963864884028997643)) (node (node (lf 11745468587) (lf 8043618185729653817398) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 122056797306916) (lf 16040714439) (lf 16040714439)) (lf 17248821441) (lf 116553870278663)) (node (node (lf 3959873587) (lf 9150593969139103825978) (lf 3959873587) (lf 3959873587)) (lf 122610245066955) (lf 3375413) (lf 7896017197248293535772))))) (node (node (node (node (node (lf 286727) (lf 9150395794262824747036) (lf 286727) (lf 286727)) (node (lf 12148170899) (lf 954868679756546112) (lf 12148170899) (lf 12148170899)) (lf 999920078253867162) (lf 3359031)) (node (node (lf 29139004465171) (lf 6715425585324827770924) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823216672815) (lf 1008922872280514644) (lf 69823216672815) (lf 69823216672815)) (lf 61029942616103) (lf 3490145)) (node (node (lf 35736342749213) (lf 8043600170231632674868) (lf 35736342749213) (lf 35736342749213)) (node (lf 98530627489893313900199942) (lf 10334978068) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16510501042) (lf 94565516541963)) (node (node (lf 6862972516324592599178) (lf 7822284278442500816950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 107763280150566) (lf 53331750363153) (lf 53331750363153)) (lf 3293443) (lf 7516782599))) (node (node (node (lf 2483134469) (lf 8264979100320919928860) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 8486466149786613104704) (lf 1499191) (lf 1499191)) (lf 53332690034719) (lf 3506497)) (node (node (lf 50031738707987) (lf 7896026213243641315372) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551866543) (lf 1035945569556414550) (lf 140200551866543) (lf 140200551866543)) (lf 62129454243913) (lf 3506547)) (node (node (lf 11208532131) (lf 7822284277342989189172) (lf 11208532131) (lf 11208532131)) (node (lf 1477237857751474244) (lf 104457765650454) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 17114783975) (lf 1008905281906409524)) (node (node (lf 103915460010125) (lf 8043744286519220420662) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 108863462883376) (lf 14295916691) (lf 14295916691)) (lf 3260687) (lf 1144030862041055243))) (node (node (node (lf 1155085) (lf 1035913683047874588) (lf 1155085) (lf 1155085)) (node (lf 11584834533905444192282) (lf 1008922871206674504) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 140202699612375) (lf 3195211)) (node (node (lf 8043618172539877081226) (lf 9371810775139363586092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744817) (lf 9150621011627589025888) (lf 141300197744817) (lf 141300197744817)) (lf 69826572574823) (lf 3506559)) (node (node (lf 1482917) (lf 8265096207105371308084) (lf 1482917) (lf 1482917)) (node (lf 14832771213) (lf 7674611231267590848538) (lf 14832771213) (lf 14832771213)) (lf 2105533) (lf 100063074762763)) (node (node (lf 7449600047) (lf 1144014369366868022) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672326) (lf 127556637229126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326235) (lf 1144034161448697946))) (node (node (node (lf 1695903) (lf 9371909845535072895004) (lf 1695903) (lf 1695903)) (node (lf 12953559221) (lf 126451354222664) (lf 12953559221) (lf 12953559221)) (lf 1585320401457250336) (lf 3539285)) (node (node (lf 990895282651873420) (lf 8043744281021662281772) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161600707) (lf 9395503116) (lf 14161600707) (lf 14161600707)) (lf 62129856913489) (lf 1116978477548142603)) (node (node (lf 15637815463) (lf 1008905280094470196) (lf 15637815463) (lf 15637815463)) (node (lf 7449731143) (lf 12751192096) (lf 7449731143) (lf 7449731143)) (lf 140203773386943) (lf 954868683447631936)) (node (node (lf 11216124826914795126800) (lf 8486457139288823463994) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 2040033) (lf 3260711) (lf 7895981168451274506268)))) (node (node (node (node (lf 286739) (lf 819740898920677404) (lf 286739) (lf 286739)) (node (lf 12550824099) (lf 1035933474257174592) (lf 12550824099) (lf 12550824099)) (lf 14832853205) (lf 3359035)) (node (node (lf 46731190509573) (lf 7822230229749414133804) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691405495) (lf 9150621005030519259220) (lf 106115691405495) (lf 106115691405495)) (lf 61029808136231) (lf 3457383)) (node (node (lf 53330676293661) (lf 9150404814656219037748) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661570228418) (lf 11811553300) (lf 117661570228418) (lf 117661570228418)) (lf 8121147479) (lf 1144008871808172043)) (node (node (lf 3288703019) (lf 963870381587365942) (lf 3288703019) (lf 3288703019)) (node (lf 15101206735) (lf 122056931524646) (lf 15101206735) (lf 15101206735)) (lf 3482023) (lf 139646433034251))) (node (node (node (lf 188423) (lf 864776895194464284) (lf 188423) (lf 188423)) (node (lf 11437512780695877238806) (lf 8486484164185122619456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825364451407) (lf 3195205)) (node (node (lf 120407194837147) (lf 7084387488397454164012) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084410014100092207262) (lf 1144031961552912470) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16712016103) (lf 3424633)) (node (node (lf 12013854883) (lf 864790092018352180) (lf 12013854883) (lf 12013854883)) (node (lf 14698537163) (lf 13959299094) (lf 14698537163) (lf 14698537163)) (lf 16577781943) (lf 98965375549492)) (node (node (lf 846771849111306380) (lf 9371909859828724056118) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 127555160834096) (lf 14698569923) (lf 14698569923)) (lf 3195157) (lf 117655261069323))) (node (node (node (lf 11611119757) (lf 7896161312436369653788) (lf 11611119757) (lf 11611119757)) (node (lf 105015911276699) (lf 1144030862041055304) (lf 105015911276699) (lf 105015911276699)) (lf 140202699579599) (lf 3490127)) (node (node (lf 15944730714125) (lf 1008900880974020652) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151792) (lf 9372063005305799114848) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13503521126143398363182) (lf 819740897712504843)) (node (node (lf 10846928735012479320070) (lf 9371900851529957670964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120960239353996) (lf 104463939911706) (lf 120960239353996) (lf 120960239353996)) (lf 69826438225983) (lf 102259413696523)) (node (node (lf 11745452199) (lf 8043645209526441345082) (lf 11745452199) (lf 11745452199)) (node (lf 14967038151) (lf 127557308317776) (lf 14967038151) (lf 14967038151)) (lf 3490077) (lf 1144037459110920203))) (node (node (node (lf 3288473613) (lf 9150566931048665137180) (lf 3288473613) (lf 3288473613)) (node (lf 12685058205) (lf 139646433361992) (lf 12685058205) (lf 12685058205)) (lf 17248821457) (lf 3490135)) (node (node (lf 2214846487) (lf 8486484153190006341676) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 93467883945996) (lf 46734143692867) (lf 46734143692867)) (lf 7584161841) (lf 819749693805658123)) (node (node (lf 1908901) (lf 9150620987438333214772) (lf 1908901) (lf 1908901)) (node (lf 14027448519) (lf 14898937888) (lf 14027448519) (lf 14027448519)) (lf 1153061708313116862) (lf 981890281211904064)) (node (node (lf 12953460909) (lf 8043744288718243676218) (lf 12953460909) (lf 12953460909)) (lf 52232909840411) (lf 3195179) (lf 774704905331245084)))) (node (node (node (node (lf 1204363) (lf 8486322014807327686684) (lf 1204363) (lf 1204363)) (node (lf 169328347856932) (lf 7896161332227578953792) (lf 169328347856932) (lf 169328347856932)) (lf 1843421) (lf 3522875)) (node (node (lf 10182981046450943836164) (lf 8486313016404165951532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 8265123247394833252438) (lf 106115691372719) (lf 106115691372719)) (lf 131407277777095) (lf 3309935)) (node (node (lf 10625756967207516225552) (lf 7822257255745224917044) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035945575865442498) (lf 13959299092) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8523800631) (lf 864790088797028363)) (node (node (lf 3288703013) (lf 1116992771199664182) (lf 3288703013) (lf 3288703013)) (node (lf 6107603027) (lf 8560289140584953397286) (lf 6107603027) (lf 6107603027)) (lf 3178765) (lf 981901276328181844))) (node (node (node (lf 106507) (lf 8265006121918684200988) (lf 106507) (lf 106507)) (node (lf 135252212596902) (lf 8486511185782886891584) (lf 135252212596902) (lf 135252212596902)) (lf 123710025195735) (lf 3227975)) (node (node (lf 102815008776339) (lf 8264979109117012951084) (lf 102815008776339) (lf 102815008776339)) (node (lf 9371810785588483047582) (lf 9371954915616207143002) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040681643) (lf 3539321)) (node (node (lf 29140078338053) (lf 981883680853655604) (lf 29140078338053) (lf 29140078338053)) (node (lf 1794251) (lf 765696601867157530) (lf 1794251) (lf 1794251)) (lf 206716307161192) (lf 1144013270727770164)) (node (node (lf 3288719399) (lf 9371927874227233570870) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647172) (lf 114361960628286) (lf 186922681647172) (lf 186922681647172)) (lf 3227927) (lf 1008926172627337306))) (node (node (node (lf 253963) (lf 954848890426392604) (lf 253963) (lf 253963)) (node (lf 855787295844221082) (lf 1144031961552699464) (lf 855787295844221082) (lf 855787295844221082)) (lf 9371954918371161194654) (lf 3260753)) (node (node (lf 1279038238836817932) (lf 1144008871808401452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 1144050653250650224) (lf 4765294659) (lf 4765294659)) (lf 16040911023) (lf 954848888546885643)) (node (node (lf 12282290339) (lf 9150548929844295155764) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 130852219371546) (lf 5436465227) (lf 5436465227)) (lf 1720444884026638398) (lf 1035930175722176523)) (node (node (lf 16040452263) (lf 963872580610621498) (lf 16040452263) (lf 16040452263)) (node (lf 16711868629) (lf 130857453863016) (lf 16711868629) (lf 16711868629)) (lf 3244321) (lf 1144040757645852683))) (node (node (node (lf 5436219409) (lf 9150593952646429409308) (lf 5436219409) (lf 5436219409)) (node (lf 35738356244535) (lf 963886876006727764) (lf 35738356244535) (lf 35738356244535)) (lf 1594330349826490402) (lf 3490139)) (node (node (lf 4228112411) (lf 9150593961442522431532) (lf 4228112411) (lf 4228112411)) (node (lf 1614019) (lf 108861046964236) (lf 1614019) (lf 1614019)) (lf 974931) (lf 94562832187403)) (node (node (lf 90067113590792198824411146) (lf 9372062981116543303732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 96768029491236) (lf 14966972619) (lf 14966972619)) (lf 17249067201) (lf 1116998268757737479)) (node (node (lf 3959857203) (lf 981886980865081402) (lf 3959857203) (lf 3959857203)) (lf 1558295504352788506) (lf 3211569) (lf 7084360458003596869660)))) (node (node (node (node (lf 1597587) (lf 7084387479601361141788) (lf 1597587) (lf 1597587)) (node (lf 103366241173668) (lf 954868681635692608) (lf 103366241173668) (lf 103366241173668)) (lf 1826911) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 6863008545114027376684) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117023) (lf 8486511197877514797142) (lf 140200686117023) (lf 140200686117023)) (lf 1108013067185733798) (lf 3359091)) (node (node (lf 2886000675) (lf 837768494254080052) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 10334978070) (lf 57729796874309) (lf 57729796874309)) (lf 17114800375) (lf 963869282075574283)) (node (node (lf 103915460059301) (lf 8486457137089800208438) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586627) (lf 114360618450986) (lf 6107586627) (lf 6107586627)) (lf 3293453) (lf 1035944469373550603))) (node (node (node (lf 1155211) (lf 954848888547246108) (lf 1155211) (lf 1155211)) (node (lf 1414164371814629418) (lf 1116998268758130752) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 140202833862871) (lf 3408201)) (node (node (lf 6862900449933387776138) (lf 7822284272944942678060) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 1117012562409291866) (lf 175926223028272) (lf 175926223028272)) (lf 1654954) (lf 3359103)) (node (node (lf 11611185315) (lf 1116991671688036404) (lf 11611185315) (lf 11611185315)) (node (lf 13624713357) (lf 91269800181786) (lf 13624713357) (lf 13624713357)) (lf 17249018103) (lf 963870381587218443)) (node (node (lf 4228243499) (lf 1035927977370370102) (lf 4228243499) (lf 4228243499)) (node (lf 120960574963908) (lf 114362363281476) (lf 120960574963908) (lf 120960574963908)) (lf 3162395) (lf 119856096477274))) (node (node (node (lf 1302667) (lf 8265105201110486532124) (lf 1302667) (lf 1302667)) (node (lf 12953559227) (lf 1144034160575987784) (lf 12953559227) (lf 12953559227)) (lf 1843297) (lf 3391829)) (node (node (lf 103364630364300) (lf 8486457131592242069548) (lf 103364630364300) (lf 103364630364300)) (node (lf 13356277955) (lf 6272586616372495335436) (lf 13356277955) (lf 13356277955)) (lf 1144045712428351662) (lf 981870490002604060)) (node (node (lf 11879637157) (lf 981883682330198068) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 11140382752) (lf 5302214727) (lf 5302214727)) (lf 141304358756543) (lf 1144016568389681163)) (node (node (lf 62126769446959) (lf 1144016568389795898) (lf 62126769446959) (lf 62126769446959)) (node (lf 2040023) (lf 8781650087062056714310) (lf 2040023) (lf 2040023)) (lf 3227941) (lf 6641602571436743295004))) (node (node (node (lf 5570224147) (lf 9371981903129110954012) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956087) (lf 981901274516242516) (lf 69823350956087) (lf 69823350956087)) (lf 1605796) (lf 3342687)) (node (node (lf 12819095707) (lf 6863008549512073887796) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 8191210129628363997196) (lf 47834058006599) (lf 47834058006599)) (lf 1666396739890462770) (lf 981879282806915083)) (node (node (lf 11611234467) (lf 837769593765707830) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 127554355527716) (lf 16040845519) (lf 16040845519)) (lf 1157564758855778496) (lf 116553870278667)) (node (node (lf 3691405347) (lf 9150620990736868098106) (lf 3691405347) (lf 3691405347)) (lf 122610245066907) (lf 3391797) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 155659) (lf 9371756723147742019612) (lf 155659) (lf 155659)) (node (lf 12550856883) (lf 963875879145504832) (lf 12550856883) (lf 12550856883)) (lf 999920078253801626) (lf 3408183)) (node (node (lf 46731190509587) (lf 6862999537914772619308) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823216672799) (lf 9150593983432754987092) (lf 69823216672799) (lf 69823216672799)) (lf 57731273252903) (lf 3514795)) (node (node (lf 53328528793629) (lf 8264961099116549947444) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217785703672605851654) (lf 262164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023543) (lf 1116987273641295879)) (node (node (lf 1417261) (lf 8043645207327418089526) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 108862791794726) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3318163) (lf 7516782603))) (node (node (node (lf 4630618117) (lf 837755300114546716) (lf 4630618117) (lf 4630618117)) (node (lf 34638307581975) (lf 963875880890449984) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701911) (lf 3522881)) (node (node (lf 85231410240267290920763402) (lf 8043600165833586163756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866527) (lf 9150621006130030886998) (lf 140200551866527) (lf 140200551866527)) (lf 66527500755017) (lf 3252619)) (node (node (lf 11476967587) (lf 7896071253637961613364) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 11140382742) (lf 1663051) (lf 1663051)) (lf 17114783959) (lf 1035926877187244043)) (node (node (lf 846773498580123812) (lf 8265105215404137693238) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698602707) (lf 111062486171696) (lf 14698602707) (lf 14698602707)) (lf 3293455) (lf 981902372551442443))) (node (node (node (lf 80999653353768227677749252) (lf 85769423749148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105016045559979) (lf 1035944469373550664) (lf 105016045559979) (lf 105016045559979)) (lf 122610245099679) (lf 3244363)) (node (node (lf 1286173) (lf 954857684640268332) (lf 1286173) (lf 1286173)) (node (lf 106115624304816) (lf 9371981940512506298464) (lf 106115624304816) (lf 106115624304816)) (lf 69826572574799) (lf 3539327)) (node (node (lf 12148121765) (lf 8486457135990288580660) (lf 12148121765) (lf 12148121765)) (node (lf 14832672909) (lf 8191120065332397817882) (lf 14832672909) (lf 14832672909)) (lf 1810621) (lf 1116992771199516683)) (node (node (lf 11879702699) (lf 9372062982216054931510) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 130855172161606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375389) (lf 1035951066443415563))) (node (node (node (lf 1695919) (lf 8265123215508996046876) (lf 1695919) (lf 1695919)) (node (lf 12953559213) (lf 1117019159478976584) (lf 12953559213) (lf 12953559213)) (lf 193520556703776) (lf 3359063)) (node (node (lf 120958896808076) (lf 8486466138791496826924) (lf 120958896808076) (lf 120958896808076)) (node (lf 14161633475) (lf 90169349013516) (lf 14161633475) (lf 14161633475)) (lf 62129856913457) (lf 1116978478823964700)) (node (node (lf 1908903) (lf 9150593965840568942644) (lf 1908903) (lf 1908903)) (node (lf 7449862223) (lf 13288128544) (lf 7449862223) (lf 7449862223)) (lf 1153061708850118878) (lf 963875879145439243)) (node (node (lf 11216124835161333678096) (lf 954865383100809274) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 136354475983060) (lf 3309863) (lf 8043555121041219354652)))) (node (node (node (node (lf 548883) (lf 7822239228152575868956) (lf 548883) (lf 548883)) (node (lf 12550824083) (lf 105560633049152) (lf 12550824083) (lf 12550824083)) (lf 1810651) (lf 3391803)) (node (node (lf 46732801187861) (lf 7896017206044386557996) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405487) (lf 1117009263874408532) (lf 106115691405487) (lf 106115691405487)) (lf 108203214782563847118798918) (lf 3342697)) (node (node (lf 53330676293649) (lf 9371765743541136310324) (lf 53330676293649) (lf 53330676293649)) (node (lf 126457663250626) (lf 12751192084) (lf 126457663250626) (lf 126457663250626)) (lf 8121147447) (lf 819754091852234763)) (node (node (lf 24741897609229) (lf 981884780365283382) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097870) (lf 127554489745446) (lf 15034097870) (lf 15034097870)) (lf 3514795) (lf 139647305891912))) (node (node (node (lf 319495) (lf 7822284264148849655836) (lf 319495) (lf 319495)) (node (lf 104465887019174) (lf 981890279399964736) (lf 104465887019174) (lf 104465887019174)) (lf 69825364418591) (lf 3227973)) (node (node (lf 102814874558611) (lf 837764093523214380) (lf 102814874558611) (lf 102814874558611)) (node (lf 9371810785588751548590) (lf 8486511200076538052698) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1908967) (lf 3449251)) (node (node (lf 12013887651) (lf 9150449850652492824628) (lf 12013887651) (lf 12013887651)) (node (lf 1695947) (lf 14898937878) (lf 1695947) (lf 1695947)) (lf 16577650871) (lf 1116991671687872523)) (node (node (lf 846773498580074636) (lf 8265123229802647207990) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 7453340386469849055280) (lf 14698569875) (lf 14698569875)) (lf 3227925) (lf 1117010363385823243))) (node (node (node (lf 94568470126730) (lf 8043735265026314502172) (lf 94568470126730) (lf 94568470126730)) (node (lf 105015911211163) (lf 1035945568885194824) (lf 105015911211163) (lf 105015911211163)) (lf 140202699579551) (lf 3178833)) (node (node (lf 18143888187405) (lf 1035922479140896812) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441922736) (lf 1117019159479058534) (lf 140750441922736) (lf 140750441922736)) (lf 110621361578709332299202606) (lf 837755296490422283)) (node (node (lf 10847144907794593103878) (lf 8043744285419708792884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120959836651660) (lf 111061009776666) (lf 120959836651660) (lf 120959836651660)) (lf 1720444884563640414) (lf 954865381221548043)) (node (node (lf 12819226795) (lf 8265006138411358617658) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 130855843250256) (lf 122609976631495) (lf 122609976631495)) (lf 3522845) (lf 126451354222603))) (node (node (node (lf 5435957261) (lf 9371927859933582409756) (lf 5435957261) (lf 5435957261)) (node (lf 12684992669) (lf 1144050653250650184) (lf 12684992669) (lf 12684992669)) (lf 1153045214564942032) (lf 3359067)) (node (node (lf 4228128799) (lf 981879284283686956) (lf 4228128799) (lf 4228128799)) (node (lf 11953868501719538221060) (lf 96766418878476) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7583965233) (lf 837764092583575559)) (node (node (lf 1908913) (lf 9371981916323250487348) (lf 1908913) (lf 1908913)) (node (lf 14966989007) (lf 15570108448) (lf 14966989007) (lf 14966989007)) (lf 1148553160883421374) (lf 1008911876090232843)) (node (node (lf 105564995961004) (lf 8486466146488078221370) (lf 105564995961004) (lf 105564995961004)) (lf 1558297154224275530) (lf 3244331) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335435) (lf 819740901605031964) (lf 1335435) (lf 1335435)) (node (lf 169328347856916) (lf 8043735284817523802176) (lf 169328347856916) (lf 169328347856916)) (lf 15101304989) (lf 3244351)) (node (node (lf 10256632915856606773254) (lf 810742498443296812) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 8486484176279750525014) (lf 106115691372703) (lf 106115691372703)) (lf 1108016365787996358) (lf 3342703)) (node (node (lf 2617548835) (lf 7896044232040197341236) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 14898937876) (lf 44535120453701) (lf 44535120453701)) (lf 7986798679) (lf 98960878764043)) (node (node (lf 3288702989) (lf 1144014369366540342) (lf 3288702989) (lf 3288702989)) (node (lf 5704933395) (lf 8781650069469870669862) (lf 5704933395) (lf 5704933395)) (lf 3195149) (lf 1008922871206674439))) (node (node (node (lf 221195) (lf 864776897878818844) (lf 221195) (lf 221195)) (node (lf 135252682399910) (lf 9150593972437638709312) (lf 135252682399910) (lf 135252682399910)) (lf 123710025195727) (lf 3260743)) (node (node (lf 120407194820755) (lf 9150422824656682041388) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371806279240076607646) (lf 1035947768579670106) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1949898) (lf 3187075)) (node (node (lf 10773132750418740527108) (lf 1008905279020531764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698504387) (lf 10335027226) (lf 14698504387) (lf 14698504387)) (lf 206716307161192) (lf 837769590141796363)) (node (node (lf 4228259887) (lf 8486511180285328752694) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647124) (lf 122058542137406) (lf 186922681647124) (lf 186922681647124)) (lf 3277079) (lf 1035947767908483083))) (node (node (node (lf 385035) (lf 9150539909450900865052) (lf 385035) (lf 385035)) (node (lf 855787295844155546) (lf 1035947767908483144) (lf 855787295844155546) (lf 855787295844155546)) (lf 9371954918371161129118) (lf 3293521)) (node (node (lf 1279039888305586188) (lf 7896161321232462676012) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5033730115) (lf 9395404812) (lf 5033730115) (lf 5033730115)) (lf 17114718415) (lf 963856087935844363)) (node (node (lf 12282355879) (lf 9371909858729212428340) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 8191291202118238208026) (lf 5436465223) (lf 5436465223)) (lf 141304358953183) (lf 102262098051079)) (node (node (lf 16040583343) (lf 1008908577555415098) (lf 16040583343) (lf 16040583343)) (node (lf 1761493) (lf 8781695118660283990078) (lf 1761493) (lf 1761493)) (lf 3277089) (lf 136347495825419))) (node (node (node (lf 1543675923) (lf 9371954881531346681884) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 9150548947436481200212) (lf 35738356244527) (lf 35738356244527)) (lf 15637979301) (lf 3539291)) (node (node (lf 4228112407) (lf 9150620983040286703660) (lf 4228112407) (lf 4228112407)) (node (lf 1745093) (lf 111060070252556) (lf 1745093) (lf 1745093)) (lf 974899) (lf 954857684640038919)) (node (node (lf 10994466657705893576714) (lf 837769591081353270) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 104464611000356) (lf 16040714443) (lf 16040714443)) (lf 17249018081) (lf 1116998268757737483)) (node (node (lf 3557187619) (lf 9150566947541339553850) (lf 3557187619) (lf 3557187619)) (lf 12765570287405265141786) (lf 3260721) (lf 810733699665920028)))) (node (node (node (node (lf 1597603) (lf 837755297430192156) (lf 1597603) (lf 1597603)) (node (lf 12617949362) (lf 9150539929242110165056) (lf 12617949362) (lf 12617949362)) (lf 53332690034775) (lf 3375425)) (node (node (lf 1269787) (lf 7084369473998944649260) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 1008923971792142422) (lf 105015911309487) (lf 105015911309487)) (lf 1108016365720617126) (lf 3391859)) (node (node (lf 3422871587) (lf 9150422829054728552500) (lf 3422871587) (lf 3422871587)) (node (lf 12101532530700077023300) (lf 855768595756695574) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16712130791) (lf 981883680853491723)) (node (node (lf 95119232770189) (lf 954863184077553718) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 122057199960106) (lf 14430150867) (lf 14430150867)) (lf 3162383) (lf 116555749425159))) (node (node (node (lf 1269899) (lf 963856087936204828) (lf 1269899) (lf 1269899)) (node (lf 1414164371814629402) (lf 9372062987713613070400) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 140202833862863) (lf 3457353)) (node (node (lf 8043492070650799079562) (lf 7896071249239915102252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028256) (lf 1144034160576168026) (lf 175926223028256) (lf 175926223028256)) (lf 15973564586) (lf 3383707)) (node (node (lf 1351843) (lf 1144013269854912564) (lf 1351843) (lf 1351843)) (node (lf 14832722061) (lf 6494019610548032061466) (lf 14832722061) (lf 14832722061)) (lf 17249018089) (lf 981884780365135883)) (node (node (lf 7449468971) (lf 9150620988537844842550) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 127556503011396) (lf 1761367) (lf 1761367)) (lf 3195163) (lf 1117012562409111563))) (node (node (node (lf 1433739) (lf 8486466129995403804700) (lf 1433739) (lf 1433739)) (node (lf 12685107381) (lf 123152819290184) (lf 12685107381) (lf 12685107381)) (lf 53332689952801) (lf 3424597)) (node (node (lf 120956816408716) (lf 954857686519414828) (lf 120956816408716) (lf 120956816408716)) (node (lf 13624713411) (lf 84671790792716) (lf 13624713411) (lf 13624713411)) (lf 7584211049) (lf 1008892084880637963)) (node (node (lf 1368229) (lf 9150566944242804670516) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 11408850976) (lf 6375989323) (lf 6375989323)) (lf 140204310388959) (lf 105562444988480)) (node (node (lf 35737416605713) (lf 7896161328929044070458) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950549) (lf 8191291228506517274698) (lf 16711950549) (lf 16711950549)) (lf 3309861) (lf 6715389547731715719196))) (node (node (node (lf 12013756563) (lf 1116978477548830748) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 9150566961834990714964) (lf 34638576148527) (lf 34638576148527)) (lf 15570862244) (lf 3375457)) (node (node (lf 14966579355) (lf 7084369478396991160372) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 8191291194421656813580) (lf 56630151028807) (lf 56630151028807)) (lf 2023635) (lf 981879286095626284)) (node (node (lf 12550774955) (lf 9150422830154240180278) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 93469628776486) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 119852807815179)) (node (node (lf 12282405043) (lf 1116994970223247418) (lf 12282405043) (lf 12282405043)) (lf 122610245001371) (lf 3424565) (lf 8264952078723155656732))))) (node (node (node (node (node (lf 286731) (lf 6863008536317934354460) (lf 286731) (lf 286731)) (node (lf 12282388643) (lf 981890277923422272) (lf 12282388643) (lf 12282388643)) (lf 990912328639266970) (lf 3424567)) (node (node (lf 46732801122323) (lf 7084360466799689891884) (lf 46732801122323) (lf 46732801122323)) (node (lf 96114251527134608588390430) (lf 9371954912317672259668) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 61029808365639) (lf 3539297)) (node (node (lf 53330676293663) (lf 8486322028001467220020) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217821735768159698950) (lf 11006148628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523817079) (lf 1116987273641295883)) (node (node (lf 26941055131685) (lf 9150449851752004452406) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540187664) (lf 111061815083046) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3350935) (lf 9329049672))) (node (node (node (lf 2483200005) (lf 9150422815860589019164) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578662) (lf 9150548936441364922432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825498701903) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 9150404810258172526636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833775) (lf 9371981935014948159574) (lf 140200551833775) (lf 140200551833775)) (lf 66528037642313) (lf 3375481)) (node (node (lf 12013838499) (lf 8043645206227906461748) (lf 12013838499) (lf 12013838499)) (node (lf 1486230763019452426) (lf 13288128534) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 17114783927) (lf 98963563118599)) (node (node (lf 792728653582860428) (lf 8486466144289054965814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 114361021104176) (lf 14430134467) (lf 14430134467)) (lf 3326223) (lf 1008923970718318603))) (node (node (node (lf 9887580933094851559428) (lf 1116978477548503068) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399583387) (lf 116555749425224) (lf 103916399583387) (lf 103916399583387)) (lf 140202699612367) (lf 3260747)) (node (node (lf 18143888236565) (lf 963864884029227052) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231151792) (lf 1117015860944175200) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 69826572574767) (lf 774704900767711243)) (node (node (lf 1368103) (lf 954862084565925940) (lf 1368103) (lf 1368103)) (node (lf 120960239354052) (lf 96767358402586) (lf 120960239354052) (lf 120960239354052)) (lf 17181671612) (lf 1144014369366392843)) (node (node (lf 12819243183) (lf 864793387868880954) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419007622332438) (lf 114362765934666) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391773) (lf 123152819290123))) (node (node (node (lf 113261375897738) (lf 8486484144393913319452) (lf 113261375897738) (lf 113261375897738)) (node (lf 12953559197) (lf 1144040757645852744) (lf 12953559197) (lf 12953559197)) (lf 15101321425) (lf 3408215)) (node (node (lf 1302559) (lf 9150548925446248644652) (lf 1302559) (lf 1302559)) (node (lf 945866985711370435) (lf 91268860657676) (lf 945866985711370435) (lf 945866985711370435)) (lf 62129856716849) (lf 1144000075715018763)) (node (node (lf 1450149) (lf 9371954894725486215220) (lf 1450149) (lf 1450149)) (node (lf 100949364644900102929465414) (lf 13556596768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1153061708850118846) (lf 963875882702389312)) (node (node (lf 106114751783085) (lf 9150539925943575281722) (lf 106114751783085) (lf 106114751783085)) (lf 1794139) (lf 3326247) (lf 8264916049926136627228)))) (node (node (node (node (lf 548899) (lf 8043600157037493141532) (lf 548899) (lf 548899)) (node (lf 6863008549520194945170) (lf 1116998268757803072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832853149) (lf 3440955)) (node (node (lf 46732801122309) (lf 8043591158634331406380) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691405471) (lf 1144030862041284692) (lf 106115691405471) (lf 106115691405471)) (lf 108203214755541699262988326) (lf 3244399)) (node (node (lf 10625612834976808796176) (lf 7084387492795500675124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126458200121538) (lf 13153894420) (lf 126458200121538) (lf 126458200121538)) (lf 8523800679) (lf 837768490630152203)) (node (node (lf 3020251173) (lf 1035927976699035702) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 130853024677926) (lf 1728595) (lf 1728595)) (lf 3547567) (lf 963886874261880843))) (node (node (node (lf 581639) (lf 7896071240443822080028) (lf 581639) (lf 581639)) (node (lf 1107989974220161190) (lf 9150566950839874437184) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 105784551419033653416149022) (lf 3162439)) (node (node (lf 120407060603027) (lf 7822257251347178405932) (lf 120407060603027) (lf 120407060603027)) (node (lf 9371810785588751548574) (lf 1008926170815397978) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16712016103) (lf 3473785)) (node (node (lf 801734203301724323) (lf 9371810779537410097204) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14698504387) (lf 15570108438) (lf 14698504387) (lf 14698504387)) (lf 9372063017957162926262) (lf 1116991672963498036)) (node (node (lf 1433647) (lf 981884781841825846) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 108864402407486) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162391) (lf 1144031961552699403))) (node (node (node (lf 139275) (lf 8265096193911231774748) (lf 139275) (lf 139275)) (node (lf 102816351084699) (lf 117655261069384) (lf 102816351084699) (lf 102816351084699)) (lf 9371954918371161194702) (lf 3211601)) (node (node (lf 1279039888305635348) (lf 94565516771372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140750441906352) (lf 1144040757645934694) (lf 140750441906352) (lf 140750441906352)) (lf 17114718439) (lf 864776894657298443)) (node (node (lf 10847144912193109417990) (lf 8486466143189543338036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120960239304844) (lf 114359544709146) (lf 120960239304844) (lf 120960239304844)) (lf 1720444884563640382) (lf 963872580610506763)) (node (node (lf 16040452267) (lf 9150449853951027707962) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 127558247841886) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178785) (lf 1117019159478976523))) (node (node (node (lf 3288604689) (lf 8486511165991677591580) (lf 3288604689) (lf 3288604689)) (node (lf 7084401006900703232156) (lf 8043744303011894837332) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6913024067) (lf 3391835)) (node (node (lf 6375612447) (lf 9150566939844758159404) (lf 6375612447) (lf 6375612447)) (node (lf 1459205866317692932) (lf 8191147079233580695564) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 62129454063665) (lf 837764092583575563)) (node (node (lf 127555161342116) (lf 1116991671688364084) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040730831) (lf 91270471270436) (lf 16040730831) (lf 16040730831)) (lf 17249067257) (lf 1035933474257109003)) (node (node (lf 1466419) (lf 963872582355566650) (lf 1466419) (lf 1466419)) (lf 1558297154224275482) (lf 3309867) (lf 6715425576528734748700)))) (node (node (node (node (lf 1597579) (lf 9150404801462079504412) (lf 1597579) (lf 1597579)) (node (lf 1387137825643986964) (lf 8265096213702441074752) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1810645) (lf 3277119)) (node (node (lf 10256777031044682629126) (lf 9150395803058917769260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 140200686117047) (lf 981902374027870294) (lf 140200686117047) (lf 140200686117047)) (lf 1108016365787996326) (lf 3457393)) (node (node (lf 2885984291) (lf 8043618184630142189620) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 15570108436) (lf 57729259987013) (lf 57729259987013)) (lf 7986798647) (lf 98965375221812)) (node (node (lf 3020201997) (lf 8043735279319965663286) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 96768432144426) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 1008922871206674443))) (node (node (node (lf 352267) (lf 9150449837458353291292) (lf 352267) (lf 352267)) (node (lf 1531963) (lf 1035933474928508992) (lf 1531963) (lf 1531963)) (lf 140202833862875) (lf 3293511)) (node (node (lf 120409073901723) (lf 9371783753541599313964) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581121) (lf 9150621008329054142554) (lf 1581121) (lf 1581121)) (lf 1949866) (lf 3219847)) (node (node (lf 1315075282931302404) (lf 1035926877187407924) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14027415749) (lf 855768595756744730) (lf 14027415749) (lf 14027415749)) (lf 25233924214) (lf 864791188308672523)) (node (node (lf 7449485359) (lf 1008906379606097974) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 127556100358206) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293463) (lf 119854284357639))) (node (node (node (lf 647179) (lf 9371900838335818137628) (lf 647179) (lf 647179)) (node (lf 846779546229620890) (lf 119854284357704) (lf 846779546229620890) (lf 846779546229620890)) (lf 9371954918370892693662) (lf 3342673)) (node (node (lf 103914386186381) (lf 8043735273822407524396) (lf 103914386186381) (lf 103914386186381)) (node (lf 6644342851) (lf 693631310174011404) (lf 6644342851) (lf 6644342851)) (lf 17114718383) (lf 981870486713761799)) (node (node (lf 15503646887) (lf 8265123228703135580212) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 8781650062872800903194) (lf 6376005711) (lf 6376005711)) (lf 141304358887647) (lf 102262098051083)) (node (node (lf 1450033) (lf 102262098165818) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 8560226107782356140102) (lf 16711950551) (lf 16711950551)) (lf 3326241) (lf 139646433361931))) (node (node (node (lf 1812111379) (lf 1035913683719208988) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244511) (lf 8265123246295321624660) (lf 35738356244511) (lf 35738356244511)) (lf 1900740) (lf 3211615)) (node (node (lf 6375596055) (lf 1116987273641852972) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 114358605185036) (lf 1630279) (lf 1630279)) (lf 811059) (lf 954857684640038923)) (node (node (lf 102816082665643) (lf 7822257256844736544822) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 114360215797796) (lf 14966972615) (lf 14966972615)) (lf 17249018049) (lf 1144019866924613643)) (node (node (lf 3557187603) (lf 1008908578629353530) (lf 3557187603) (lf 3557187603)) (lf 122610379350171) (lf 3309873) (lf 7822230220953321111580)))) (node (node (node (node (lf 106663500726410) (lf 7822257242551085383708) (lf 106663500726410) (lf 106663500726410)) (node (lf 12148162724) (lf 9371900858127027437632) (lf 12148162724) (lf 12148162724)) (lf 53332690034767) (lf 3408193)) (node (node (lf 50031738724379) (lf 819749695013699628) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309471) (lf 9150593984532266614870) (lf 105015911309471) (lf 105015911309471)) (lf 1908841) (lf 3424627)) (node (node (lf 6644097059) (lf 9371783757939645825076) (lf 6644097059) (lf 6644097059)) (node (lf 1477237857281687620) (lf 909811792090447894) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 16712130775) (lf 981883684142137396)) (node (node (lf 103915460059277) (lf 9150539923744552026166) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698586323) (lf 7453340383171314171946) (lf 14698586323) (lf 14698586323)) (lf 3211535) (lf 116555749425163))) (node (node (node (lf 1400971) (lf 981870486714122268) (lf 1400971) (lf 1400971)) (node (lf 1414164371814563866) (lf 963886874261880904) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 140202833862815) (lf 3490121)) (node (node (lf 8043618172539944263818) (lf 8043645201829859950636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926222913568) (lf 9372063002007264231514) (lf 175926222913568) (lf 175926222913568)) (lf 925741) (lf 3408255)) (node (node (lf 11611185315) (lf 7896161325630509187124) (lf 11611185315) (lf 11611185315)) (node (lf 14832771269) (lf 93468823470106) (lf 14832771269) (lf 14832771269)) (lf 140754200477928) (lf 1008906378532012043)) (node (node (lf 4228243495) (lf 9371981917422762115126) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 114362497499206) (lf 47834326425623) (lf 47834326425623)) (lf 3244315) (lf 1117012563684425818))) (node (node (node (lf 1695883) (lf 963856089681149980) (lf 1695883) (lf 1695883)) (node (lf 12685107373) (lf 1117015860944044104) (lf 12685107373) (lf 12685107373)) (lf 193520556818512) (lf 3473749)) (node (node (lf 120958896808090) (lf 9150539918246993887276) (lf 120958896808090) (lf 120958896808090)) (node (lf 14161584323) (lf 7453178237092054122508) (lf 14161584323) (lf 14161584323)) (lf 7584211025) (lf 1035913683047514123)) (node (node (lf 15637733541) (lf 9371927873127721943092) (lf 15637733541) (lf 15637733541)) (node (lf 7449731147) (lf 11811553312) (lf 7449731147) (lf 7449731147)) (lf 140204310388927) (lf 954868679756480519)) (node (node (lf 62126769446957) (lf 8043735281518988918842) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843413) (lf 8781695136252470034526) (lf 1843413) (lf 1843413)) (lf 3211559) (lf 774704902646890524))) (node (node (node (lf 14161240211) (lf 1144000075715706908) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705591) (lf 9371927890719907987540) (lf 69823216705591) (lf 69823216705591)) (lf 1892455) (lf 3408225)) (node (node (lf 14966841503) (lf 819754093060210740) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 8781650055176219508748) (lf 56630687899719) (lf 56630687899719)) (lf 2023603) (lf 1008900880973791243)) (node (node (lf 12550791339) (lf 9371783759039157452854) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192783) (lf 96768163708966) (lf 62128917192783) (lf 62128917192783)) (lf 3227907) (lf 123151745351691)) (node (node (lf 12550840499) (lf 1144016568390123578) (lf 12550840499) (lf 12550840499)) (lf 120410684874907) (lf 3506485) (lf 8486313007608072929308))))))
set_option maxRecDepth 524288 in
private def p26726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126019804882eb00dc0ba40a7806a029a182c02f060901160198044864f00e41934303805e0c0a183c02f060d053e016814e812f00ac04b40998056026204ac02b0129011e0198046865300e419446858d5a1a7a334c6ad0cd1181e35686068b8f1ae42e344738d4a11ca2bfc6a50afd176e35285da8b5b1a942d646418d6a33ca313c6b50c81189631386248c27189c30946018c4e18022e6c6270b990d9e34283668d071a1434146738d0a19ca335c6850cd5198634286608c7f1a1431f45cb8d0a172a345c6990d1518f634c863c8b071af42c1461b8c361a52344c61b0d1919ee30d867a8cf319e434945dd8cf217722eac6910ba915f635b857c8c571adc31545d98d6e176227dc6a309f5192e35084fa8b071a6c27d44738d1211ca1b3c64b06cd00462c180108b031604008457f8afe00422bec57d002132760168c9c994b01e40158ca49a0703a46814c5f84ba317a61bc03f186d066e01f819a830700fc0c14c03807e300a5f9c03d17e502f601e80bc817700f405d40c1807a030260bc2e1182d34162b885468bd317a40ba4d03806a01dc06380a481bb15ec2a340db81ba151406d4ceb81e600b41128cea9a03115422b8cff874a101a30cc6790c310b362a08545058d0b1616685430589192630d86488b771ad42dd4ce586de0d2a2f2c01119ca17922d1c07501290536016814c80b3168c02c4cb7996e012267ec80704f6206a67dc1e900cd33de16c8328994f329c02c4c9d83723272318c6310c871adc3214ca980b232a404b459d80b2167435a8cf699f30ae44154cf78c9a0e1a2d3c5a700b133d6139810e99e7167402c4c9f993e053234ec6b90d3a13ea0f2c2b903c9329e653814e8c2f1a4430b4cf18b6616fa651c01100b2328c2be4cef80ca0e32316c6a50c5918e630d8638996f32dc02c459f8b3e01622dec23900b216f40524ced8cae0afa675c079012933a61cb841d07dd05ce01b817299cf09e415d460d8d7e17be35c860c8b3717bc33c859a8343141c2108608809b00ec0d0804c8caf1aac31045878b0e195a672c6790b0516362c6866099c730b42304ce18a0e14d2630c6bf0cdf1ae4337460b98c2182a355c6ad0d5516962d2805899bf19ac34286c28cb71ae432d4c2383e608522f4c5e91846078266ec2bb18d731ac3054cdb98fe084a66cc511084a154266bc1f30425335607d82b499a7180431386b317e133462838ccf8c02189c3598536999b07e413f823c8d771af435d8c829997182c35e86a70a6933261b78066998b07cc66245eb82ea016465185ea998f1ad42f445e18d4a178204dc02b00b232a404d4cc58426315411e4cc38d7a182a660c063056932fe63f85349903320429a45958d6e165234bc69703c532be01b802d023632bc0ba8cbd8bbe32ee35b85ea994f329c2f04cb981d2032402c8047196f167435a8592996b00ec026458780b2161c2d345a18b420162319c6a50c6532ce2f286790c6d32c62c281e2995f046c0a64cad808a07842f9c5950d6e17ca655c04106d2019a2fbc5f700b116ce35285b2995316cc653c6a50b4117de2d18c19012916162c285f68b5f1ad42d745c18d221702652c0f1012918be35a862e8b7b16f4651c6b70b3d178e2e78110817f00f405f45b58b6a1a442f145ab8d6e16aa650c5850bc9327e2f280590b0a169264ec11b02951a5e02c85f10d6a16722c5c58b0d2d2ff65fc85328437050c10d40c3807a030a157c50717f90ab615780610559326e03182b0993314b410382308c130e042538c308b1f163c3044c97842a315662a860a992b0e0422f4c93876a324633085370b1b16343584c8f8b22318a646c507190616462c886ba991708f427c83ee991314242528532990f027c0674c858cc207cc2c685ff0429320e28385509887310c3054c81842a31fe35485fb8d7217ea63ec6a90a6d162635585890c420aea2c8c5910d4e14da63dc391076931e628a82ff078531de07f82b118eb019422b4c738d7616442fc821498e313e410a4c6f8a0e14da636c10b08c131ae2c8861c98d319741da4c678d06163431182bc98cb0e4c1f74c638a261542630c5910c3a0af2301c6bd0c05317e0ff821c98bb117c62dc65b0d7219fa62cc10b057917f62fe82bd0b12188262bc6bb18ab1af42fc4c5383e20852628c40d0a8d1a7e34f84fa989f172432ec6ad0cb919b633686bd0b89313628d8566989701f42814c498ce61a143084c478cb2311635e866c98871af43534c418b12181c1144c3f87861964332c6bd0cc930f62e48c3b8d5a17f261cc2670a8d30de0e68182986b105c17a8346986710341998346986314cc617c45f185b1aac3568680985715bc29f4c298a2609ec1134c2787220eca0cdc1250336060a612c29104a5086e131821a98471ad42f84c2184be095a60fc573183b09942a34c1b8c6a306634885b4824f049c2814c1786e20c2a60ac8f704be27f2609c37b00cd3046209834a981f230412f89ce981b0db41c644538392136a227c45300c6113a605c36b071930261368546980f099c602c4190a8d300e09481829803104c2a34bff80fe037a5fec53517f7153c5fcc6a717ef1af435d4bf58a1614da5f9c07f01792fc6286853697df0e841d1801e97db14dc5f5c4f504252fa60fc827304752f9e09481cb02b12f9620e8be3872e0fb25f0c2ff0639) (q (ReplayFast.packedGroup 6 0x1b7e1d284028aab1b7c341866b0cc2351c3e785550fa636743e283e107b61e043cd46df9aa61e6c3618d470f9e1b7c6cd47018722034c62783b48dbf1c0436f8d470f9e15543e980350066367c69f80d30ede02342bb872504c60f6c16487a904e233626cfcd470f9e15543e985c90b9a1974334868707b61e063d484250722309c3c0845e9aa7351c1f087ce8f6b0ba41d947018e02354c3da47818aaa1f4c28883c3062a1e026cecd4707c61f3a6a9cd470f9e354c6cdc3e30f89354e2aa87d31a8e1f3c01a8039084235bc338866f0cba19a433f845f07c20f6c3cd87810f520e4c6138511062a0f0a380cd530e0136660e682b28f9b073c0cd47018f9a103c07284bf00961c026cbc37b09b53656170830c9b27012c0d64d91896211e26b4c66303e218041094d6188421182693c3331a4d353e21483f49a970e4432d83b29a8f15543e98d4b0d521a9c32d866f17ee351c3e28d4f1b221ed46b0879b1b120ccc1c784bb096a073c26d836f1ad20eca6b0cd610ea5364601a80391a6e0fcc3cd838f0ea5363e1cf83ba9aa309e411f4d479aa200e46a586a90cde00d46c7879b1a6e1ed420685ef0b8e351c6c88d670dbd364601a803301a602343928145044136262068507066610046c484b49b1f15543e98035007235846b787b508161d4a6c6c52d079d362e21284609b13130420d854c9b0f07c413d82289b0b098c2a34d8385ea11ea6c0c60f1876308a6bfc52d046135f60be8c209af7106c2014d7984e2094a6bbc40d1ab135ce2078d729aeb19fc22f4d738162100a6b8c49f08ed35be21083f09ac300d401c838f073e35826b4c2e91865359601a80391a6e31a61c98c690ce1353627c82409a97155463787d295bf19fc340865b0d560ed427985368aab352c2b9876f0ae21f142aa86110b9634fc36f87cd0a8200c401a8039006612fc380804b1a9a1ed419984bb069a2b7c0bd82f3015e007a6a6cd4b0aaa18443398541006a00e46b48d370f361d4e17a83ba8e8335b410a45559a9615c43e2856f0f9e1d042aa87b508861ea4285841b0f9a18243c045559a961d042aa85570f9a00d401b8d69097e1c0428184b703de05f46a64741806a00e46b287b50ea61e6c69b86710d561d023a9cd650f6a1d4c35487408ea735a46a585710f8a1f342b9876f0a8200c401a8039006e171c3378d3f07e633a425f86df09f21ea4380804b0482149417a8753069a140c106820b1ad70cc400f47419aca1ed46b48d4b0ade1f3c5f887410a4e35ac2814d6d89ea14da6b5c035006e07bc1028d4c9ad3352c2b887c50f9a15cc3b785430a8200d401c838f07e619d42e68d3f097e1b7c3808d67809603926b2cd4b0ade1f3c2b887c50ae61dbc2a080311aca0e943d4850b0666101425d84b5039e13546b385c91a7e1b7c05580669acf352c2b78d390f9d35966a585411ab30ccc2004d4b8f9a356433a86131a961f1420984bf0e02151c6a3c035006e097c1348d469ac7097c2a34d6187e61ed26aec657057935666a587c51a9e35646ae87b49abf02340694d5d8f9a352c3e28437097e1c041998547080a1004136825f1a4a13f407d85689ab3352c3e28035007234dc1f9879b072e0f443d44d4f806a00e420484111ab1352e01a80391a9e352c30886731ab9352e6a78d4b08321b7a6a5cd4f006a00e46a5876f1a7e17146228d5d881a105c6acc7b51a6e1e6a6aac2710579352e6a78d4b0a8a0b226a7cd590ea6355436f8035006e151c6a7870104d2307c392876f03e634fc1208d5b998617126acc54704be35426abc17d096d35562a38d5384da35463808d4f897e1f326a6c2410ea5352e01a803704e208fc14887529a9305f41284d478ea61c946a2c1f30481350e0f582c69a8315841294d3f806a00cc69ec10b01a134ee67486711a731aac29b424383f209fc1214d3787260fca69ac1cd049a3352650c5250ad918de01686370c6632842d08007029934ce20684069a630b6c185464b8d16192a022c0cd008934be03580250d3534b622083a5080134ae1fd8bf29a5303d411280949a4f0e9420484330801349605d80bf00fe1002691c1c703d9348617185028b7b00dc0dd85bc9a3f104c1a34ceb844a33ac2da814a826b04d42ee85b69a3b0e4c1f64d1b883a044221dc5250ae210ec2b44d1585620acc1308d149a3315cc2b34d17882e151a68ac20504ad344e14780669a2303fc60946a5822e05d435281369a1f0b4c181461b8c36179a686c111008e16542e84d0986f63422685c1b3090613942654c1383aa304a684c5631971166e0c6859a9a0f07cc11d4cf786d60c2a679c2130bf6187c15d4581812e30642c04cf18c2219cc1f645e38c82178a65cc1d509b532de04b8cf1014d32b665682aa99670de4657c2db061932b60ea8564994f07542ac82b0993f009c09b46bd80f203a42cb85930b3216cc2dd85d5012a02940878223046e0adc155459b8046045c022859b02e917a601b8187022e17a235cc62505791ade16f85028d6b07542ac82b28d5b15c4292843b0ac91a962ed85ec8d471a0c22f469f836608d6035802303221a7a116c22d09fe08d2350ccb3060917a60d885e88d3f00cc656469b806632da34cc02d193d1a560168ca68d2701a465c41e5836a0792348c03919ed168e07585a28d1b06e465740a5806a02920a5c02d0295) (ReplayFast.packedGroup 6 0x11da769c4ab1da53b6608580d488fb12c423e4ed7895611da751c1eb1d453b5628784c30a993b4e28e849497532e9c5af845d1751388e71186a89da30e4c6f44ec1811a3b02767c3b307860c5422f4ecd803e0834765c3a90a053b161c98ec51a6d3b265fb8cd89d8f37a4762cc4707653b0e21086ba9d83042c6298ebf991e0afa2cec0730b393af615f86570a69324e1c88c928cfb311433e4ebb987619c2616c465185a14e275ccd4518aa335a75bc46509da0afa75ac66907851ea6212827902161ea2759c08d0216396463d4c93811a324a758c4ad08f1324e2858c9299e333c463d411f823e2fc2757c60118a53ab63558ce09d5721f40468a8c9b5b130c6d64ea99876314a753c14108f5331613c8cc488fb050423e4ea5828211e2751c14103592c565898b0508ba2c5271bc08d1c6e0ee2750c10b019d3a7e28d85689d3b042c51d4e9b84fe333474cc60d0a9d31c663883b4989f144c62745bd81e616f2686c0691a1903e601680f899d706fc6754e778a1639da609c03b1825012601180489bdb10346f64e9780da011a022c0210089353e1cb8d4e83cb01bc0f2469186b61a4274ac40f1d2939ae07e8e6a817b03f405e4e3f804238fa741c27b18c5168e01585a2984b096c6124e038ae63a0a695c0fd1c05066e0e6819a989b03f46954c038ade31320e5c1cb18053a5605884049d2700d401b8d449d230dec747c1cf00cd3a361bb83cb1a613a2e27f82509d1316345fa4e878a221532742c2910acd3a0e14b8e049a33149468c4e818a56126a73fc501046539f61bd80ff0ac6115273dc4430dbd39e62b885689cef0e441e34e758a2a142c2888ad08edf02343b74e0380fe380a739c115037e052a738c39f08052ff62838bfd0a9939be16d8cf69cdb124c18643ff80fe0ffc0614e6b86e60ff422a4e69866212d2733c17d034939961338e638ae60b22730c199196938262458e089cbf164c31383268bb7165c2ed81369cbb105c1dd4e5b87260eca72cc65b0cfe119272bce490d6139561c783b28b2316442a64d0d80423432729c5890a71394617a83e4817b0ff405e419b848a066a727c0eb00de32a2726c46b071938ce29c83931c65392e1d785029c931a0c2324149857e11943418622812b0084019807501d638fc03485970b2616cc2bf864102920252723c5dd026d391607b83c1012d390e07b80949c8310341a5446b882611aa71fc0cd00d2011a686c0cd1a1938962998e25063d38f624281b300de18dc1838009001e3832235c46b0a8d01260c88048885f10bc33d85b88b0f161c1c44e3b898609ec6d64e399c4a0c7271bc6630c02086271ac50109fe0f3a719c58d076538c608584649c5f05c45f446bb8d763382716c1910d2d38ae2868e29997e314a713c0b1040a094a2c1cccf1845047e35485fb18a5047608f811d0b0518d62c68532800b18d43198c190b42001404b4e258c7e1ac2349c0350d25388e2fd82189c4314e470fc58d184d1d4e20b87529c2b141c2a64dd3866612d2679c1151c1930ae6e9853897bf146c6154bdb84c238525ecc39118f12e562908de0972707c46794b9197b22e4c5c8848117292f665ef8bd909062f6a5efc48509162f7a70ec51d0935386e2a886a38d461b0a70cc2bb1c2f189436247d384da1f4a70ac40f0162037a709c5fb0429384620785469c1f146c2588c2a9c1b06cc34c4e0b822a38260e0814c8c8b18b4322430d86f20c32703c4d10929381629385668bdb15fc2f681749c070fec0614e01996a37fe1308c049a5b10341958d2c996f03c403c80c7196d36fe6ae853899e3197431049ef87b215c4284850b0a0a2a8c4f78a97086e36fa4f7c5090a162a8c28689a91bfe09c415089ef1c02106c2b184f509e633c2700c5710a0a36fa678c4b5096e0c940b88cf1047537fe28585050a122a8c2b884cf0acd37f633680d09bf7096c2a34df98a4615926fbc5090a650e761ce8df58a5a140a60ec5791839371627984f51b8937ce20a846c9be3149c14b8dbc9bdf12ec3e6c7cd096937b6199834c9bd705e425b4de988420fb26f3c26d009606a26f2c27b0579378e28e8de18aee14fa6efc19115d5377620c82671bb715dc2a34dd9808200f420784049baf0b6465144fb89f619841d94dd588320d2a581cb051606032456a4dcd881237326e9c6a90bf6308a6e5cccf0429334e133803b007a372a33cccd3042913361af84cd0cf216926e8c27f055d373e35485fb19ad3736020803d086e10126e5c41501c137261c983b49b8f17fc3308c7a9b8b0ed46e1c2151b8318043314dbf899e15926dec5730ad108a62868228988331043604229845214dc2c786b29b77010401f84ba9b7310841f74db78d0a1b02392c2650e4936d62a282ce9b6717ec0cb82189b6304b42814daf8cde19fc23040f9837e03e42d04dad8a1e153a6d5c379062136a609281828d771aec3534da79b3a019c01e82569b4b35745f84da398c20fba6d0c3eb0651367e2ba85469b3b00fc0e680669b37187c15e4ca9805632a26cac5710ac917ce295850283c701242f981e29acf0f2c6a9c3770621351e1b88d9484d707f4135821c855703ec12681cd0555323e61d8620989f09fc64747d38832359a3e7c27105911dbe1c8876e8f8b10943d4ccd90f3711843c0c6830d851dbe66c83b50cba1b02392c1eb059d))) (q (q (ReplayFast.packedGroup 6 0x5c40d3505f811a308a82ec2690a8d416e2858c7ca0b310fc2365057987a308a6aecd5d0a69415614d829900cd414e21b846c9eff096c7bf4fc59f8a40b2828c42118c5413e25b81cb0939413601d804106993e5e01e8041080d3b2e8138eca9a2b0bd423b405d84c200f401f805b00ba34547cb504b875202027b6c52b02ae3db2824c13d02a6081c097504782a604ba822c233046205541584e758a0e39d2821c13f08f1410600f80ad1f0d40fe1d382e6a07b08147ec4fb78a5a3eda81dc9431cb6255a6bcc4211af140e613c8ef119ad10ce21986dea06f061c15d4ddf830e341a5cbc03d007e095a072c54301c92dc65cb8ddf16e1030e0618182a05f0104817445588aa39ac81ac0ff04a540ce13d82791135401613c823c9beb409c6fa4fab89fa3eaa7fdc4991ff6305a057c0af200937d61d28df4a06307140e484b69d2f07140c14b7597422bc40c88b74804b009474b502f85ba007a7f9c075012d17f62fe82129ceb39d47f94d878a26361a816c279057940ae0558402a04714ac8138502a02b4054811502984f225d2765c52d1d95409e1039026a01b0e9480650278412007a5fdc50717f516462838590a04b13cc1d95023939e09fc4c3502184f21544306823ea03f14b41d482090a0540761cb842918f13dc62fd8f709bab012c6ea501b8a0208ba6c6cd8d07c93a6613c8e99047d406613c823aa02f272413f8982a02b09ec13c897ca02726844f48be9143d154e13c823b0c1a154a4eec9dd0852277a808c6070d8138762558e1ca01f10641a6500d881e1002805ccd704f23bf2804cdcf19c1401e13c8daca00b0eb4201500382fa4006136804b028206aa7ffc55f0a05344e1468d129ffb105460e4ffb8a52125a7fcc5070a1a270a7fbc0b1080d3fd627385869fe7143c5524ff182a608ca7f7c41504c234127f6c2db061d3e467c885329fd70e4c1c88a969fd315e46c24fe784f60aea7f2c393072228827f1c51119be15327f0ce170a9d368e2888429072e368c2a64fdf84c20a9405482529e9b0e4c7a64fdd8716019a7edc65907690bc617883ba99bf337c1e24d798d521a9c3378bf71af20fba0e8c1d503a21262342c1f10a261a127ecc52d04653f5e2108db918c2318a7eac6270b253f4e22585649fa337041db4fb59f6a17e27acc3971eb20fba7e7c2711f9b14441cb84291b4615427e5c09d01bd1e6e3cd85509f9310842128a969f8f3a0c62b8f369f8b323c10a4f599eb20f127e1c37308a13f0600e83ae9f7f10742304f95803a3e525fdcbfb0a6d34ee2858d3a9f7b148c2b34fbb874e3c8a7dccd7507d93ede1d385029f6b31141f74fb398ba396a7d8c4251da93ebe20d83ce9b33095c6cc82529f5b143c5264fab874a3db2314c62905dd3ea61f78fa7883615a27d2c41b1c293e8e2928f7c9f4310846ba8de89f3f14346488e5a985f30bc29b4db9872636e27cec2f308f5266e286850913353e6e289854e9f332ac41c98a849f2f00f47c34f9580320ebc7bd4f939f0609427c8c5070a1a14244df4f8f827a11ea7c6cce9083a35d27c5c37306ea3ce233ec45f0cfa0fc27c4c935094e258a784cce11e113e1e1298255007e3e0a7c2c03d007e09527c1c20b1f03083400f4f7f85220b227bec573052215a27bdc20b0a053de620e8d7517c93dde0b4847a9eeb10943518e149ee714ac0ab84ad092d3dc60f782129c3338642a74e8788523a1a7b7c4291c293db624d84971ed70de41854f699e0609ec70c4f67884a2ff27b2c4290a993d8e04e83f29e3b0e5c78e4f61895e14fa6f1c4af1bc53d7e10282a104a53d7610282a104a13b1e1c98ec69eb7187c15f4f598cd219c279cc56f1e713d5e63f82189eab09ec66c439d840a0e7275ec10b1d793d4e09e84789ea314a42814d79990602746bc4f4f840a14842814f4d872e23522c4c5890a693d2e6178ce09e93081412c4f4784f62e4a04ac02d01293c8679085329e8b05c40d54edd82163b726e1cdc307713d0e212854c9e8314841174f3f85fe129429b86af0d161232767c509120d19ae341866b0cc214441c884251d9d3cf609884789dd30e447748c529e77140c1748e5499b7336c5f84f398a36159279bc1f104250b9617285029bb7096c6ed4f35811a3baa799c1f11e593cc60eb81a49dd737147754edd84f63b72797c08d1b8a388a796c13104253cae1d680b908053ca602181ac9d5f02347574f278542149c2b446b98d721b12792c14103493a2e745856899b707c466d4d5b9abe356c7494d65811a3592380c08d0e013c8e29285029e431aa43378be49c47388c29b4f1f89c20aea63fcc7f0a713c7621483ec9e37018c1594f198c1e141c69c4f1784ca376a78ac10b1e270e042324e9f8ade3a7a788c10b1e1f09ec6d24f0d813e35120e6c1cd01f60ac26bac66f1ae93c2e04e8d449e1337dc4b640c38032030a783c26d00963a8a676cced0a6d3c1627c82129e07144c13d854e9dff0a8477f4f018ae6159277fc5270ad93bf662a8d069df709e46708c431a0d3be66248d369def308c63f8ce09d5b128476a8ead0d813bd61748ea69de712846fb4ef198ae153a777c4a70a653bb626184a1055d3bae29b8c718d5217ec32d8c709dd337041da4ee782623b96174847a9dc72f946238c7a892b12b424a4ee182623b7e66d85389dbb17f46294edb895a) (ReplayFast.packedGroup 6 0x2a6428284ad0612409c283850d13661414119511f8a1614242678aad07b22a5288ec41d1555446e5578fc915790b2612d82c89f8703f47e1511989fa1404118511784ce0b22163c577172a3d040b182c6a22b0f2c1bb9108a227023464283b8a223428c887c4c1221b05c425b469780de1a5a885c1311b05442607f8456a20f05f425d5105866612ea881c541196a0d32880c1411d61032658d80c915b108d606682348bcb01d411285e4829f08942d185b5029d43fe13382ca80030d5c03683eb014e170c2e086490b320ca4000804681cb150407250fd89b60dd425d50fb88ba10c287ccdbb00cd32be2498caf08f539b616d8e6ca1ef0dcc03346378b3e0c1e3218328801f18dc0078306a1eb0db42338450a1e708940a550f18aba140a1fcc45907f20ff4839430383923322002c005060543be18a8d0ea1db0f641c650eb86a60b54193459d89ce1672076c0ed036a1902346c6b7003d002e005814a8c37061c346414d8c360532819cd8120d92c0e2488502915711745ae48a9a12a2c0a44ec8a9113a22ac13f88c2915340cc4548273116d308612f8c20a1d3287441b808d125940ae207902aa1cf10641a34d1ba12a2c1260cc0750bed025e0788c190b82175404b8d1b014d43966548005001b00341814c21984203ec12850e38a06092425d502980fa02ea7d6c27b205133d64d089e904e6287a652c5111f5916ee03c85970b2616642d985bb0baa329467a80a4a1c3042c6434259808200fc01e825504b21514280840698872fc46218be8a1bf105c17a904ca1bb10546824de59bca3a0a86dc03b007e150c0d550d998920fca25ec041007e12f27e2c1f31f89375e1ad8dd6a1af08e415d50d5807e00f41028c209e9300fc01e82a11e91434e2b790b0a1a300fc01e90ce9a8709946a150cf84b60952606c4671819433600d83ab086b34cc70584008173007c05c8f8686570cac21a8400a19704fc6c150c98282360a863c24f0a053f8613c8fe1205907de0fb8083042943161ba8cb8a187106c6bb50c1865a12d285fc07501ee025a65fc50d197e3cda0fec1fd10e9290e521808d108142f62ca80469abb14346ae50bb90e6023454250b9971a2cbc1128bb6a16f133c25b4f3184e62fa415d81711e6142d61e58c16a167133c7014ecb9d96007a858c5210a7d3a561998e94a15f14942268568a15b0dec1b984b4a06b03f481a44978a46133c24b50ab863a18ec72d4c958ad2106c64a50a983ea0852853c1b100b108d615c81b50469005600e801504c23e4a852c4211c2930c6285841d1861337e1c8851119b2109466f464585aa0c9c32282ee987f309c1c88c3ea14709fc0fc823aa13305f412a825100fa02f425d5095a146425484c50a3819a4262850cbaf090a2e020a7c1bf029d406e27e901a8b4f03b403885a6a13f0dac1884cdd97d209cc66e509d82ae05ba70bc57320aa15a26f2ce171bc9426e24d84daa1332b8c0638adca12b032c59a45db804606442ed80488beb17542fa50939b62060a848c0fb049a3492847cdb1186d2c760768b1c9e670b641ad83049d47234425f8a689d131434285898a9c7307e411e4e0b81fa02ea56dc037006a2b6a34cc01d0036083c35b46898192008c02345e7895611e2189c37105c20c4a254c4831c16179c34484a8801f00240078698899712fc2654dd186ca0d6422f422b805600b41154db7881210dc20144c5898a109c2a648719d12309a3fec13119b50c26184849a8fcf36dc2a8464b898612846e842cd8c96123210dce390a6507f6419908f0d5217ec0fe84b1172a378440884ff043611e479987fc83fb07f4438883310460b3425f87e703d63822166c141212507f6419909510e6423c35485fb03fa0abc1668ea310e10b360988143212107f6419908f0d5217ec13f881103fa1ff466b813110e23a8c16684bf04ca1f9a751c4c31d6221ba166c833211e1aa42fd827f102207f43fe8cd7026221c40f9887304e21a9c5fb865b0bde385420d84bf0fce07ac75182cd034a05c4120809d08f6360c174833b109e101472d886483fb098c0fe5097866a100284ac87310e2129c420508f90e2423c849c4bf0fcd424666b87fca11f07ac1328141034a422c4398ce1211b127c23c508b9bc612c45ca8be702dd387e70f8c6ea113122c2418bc29883144c6208c62a10f0d6c16c8302a10b01dc07480a6a0eb41d430f4e71881639c27d3cfa708c118ee32d863aa107371c611508184e23e9a671cce317e941fe13a82baa0fb06e40c786a4987b314c61e80cea0f717bc30f902c9a8313fc27e80b11ae609846a04ee59dca396a83cc27320d90f1603982be873301d41cc83c4a0ef098412946a186c6045435050758bde41b2839c3331a6541c604f8ce8a0d704c4835506f811a314a03dc07b00ea0ed2836c1f3047941ae7728c26a0d30e441e15067813a3332832c08d0771418e20585469ce707e413982269a93097c6a4421d84d207f60fe821c8bcb04542f28e729d470994751500f8aee0b227bfc5731efd3fde025900e9ccf103c7fb4c1381fe304a704c25f1ccd01260358048808b01a40224433881210ca057c40f015d133601c84cc8bef00ac2fb400580560012350c48b0d4238227adc0eb1fe53afe75f8c229b6706546d98f5a83cf079c03350538ae2102482944d98a4613642b350618262)) (q (ReplayFast.packedGroup 6 0xaf432b8ce0974305c45d04d59813e31ce0468c7299fb134c25a4c83813e3ed461148fb813e320a403c8fb100e02344bb4c97923e20a404689e8946328c44978a1f2292310241cc80919f9206609d801e8beb01bc0f085f50225202640c883904fe2022646c3530d351d0615e861f0c4217ec3558740990b372404f86590cc2330c3588d6d047931066428dc897733bac4e44ba183ae069a5afc2731c71206613c82731031261e085902c8b6f2ecc5d084e7177110be4c3844504be09b421785b70a5a1514132904520520ccc67f49c59e3245c24c3c545074a3562402d14918de43a22dbc5450a863c8a217c25f04ca15142a1842f08862d7c73d442f87aa09b4134825f04ca061476e8987100a10bc1398279103233d40468eeb138a11f688982e908f910be1ec8d7b130e0614132825f04d209b41ea8edd085e16dc6208999192e0f6c5424c4184da0f544c38d7b085e16dc0c2826504be09a476e810b101a0f6c64b88548b6f2a1c0858856885f35ec4028987030a099412f826904da0f5476e83e7077a10bc1ed85b7011a042c7758aca8b6f07cc44088191dd608a45f88cb722b110be6bd8805130e0614132825f04d209b41ea8edd074a0f9c1de8545085e042c08681070b6e41b404e8403083631041ed8c8d102d16de0c2826504be09a413683d51dba20140f98987077a183c35585b707b631bc40b45b78bde187c30986c50c1e181c61d8d8718523c0c10a82bb1fe6070427085b6885f07cc1f383bd1bca310420d80ef0dbe027483c860f0c2630ec30386c5042a361c7818365085d3796408808d1dd60f6c4dc4d7b830a099412f826904da0f5476e880503e6261c1d283e7077a151415e861f0c4617ec2f78683042a41b404e84330806106c2308d7b011a21d462088109af72a1c6208998900b261c0c2826504be09a413683d51dba201448687ef07b2241408583db22be242a402c987030a099412f826904da0f5476e82731af6369464b880502160f644b34d7b84d235ec1ed89729af7261c0c2826504be09a413683d51dba07e42a283db07b22594401810b1bca106c36f809d20f640124c3c26504d2261c6bd83db125935ee1348265130e23f4497818504be09b41ea8edd192f144c13f8545191a14dc20d86a90dbe17bc8334c73a0ae453251ec4b11d49261e0c2826504be09a413683d51dba07cc1ed8d7b147a261c8749015192e106c6394c9784ca0f54136826921d2261c0f985450dbe027464b8e389af709940c2825f04d209b41ea8edd0a8a0e946bd88091e6a260a6bdc50d0a6e160c35486a7229217bc5fb827f199a35ec6314edd9dba2724487881b011a0f6c7758c0e9dbb0f6476e891f0fe2246447d827b021636941ed891c9dbb0e941ed8f111dba023486188289dbb3bac4fc8edd14013c467888976a187201c413827b2186323276ed17b03e2144c76e8dcb104d45ee4bb8eeb12f93c464f489e7103e3c444f050cd93ca2094046891a988309cc0fc8c411d053aa603e843498e731cc6314cb19d5217222dbccb10b6d2d7e292856901f632b2571c1bf03762df2024cb5f16422d8c5ad8b5915c6045402490cc9d3b2b1c74e887ca2f32f9c0ac81d3096d33160988cc4a2ef031c81651759b82085a8b9c27919193c8e1d284431cf614942b48f2301f640a26bdc09d1af545c613c906ca2df01f4060516d872e10a41e1516b84fe33628b4c27f18c5459e60b8f6b0969459628685071355086e2538381043543ce25f88e8a19b06fc8794f438a223d0a197c32f2199426612f90988d1301a434450ef86aa43ba356c45b0d590bc620b82f0a2c710241955085818e421273ac5491ce9017600b805c95b700cc56d445586e61152820c26120813f0e10482329e7f142c79f4fab87563eaa747c2070be510be2178ff29a5312d425d83791d1d17861fe8fc2801716cc2f0800b1a514586130826d1d2d38b60358e2c858703ec6ce42c185820b0c2a34e7f89fa39fa8afd02d0cae31ba8aec45f07da0df419290e68293042c0a44f7d884a386a720c0d71c813d2e3038226984b137c7a543fb8a0213f47be83fb1849456e2068c1ea2b31aa42f78e38a2af108470d4de5821637928aac4131a09454e1c98fcb07dd45460ab822ca29f09cc71c80c71b4918d631a8e5a9e4b09940f58f24972b12ac5ca514d811a033a8a5cabd013e21fa2efc36f071901262ef85950091452650f808d1071451e26784b4a28b12ec25a81cf09b517ae01b85eaa287051c0eb816ea2830604097513f83e6085a89ec4b1172914f629e8546934709c44d1513b83f21a7289cc443226f0e946bb4c4198821afc36285fb0bde1894611902d196e401289acdcf18dd44ce13c8cd8a263441423d8ded033a32d2641cc83225f1afc645c5ef0cde322a896c0bb018203f42004189808606245b84d219a420c2a812d0250a6d44ae2bc8dfa995b32b42b4512984e609fc5084da186ba36826ebc0391bad449e0a98fd8a24b0554149822c938b40544e24daf884236bc1f7512389760cec0d5502b887240aa890c01d0306073c7344d2b849a34aa88fc17d04be06aa62bcf3718ae3c0a184c6ad0a122ab4184850d1ee626b24d1c17104751ab6286850b223e0c2435689a30a123dcc54a511f8612141c28689b30a123dcc55c4309a23e141c2848ab90a1a26cc0ab87c30a16) (ReplayFast.packedGroup 6 0x241c2508908808b0f540224105a0da0904138861508620fc2022c265008a02140d889830a5a04842178a1504da20b404f876304be04141c784f30b52109c28182dd204d16a625d8def08f205c424f8ccb1a890416132804504da06c404289830a5a04842178a15105a027c1ec8a1704be150c80f8427018216a433f86a90cee152408286110ce60fbc20d8565099e286c7798a188c2b0c94143c1710975041604f875f0ec207cc836824104e206ec218845f08c201c408280cd050e185430b85b300b2168c1a98ad706762c7a33bc53104da09a413288048bdb127c75245a98bde19bc83683ef04e210c620d84210ad2287a213c47b08ee04c424f80a683630994217826d008a02340d88830843710c435440a79b9e14e2049c2790cad01de0bd84ba808b04840f9842f04da011403b808d010e086c2d4827922be45cc6378427138a024c083810d0d521acc01a80a70dae17bc31285c10476429c67345a9909221b42f684a5220221ea10dc26d00ee0234022842f024207cc04285a9101e20fc04185391dbe1aa409885ef03c610bc13688670a1214e4354865b107e0f641ea853108f60ba41d98869071e182410d841b05ee36322d4c0770363023409081f3036217b2218c65b1dc9078e2a184cf1c0a268c25b41b1810609b442284a102eb4404421408384da129c252910110ed01de02283d5024210bc1368083109a20ec049885700ee129c4294093884245ca03bc0450a721acc31286b10d061aa42f7812103e63b7c013826d07aa0214041880d107606140f1827120da08ec15d8077022e06c404985a9198e05d20f1c52d04da150c64a8852811314e435886830a8636fc84084608107011421783d5024202142a1810b22be020c4cb8a7f148214b404485391b7e1ac413886831f4d02262538a7a81070484022810b22be020c044842f04da0f5404282690a86061404f871104e209d413b843103c626243bd87791ab214b42b4841b0fe228c415f881b1a79078e085809f0e2209d4253867719ae17fc2fd85cb0c3e34f415f806b03c519de085809f0e2209d4138915f03e6150c33b85370a0a204433f8461083615a454748118bde1a941204677821607cc35486b30b8e17bc3128d3d04820afc08b85da8863042c0f985391dbe1aa435981310b8e17bc3128d3d04820afc0218ba0808b0f5409083d9085e09b4022843114ee027c427443187b20f541368a43085e04840f9808d10ca10c42f6c5390d52196c72d8ee71dbd10c6252910110dd01161ec83d504da290c2178121010a0ef42a189c5008a09c4218808d1022219443a852d072615a420d83ef0ce230ec3558cd70a72175e098908c886304841de842f07b20f541368a43008a09d413889c5010a097c2a1884f13322a1c04480830a5a42bc70280bf0bda0ae41168161168d01164e2818520da1c4430786110bde1aac2e586730c3e14dc64482bb09e60c2403783ef07e603bc1ae84310cee19ec2ca85d7008a04446af9101150117b60c2842f07b209b453b87950f2e213c04f85430ad2106c51881f301a2010c61682bf0c3e17ec2f7866f0bd930b62a18569083609b41ec884f085e29dc04f8c2d1a8a183c30886ab0ce60fbc2798535099e13ac2528ac0985b075c0b881a70262335c2fc8601188a1acc1f784f30a6a13ac5414a3183e617242e28c3b188a330c2f6ccd707de09041cd81170bd9206e0eb841b04da20ec2178a41013e07cc021881b08c619fc2fd85ef19ae4184120481b89da291a3f8c10b0c3e188c2e3866f0d0634f41f8846300da3232388d075057909f6296856882430f5409042298702129c616412184ca097c134826d024210bc1ec80850a86201c296822912321fc448b891302160e4c13e82e90766198c32d86250cfe31b46b0841b123e0b5e6aa856884fb09a412f822904da0214403826904be1c4480f847b027e35ac6f742298452097c217826d011a20841c9881d04be09b413490cd094e14e40a08f188453097c136826504d20484866825f04da207c1ec89e1021644044e889e30702395c779408584fa0ec4132825f04d209b4042812107b2150c16b808d0452246216bc42f04be09b413488210fe239ec7cf427d84be09b4042827d07aa207a13ec26504be09a4136808502420f642a183d513c208a6085822317e2369478786b104e2325c34190af0a4a31b420d8cac8243206c487808d07aa2722042c26504d20f641148a311bca10bc0fc850d0a6e1aa435386b10bde196c301868304563b74042808d011624a449387131242027c1c98e5b0c120e0471c824122760b5c20f842308ca09f4090810919453b76136826904ca20c43f98e5b1cf73b9c66d4a319bca0f64217826504da08a4134825f0a860f5428685370d621a0c35485ef0446285c50a882d013e39ec71c8a31140609c42928c949cf7405c73d4de5885e099413682290a1a09a46f28edd10621fcc1c98cdb0a6e04c478cc6a90cb63c463da847a9dbb02344954e7b884223ea6f2c26504520f5450d422983f214341de818504e62fc46d282290d521a9c7ad85ef0c0616c45f482271976361e0dc811b02e932de13981f917e2369411486a90d6603bc03a8f5b0bde18942d98be91c720aec2e980370362031c65b806f1c9e107c0884d7b928610844a04d599496212449e8d5914b535b601d81a68caf)))) (q (q (ReplayFast.packedGroup 6 0x21e477a82ff094615142a18c3f2156106c1be846c836309b4372826d0a8a097c197802306664414608817b02f2007c7ee83ad016a41ca084c13119ad04160bd904681ab149c21b8e788113348424e408384120202001c26d00060f6c041808907aa2152044c3db04da000c041887d00060f6c136808307b221cc217886b02823a9423d8847093e0ba41c08e5b0cbe18f4191408387b2000c21783db0212041412f81b113f2020c558809f0a860ec4046905f01aa17e42ff89b9188a330c2e5852d011106c621783db000606ec52c8141036210bc1ed800303760424085810515760e04232867f08f6196c1749064837706ec084810b00060f6c12f8185013e078c32d867f13b211941c08c1483c706c4082808d1b9106ee08281b1011a04240858003085e0f6c12f914d0b9230ec32e8dc920be27d20d8c1090216000c21783db04be0f5453e89e7013e097c136842f00060f6c08489e7036216a459a41b180ee267a084c10500060f64217826d04be09942a28109139a28a44198a35013e0f4c50b905f011a0e4c2fc85ff188a172c3308d371abe0edc192804305d20d32084c109085e099412f826d000628bc1e98a15139620c423e8104821309940018109147a432450e4109820a000c136826904ca061408483db181e027c41b410987b60e4c1d88c0f106e1dcc87481391b9241b46a286590cc606ec62285cd0c020fbc8a6913f083e108c08481170bd5068e6e08dc8820b0f6c1ec842f04d209b4001825f04ca04144b78803125a259408581a30cfe118c1c0893a83472474401895d013e19bc63283d512910416134826507b2106c2a18003085e25744b2842112e614942b4827104da200c496810b1b3609a412f891d04da200c04f85ef0cde08f411f84f90209067e07e80be8273183c32e8dc8826b31246b740d598a631545af40cf883613b42314089a0da45c4750827115962ac47cc8fa881070f54542407784e6182c5af404585e60cdc03b801e8047067c0d1847b067612ea001c0230112020c00180451856129c252910104ca28da011c0890106000c0f98045085e09b42a18c230bf2311466180cf01aa008c64084f30612048604f8d45020b18541f9402381121294253854304da10bc02280830006033c06a8c230c021acc2fc8cc3188a07cc1ec858318de13cc2828309013e08f41f78271083615a40118ac481ab308c2fd861f0c021acc2ff86830b9631bc7508c590b0614e463682710a0a129c20d85692295033e04180450006308c30086b3011209b41ea8eeb19124404428408987aa020c0228003019e308c2ff85cb011210bc136810521c20352082c045010609b4775883a81ab150c7758c230bf6187c2ff8683109a042c62c89871d7e09c453f85250ad2106c23184ed14f5033e217826504da02240418003008a150c1ea8eeb184617e46618c4503e6285441680cf013e14b408240cf984617fc33081f31b9219e44c1408987b209945048083000607cc022842f0112035404f80ce81ab0f641368840811302240418045000607cc21780cf8612372a044c083008a000c61185f9198607cc11e827122e2351462283d90a8605c453085250ad2106c1f883250975008e0f9907922e226dc0f18ac880074324041825f07b2000c0228eeb13c1000e01183d5008a020c136825f1dd6000c40f402387aa097c041804504ca2ee2001c10b00060afc676861f09ea384a001c10b0e8209c412f8543004613ac0018e230432141428385ff0d0631b420d856913fd000e275810b0e8206d4044853709ea08542ff85cb0d06033c06a8d3f18da119407983571c5a000c2ed40898d52171c2fd80d52152176a011c10b0e8206d412f81850a723d5c35486b10b8e1a0c06780d518da1194079802300d60d5c27687550d3502167d689da810701141ec842f04d2097c13285430106021448c890f122e02241ea8912813315a4341808a8113042c6e48adf18da3584331841b123e189429282d6810b0f642178269008a02144ab83d51286022432c8dc881131514134842f07b20114041808507aa02644ab8943013e311469b832501121aa42e3843101a502664ab894307260ba41db86610d6202267c48538810b0f54041842f04d2099404c8927021601144a0915f15be257c2328525010a022204cc08307b210bc1348265008a150c04f8099021604841ea89231b92311c63241218216106c210892f0a4a15a41388c850241026664385c90b9a172c32e86870c46372404c812187aa248a04cc2bd04e209cc04583d5120209f4213408b883631b2042c4e912b5020e134826d0fea09b4134808307aa1fda041c26d04d210bc3fd80451b9219843588c8922021ffa022c25f04da10bc0d885a9008a09a41ea8085077a022c04c87f70fea1fec04185390282086a04cc185212a031c0cf81a316362cfc59c80750132009c08b8134811706c412f826d085e16a413483d5008a048404283bd030a2c8459a8075013216c42d585d90c2e09c433b809f212a25040d1808b02722d6233bc04504d2099413687f30fea020c6df4617964201d459a8b63045a08e40ae8b5d16b2067c0138d1b012116a68b780bf01f635fa218c0430699109e4a582791af623ea0d8c045010a09a413687ef07aa2404217890304ca0f6447e89050216048404f83931b5e243429280892202) (q (ReplayFast.packedGroup 6 0xb9a67accf5202e09e413d89769f2712ec76e84b49f1311ec81787f09f0f10247954f8595a22b0c2128aa49ef7104c6cf4f7580c207b27b5c52509aa3f4a7b1cdbb0cf13b9667e8ee49eaf060c7674f45a2423c8e19884ba9e332cac5d9822517113c3e6a3830d09693b966d484ba978b305c6d584b4890312042418485178912065c28481171d3b760e781829d9f43f425b4ea18abe14ba748c53107c939ee1e08bc4959339ec54e8ac90852446a73dcfc9223a446a660c06519810ad607f910900ca0ad2731c52711f538b68b891771845389e66b89788513027c1444e1397d2062c15d4e0789c23f9a701c4ed08c937f617a90cb0d3537e66e4895a9b33366472d421ba082086c00f45e380de178a6f2c4bf111535761398b5f018e357233bcfe50ced375e64a8eb0944b10748ae48bd917a12fc5124dcf827e11ea6e5c1712145086e0568ad70435370627e8e789b5f12fc4704c8d991a259a572c44d15c9369e25f88a2998f22bc25f89e4995f331c4b4497b91ca226e25f8aa2816725ec25f889a8027004c0594c478a2245b212cc35704b1098e1318220865f103419743a18ae2311a178c3a105e1179601685e48b7700bc6eb409786f232ba03cc079012d08f60db823c81e703cc2dd418983ae0622076c06f01d9096607790fa8173096405c4bc39f0a3e4a5decbbd17860c545e5408989fa02226d2cfdd08d9366e15282a31b4d19de33b8a128897346422590549b330ba44e24d95883630fa6c9c1f904812c7e13281eb163d363e7f583b29b1b07c44bd46b581f61ad20bbc0a902fe019a05bc0b702ee1014280903482ef02dc20340b384be006c7c98f8702ee02cc0334d7b8a1a3b3a421c843094221124c7c2df131e12844c84a45948a12845234d59813e09026aac9ef1ff108860a182209a97141c2a74d399cb6256a64bc08d1b8d0b7e64b8dbb093e11e423b8ea51ea6149c16f8d3182ba3f0a692c2a90461346e7db801e96bb246c4b88b5d1255325e24f847705ea325a676c3a107470e8c64a4ccb897e2262663c4bf112532b625f88da992f325c656849f1d4a129c25084bf1199325e6568c97151212945234c97992e331c2528a6b093e11dc1748e1f149d331e656849f08ee0ba45678c971c3e2a8a656c49f08ee325c295815706e30dc4698849a987310542bc8c38990b321464a4c978a5a36ec24f847908ee407c7528f5305bf3254817868d05be08143f84c95827a007a647c2f31d95323648c8279125132261c98391129a13e41c983910e822162643cc910765321616d847699030bcc23b4c67876620ea62cc42518d9315624f8d14988f149c154843f0ad130be63786b30c4a1aa42f78279226a377c6734c2d873e140a615cd4b0d7d0a7e1538066853b0a7414f8066982b000c0d54c1185b63daa607c45701fa101a5fcc507084230ba5eec0ff00cd2ee66f8837b1c052e8614582c896f3335c6478ce689d309e42744b63854220e25b0c27110712d7613c8bfa89d331bc359862517f6139415d44dd89d213747ba4b59872202348ba83b495b32b6424b4b3982623d1259bc4eb09ba3da234bc1b70d2d2cd613f90510842027c8974b2984da0386025841901c12c8e2bc90fe963f15e416749c58832271258ec4d109a6019a042c0851302021489489c686e3134470383710969021604282731f5a265258dcdfd07e52c6629184cf0ad9079e05481e695cb112c0334adf9b76415256cc1cb216d255e1368956811314040444ad781f6037a565c10b1f7d1a067df86810a1634e2521c4371aed28d625f88d09463023484149cd9a4a10124e2c26d00963fdc07183251ec526e61398b92936f12fc46449a3852e398a4abc04b0355250600c8fc0925f40c40f6491fa20a0934839490f86f63402483c40d06664414848840491fb182c84b801e91f710dc6ca487b8546135c2b34875881a37ea437c4cf1bf102ee20683331aee101460383ad0175219e633846490b7104c7f4485196b22de422e8b76908310848a9440b8816363a41cc2611c4d20d6139903717d1069613681a49067075c414c26d1b2520962b88fbc90370df461948118b22137c61748098a02182c402c18104ad1ffe35a8d568feb027c7c647f3a0aa398a3f8c4b50976073c84947ef982e12d23bdcf7b1d991de609184788ee7219442d842910e91d7e79a8a4680d701ac57b807315d901ae035806d174d0d7e1ac836506be2f723aac18715c91d06832808d22e91b9603986e4800b439400480048dcb01c45b046d7813e3f32315c5b10c560bba35cc50b22c91a6e5f783ba8cf33edc7654677872e28522f4c5e908a1185e281860b875a0eac00f40c9938228ec13989fc80032c8458d8b2915b22cb406480e9000117a622c85710acd176e67e91448b5b12c485845aba20e0dd46ab4583941a29a453589391df6275a24ec26504d209b40d8883510fe209477d880088fb0ae42f4446382f612da078c46301e203ac07a8b3688c7118c07480f31645118e58e8b188353097c0be81a8886300fc748442f80c60e32213c839101220a21a5cdcf0a650b5e5f88bf91e0509f65e99089171908f61ac859c84370ab47c18d98812316b404841e38d7236b20ddccb5069506c6136800310c206c428a910110f106c60d8800321920f920d8d10104da432442a81b110d621f4423800310c2) (ReplayFast.packedGroup 6 0x5c40eb8187034a231a89fce43149a446e2618a4e9263050c4984e43949e440425f88c68fdf1fbc7694e2d8c4a18043098e2c94cf14d4670850914cd383603a8e4286c7122c1b18e0ca13b00bc01c835b0b413ffe0c190b69fc745341998ff7213918ae20689cd20c10a1e0f9809f0c5604e41928287048137f620b8dfc9d771b148994065897601946d4462b811a027c89f8ebb1a6d0c061c8850f084a3d0c6158fe30d7e1b04361865b0cd21a0c63d83c308c200a42d183010c55075612f90cf1aae05f47918bc31f0607546be8c2122362fcc7ff51ab8af230028d4cea705e644048828dd3066634cc4e68179233e37528d3d1391a59469635486a70cde2fdc6f44c33986644c2006c5af0c5e0f041b0800d1c89468e4a08126a3430d941b18bc09aa7354c6d58564a33f0dbc26d519d82d62c5a6dac5411b6917ae16f82ae837300b408dc11b037217aa42cc42110b1410e821801e99bf293c52e8cdf14d531762108c5d1b9130966128f66a337103478b4c5b98b635828ccd127191e3a9a62dcc5b1b91465e3058d88a32b04148ac504b8412412a8c9c01f23233204179918f82d611ea8c6c5750b5945ee1539052a13b11ec1998c369edb225c25f896e9d0343a45354435881a0ccc21a4c69811a31a48944c8585ea105c7c7869a86f312b46408f6c82af12b47b981571d020de4642917b19f532160ab852b095a3f0c7408c852139462e2128780a3130ba461551879fda11da3c0c45f0f023b528c2c66b0d85126e29084ab1dae11e40ab849b1f860b6c64a518385e6409a8c0ca8b011a21e28bfc8df011a1fb28bec4cf209d45ee14a822ca2ef027c4ae5175813e41b282bc32d20ae12d22a8cfc3003d0b1e102828b04b60b1a103ce750aa104161038104a2e70cb41c581ba8edf293c49c8a6b0ede21128b8c381037d30ae6158f42a2df08146a44c33a2920e3461944fb8722145427d413b840a0a846a44105827604128b6cd771ba6441483980fd08612ee66bb83331f810e8614b8bb90742459667d82c49bdb32d46f650afa24a0a5c5dc8573215e019a8b1c32d0539449e1039126a2bf081475e42a78742149c15351598c1635da0cec19d06993e5e2098f9722c6019a6b6c03f1ad9454e130841922a53f067e084b48c6318c479940b7a29a098405b514d883209848a68546a2a744ec74a514d816240528a5c40f015e176a8a4c32d03ce12d289dc0ad01bd079e196836f21cd06a60f381a89d2b39a425b8181003d243e58e84b7096a05fc81a40b788320ccc6e98e95016202dc4874fcb88320ccc05584049ae73f2c8364809816220246b95113a2264102897cff3218123f647e82c4a253027c6dc51218262088612f817d223e3c8c01d8f83178608846cd8ff3065a12e288eccb31e05446e0be825ca22706045e150ff9e6e222287cc4c11aad37a685290471bd1433e19991068b5735242d58d129ed7277c837882089a705f46ab84d304b9216621288589b1b07cc6c647f38ae63dac3f950998416450282cc6a90d6617ec2f786251c593df62b8829f8742149c7f985651c0a10f414f4f3f82e23bea745c4bf111d334e2618f3e91fb07a487c42258ae24162005c2250015127612f849c8bcb009c2f245dba1fa23f2032c0650bb504e60468138837f14447be400b837e002a412c17d21323a2a27fc4cf10490cae6698415065613fa1bac50d1341079e0be9107219e355c1ba81e69feb06dc7fa50fd807a010420250fb84c23d72878c37d1be502061308205015a2ffc04050e9897e234a872c8c721c312fc5274ebd82a64502701cebd0216380a64dc06519354276256909ca19708141458d7ea187387c4d450b1897e22ca854cabd1cb62a3a853c9f31cb6279269ccd39128d31c60468dc518e214ca84bc4431f453f460468fd120dd2bce17f8af29bf337e44a34c7f98fe41ba848c16d15be0b124e6c3331ba61034883914506f6018c4e6508984be05f48914d338666374c882817b003e182c6998d7700fa43c283dc1b5057217d283cc1b90d4941d62948ecca0cf1f7c44f906f111141861998dd3228a415e1b781baa0ab2a2453982ff148d411e1929045898212d26c3c17b224532f66dd8ff2854f119c7ee82a71cf1327664e8cbd1b0d0c366a3830d097140de1b7836d0ad540d61968066a05700a43225017a16e423c58c4ff389ae135403344d98ae60a6426c484d8482185469b484b9fe6212c1cb884ca02b0ccc20684050aae374a7f9c3930722216203bc10b00ed3fa60458e709fcb0ccc6f74fe18a4e3492154ca7514fa41c4542410180ce2b9415481009e53075c7944f9982ba08b20aac15302aa3d5a725cf99003d30de25d84b509ae36a20c1c183186e018403284d70bd215b205fc0bf01f603f42b446b78d6e392a7ccc60b1f313f4e7a2801e9f93149c1538155045d3f061bd91449b830e043224a438a46133c25a8c17209d241e21b8a43120e3702717d02d1fc2187c26085ef1c5e12da696cd2d066645127dec4bf11e9230e25f88c29f130abc659c4c11ba513fe815806684bb0944159822184a203ec12b421f9a8e32cc25a4203897e2a32100c46702023f720a1c143044209a412e821f09fe140410082031f113ed630584029e37019478d4f4b8a26153c7a586c09f5b29cc7d4c4bf11a936be6d78a8e9f4f05fc7914f99866a))) (q (q (ReplayFast.packedGroup 6 0x26f44e68ab7166a46ac56145838b061224568458382ae26f4289827f159a30e45618a650702160c8ab91a7156d160e5618381037e2a922a5c07d041d138e7de8acc89bb050c4b544d397a239ec59844a99b762c720e9c1d317ce3b3a1fcca411266023441f43a19c0e0b5a12ec42509ba30920a8c4250d463d0a095c151025609721c3d19f09690c0e0b3847885ef0bdc0b6816102ce12045bd8b8d0d422f4a14bc4e3070d0a561f3844e82af0a540ab8dbb23310a5689e8dbb05160a520abd13d0516055c6dd8295990a0f920abcdbb02b64494857912702ae3d5a149c01f204e3fc2145cdbb05160a541498579052e0c0c6da84b50742344423643a1999212d2181c28b052a33ec14b8579096a104c181429785160a541d08db50af20a4c14b8fdd08da0f641b983f887430a2c14a84a8851715e46a18dbb07420a2a181c30306f611b2145c15b045a45440aa4163a2fe225a0adc15b09a6058c145822c82c7058c23c44d385160b120adc28b058a0a2c0ad822c89530cb467d42b18a4a3c02080c4ad15b1029e098914280f7029c03d81431272127c53482df08f204c466d8990814f01ec5348143127212a44eb81f31dc212a44eb807b028624e4158884514d2029c3e988cf00f629a40a189390952275c2698a0d1d62298c28485350d5217bc6c1858304e216ac6a2809d02010fd60c982be820301ec1fa8a6b0a96264429382b1108a10643c380df0a8615a42b3837b0bc60f9426b81008bc70fd45358787053d16ae0c788ce8b07377c2c4454b8952275c03d814309a6283449c82b1108a29a42868cbf0a6a1aa435985ef0c4a1f4c41a88ce89530fd453582b1108a01ec534878704c2152c8aa84a9132211ec05b8d8305d2295c7cf8a468953098415084a91eb9152e158884504c20fd453590dd07ea29ac158884500f6050c49c8a69026232fc4c88b6314ae09847ae81251ebe02b404e82050f0e297469d8d1b0349134e1fa8a6b05622114244c573180d0fd61fa8a0d04c624e403d8a6919c21aa42fd84890262335c4eb82b1108a10648958a5d0d5217ec66b89d70562211403d8a69016e295c78291a489130fd4506826312720ac4422826700f629a467086a90bde15243c384190912275c06f8d73013a09c413f8d45132205c4162815703d23b3a244c07b14d23384354865b056221146c1847b148e0ba472d8bdb14ad0fd603d8a6919c21a9c5fb86a90cde0ac44228787091209c413d82791322275c102826104a20fd4254c1811f3a41021fac2710562211413c89d704c209ec4c8820504a2049483b809d1072295c03d8a690f0e19e40d283971ede13042a584b5064a0fd2244c2b10912116c03d8a6919c21acc31287850f060abc35d8657057606dc1b280ef0bc5122603d82b70a9215ec52e8a6919c21aa42fd82b1108a050c49c84890426335c27c81ef13ae09845ed8d7914ad122615b807b14d2338435986250a920ac442281311bfe275c2c18ce702e2061c4ab88ce8563209403d8a690ebe1e1c642426b9dfa308a113cced0a05041e12f90cf02fa355c8838f2317863e0c8628d7d0b5630842698bf3204501ee113807b04e20f6c0d28107141a098c2bb911707c224e44228ba1148e023484189d6820f089c7078a6b00f609c42908279095101ee1ed822700f644f4506407b844e16b415b8e0f14d6089c1f18a5d034a336436186830d8219a435f866f0cb61094288826b04461e142a0854307c2291c3e28cdf20d201ec70d8c6d021a041c1aa85f7108a210456b81af01be295c05882b084d7089c2908489141a09ac254c9d7040a08c2244c3e314ba383c131857707b6445c3b7426b844e0f8c52e8e0f14d612242fc861d19ce261c422826b127207cc10983db034a10948998bb50d7e113c2f7840f1a0e35cc0c3826d119d12261f18a5d1c1e29ac5fb913313a5089e41289d31c1e29ac4c884a913ae09fc2448a0d03f20f8c1138a5d14c610942558f3d1f8d12267078a6b132212a44eb827f03f215dc1ed883d034a298c113ce0f14d6144c1f083e3148e29741c8842519b2089c3f386c109123ad2254c9910952383c53581d7126228340a1893913160f6c0d283e3084a29724e9c3db0349262e7078a6b04f607c41138fc7028e04c4258816e926315dc12d82ce8edf1dbc1f08a46895326440a1893903e212a42bb83db034a36440988dfb1bfe105c4228b59148d231e0a08606907b14747b04607a11211ea254c143127207c47078a6b0a26283413d8f471c320aec09884c10c42181c61481470952355c258816f1a4642e2113c513044e40446314825828624e20d2c1a5126108868018824834b088452781a5140a12fc78388c68443088451f90c921c9088641e8a4f034a281425f88c71e4a07ac0a0908b1e6a29420d2ca4f1c86293480c8a510942142429a84bf118e1aa42fd81a514a605046c18221147e274c82f898aa033293c25f913e9c1304ec0ea4ca58ade16b24c5c7d3107906967218a4d223606944e98e43194a382462b898b149e406452890e104e238640ef913f947a231a870ce0918ae43844c550198bd609c425f90189c1306944e98e43194a04c489f8e19149e075c0ef8e09118d44fe13d898b04e243860d289d321c240668b788c6834b390c65281f304f244fc81c854f02621afc36285ef0c4a38b480c8ce7107a) (ReplayFast.packedGroup 6 0xce45c4804717060c541aa8b5b00e202f40cf8b2501d6001465a83bd00260a8c22c437386722e240238b83062a0d545ad8071171611741c286510c661612006c3391712011c5c1831506aa2d6c0388373171611741c2864d001a2c922c9cc1b1eb503ce2e780f30692011c5c185d30c662e2c2c2c6bb21dd0d2660b8b8485df070c2ca8ae281e70ef40238b830c5e16bc8778b85079616645c5406d9c8a0f042dc86391a1d011e584833b15ce0cdc01280cd16b500960128b8916122d6c59282ef170a0d541a48b8700da1614023406d81d63432023c041171201b422d845d17160dcc2f08b3b004300ac5848021008e1a4c07981af17ba2e021a4c35500da008416c8e5f008d0bbe0128b5b164a03ac5c48b091d1a2e2c22e8d0c804b2e245c180250b26189c1778315170a16dc30a42ef97122e0c584802100860bbc5c285b7182e0d22177c0250b2e18b417745b780da2c2401083cb1716166485e85b08b332c241de90bf164916161de8b0906762b9c5ad8e3f164a165c2d98f5a89b72c241be8b2501d609dc71f8d0d0b26116c3138f8d0d22302c5c2427796123d6c27185b0846b2c2419c823515ce166403480cd0baa09dc1c643599eb62c9213bc45b08ce04440778b8a846b2c2419c8e3f15cd0786584823505722b9c089833b0b6e173a0b9cb890d4605b40b582db170a069435d8b8b0e220d64256845b1a122e040b981cf086210fc26d417396fe01cc5b78355005e2df408b8187070a00dc0da864f0caa193465d85850c8205cc13b81e086b32dfc1ac8b888e232dfc5c4837b06b11a8e5c482db0d462e1235dc3c116491a8e5c68319171a2e2403d84ef06062dfa16dc6a305b6459a351cc171a3d0a5e6dd8651213a06bc033837b052e2e3a177c2d305dd185660b90eb170d17a65bf8b5b17020b1467c45b7970e00e40764359971e139c03d429786b20a5a2cac4b3171d15161938b868a5f03ac59244e38b2a38fa26ecdbb04c239a425a832d1f06366c889449d8ade37fa1b7c3331ba63f048a2840506de39042a34427884e11e2022c4ab0089109e19980648587038c0b88f0a81cf0b7c35d40bf9e5644140c085da8107320464a8478809344140bd9196808b148476b91830a06185c3bc8faa8047050423c814108f605b42718023220205040b6804509ba185423d84e304be000c2a28d6d05d2360c258849f0fa6012404191a908da0df419b9145017e22a40d8884b0a721aa4357865b0c7a0c8c6334083a20205040d38d6d08f612c43e991a90006020c6ce84310bd1020e12f819f00c210fc07f84db02e2097c132849f228a0cdc454849d084e16da024c4dd220205040b681a7008a185423d84e30962020c0d38be71ada0614024817900cd012622d80e700921a8c6868b0b20f62c32041c0030a5e15146ce8ea1044a0cdc25a404589ba05040b681a70c2a11ec27185451ada05941168e7f1b3a0b0c07f8083008a11b2351caed20f62bc226ec14108f605b427180031b06137230ac14108f605b427185450c2a18761968ce5096918560a0847b02da008c27145ab9d5625ba271c547068a06b226ec4b107c90a1e80181068473417c2fc8c45198634dc30a8d4480ef138c26e807713f60a1c3e88e090471160e08586250b9a0afc7948ed88473138c26e807713f61f4408340e18b92172c61d862307ea086206ace7d08aa12e203bc4e30fa60a1c51c80d5137a09cc0a1896b10f20384561810b00ee0af404e809f0c3e188c55b85fb0d06308c7f4918081c321e41438a3901aa26f413980e115a2050c4b5823916be027404f8ab7086e39c42c18a8a81ab035426ec7d309c5035606a827110f2050c4b585ab047245d455b40d581aa1374886861c89bb038456880d51c0a150c2a0852709c6118c3e88e69204e1a8a06ac0e115a2149c27187d101aa187413684dd096605ec20c8ff705e6460c351c01f17fe140a30ec14312d621e411c8d45013e2adc2d5c4e301c22b4411b87d108670cbc6994239828625ac3078c3b1846335c885918081ab0a1c51c814312d605c411c84dd10f20354561810b0e22027c8828ab681ab03845688527028625ac21d80d51cf22a9455b841b072e027c30e83ee847305c411c843309bb40042714433850e28e40708ad10a4e050c4b5887908662b0c0858c731516138c3e88dfc886721e40708ad109c6050c4b587d1086610ec73c8ab7154a106c1cb8c831bfa4602219c0e115a20a1c51c827104e603544de40e181c21372103c421013e322a070c287147208442198cd7201617ec30f80e1040d10ce2198287147216ac35188f503be2b32351c433026220ca2d5c211040d10ce1438a3904f20aec5bc861f026217bc6838171031e23d41088957040d03861438a3919ce062c47a826d01c1081e1438a3904f225ac43c8e2d0d8a081c6118fc50bf217ec0858cc30c3e2b0c8368ce7013a027c55b84331cea153c2708acc840f15248c083d5040e0f7c7c240e199ce075c0708829013a33122c1c08d20be17e42ff8cc30cc241b404e809f156e10cc63d8aa4850f160c14389fb09c61f446a4817d1e463e0a2c1c28713f6138c146829102fa3b3a143c58310f2138c13285ab028615cc4b58c511a2e2adc545809f050e04e46a2813102e21a86891847a8c3b312483645e39b9612da2d5cad10b0621e4271826502ae)) (q (ReplayFast.packedGroup 6 0x26405ec3d512a1026629c86b10d061aa433782f51fc6256c20e839722b9025e0858dbf0a7209c404c86b081270f844b783d512a2142c20b85730912345c62a8d831bf62004299891b0d5219bc8388fe512b5022685b904f215a072c84983cd011101e6283881080db2cdc32b40478726366201dc41904da012c1618956805f0b7c67086b30c4a3c7c2f54025804a00bc51e88d8804b2a140128999005e23640a1894300762a1c28687990fa6011c42785350d521a9c65f85ef17ee04c4303804913c229dc026c09f199900ee54280251332143401788d90286250c01d89e10fa6213c0238cbf1c5214d409886a90bde357450b8265183e103453b809f1a8a05c40d5833d0975011e01785ed11b100ee01788d9028200bc30388d8804b009454282df02ae285c02389e1009a13040288a87099e2a0428485350d5219bc2f7802f11b21e640f9806d0fa605c48d4884f00760902036c4c100a22a1c293802f11b21e6425d83250fa63c8c699884f14ee409c04f8503071e0fca028c2790bd501365428157142e011c4f0804d150e050c4a18527096a0c9425b8171005e23643cc87d31ba639a44278a77204e027c2818d45071e4362026c2df008e2784049827901ce03bc2f58ce10d66189415d84e10f2a00bc1b287970d2d011e01788d90f3204ec0be916f150e09c42f584c122c612e201dc09f14ed00be25f8a82804b050c4a140218ae63a1200bc44b056100368508bb6800b2d6c002802b164900160068017171211740388005170e0d740778039004a16842c385b3002e2e24592802109be2e3a012cb25002e0094573800d1712117403880ef161200bc5bf8047171e00842d885b30bb2174c08880c5196a3984026818516fa2dbc08b8c9e80432c2403a8021170600ec0064047835e005c0128ae700422e0c0e181bd17022df40cc8345058207b2017cb0900ea00845c1800d002e2e2422e8071000a2e1c1ae80ef00723fd45c7802f071219442d9803b9eb639141de8c11170900be584807500422e0c00680171712117403880ef09de076c5c681131cda174c5c285b31c89008600b800d171211740388005170e0d74077803916120b54010831b062a2e345c2816d02d62c945bf802b1fea025c5c74021828600a41748071070a1944329862d0baa0bb4088808d1a3e24d200bc00d01de2c24010801715ce38fc6868597083a16cc1ac4017802e00340778005170e2c240178b85007642742d98046805f01b4002836b21da0142010c06d000a2e1c0108b8305aa2c24006835d00f22b9c05e8b85060e00ba05ec005170e0d740288599060e16c203cc2d51c7e3f54194405199ee0b8c00d836b068639342a180d700a100be00b8005170e00341ae80ef007200bc01d859e80db00145c3802117060b540068b0916760fac84285c30c923682028d12d1ac632d2023c6bb06b100ee0108b83000a2e1c006835d161201bc5bf816d164a2e3403a831700d9005e01d83bd008e2e1467b81af06d6005c033801d000a2e1c0288b3b09b603ec5738b81036a2b8c0e18b7f1cc245845c7846b0bbd01460068b2500a200145c3802117060b5458480c700f2191c6d040478d76003201dcb25000a2e1c0108b8305aa2c24006835d1eb616c432180050a890086592800d007609dc010403b877a0f047378b8480430d04573400d971600145c38039161200345c2802f06b60b64010803b17120094038831506322b9c2978b83171a05b40b58b7f16de2c940138075008e2e046098b8f036e139c2fb8e4f1946146417f83bf03f604643f384cc808f01c40028b87007207841c081e501da17c201dcc0d171500865c580bd008e00345c28b090a5e00845c4802515ce05cc01d80c5018e32d459d80fd01ba0bd4011856f07c903760028b87089e115c1f3837b0d220374318403b804200945738b8900e202f42978047000a2e1c0068b8505b20d6c017803901d22cec07e803b06f62e3c0798b7f02da0bdc5c68f330c660a5a079c1b70b3900ee01d8071000a2e1c16c835b005e00e4228806707ce06bc31b40e997122c245928075000a2e1c1ad802f068a03a40dd817501ba304c5c085e90b7a39845be40e9813a00145c3835b005e375406f826704c212d45848b2500ea00146098b81045a16f40428b7d0aba073c2188edd0f9a424c6c18449128103760028b8705b200bc01c8b8f05ee08f45bf4025961203340124021817a2c940028b87001a2e141ad8b0906da0d045738069019a136c010809d01b61b4205ec005170e00345c2835b17062c2401480050c8a2e1a023c00d170a00145c38b09077a421c2c98b248027303c227400d9ace0f2c1bb830b001a3a3400282f105b60f9428e83470a823d82006c37708ce0e32002c00515ce2d6c58480cd004a0da411a400596b6004c5c580ef06722e245ad8013171611740798071067a00340628113056e00141de85990b7219ec12c8cb50a920f6400183db01b9001600283488027001485a8b84801b2d6c0388b8b01e61174088400596122d6c0028b3b01d200d41b9800d06722e240238b830082004c0d7806701fe0bbc5c04013862a0d54169802f00e200a43208628800b0dcc00683391712011c5c1831506aa2d6c038833d008203f403381af0026035c2a384690bc20ef459280eb0009004e006804106e603f403381af07fa) (ReplayFast.packedGroup 6 0x12fc3e988b2833327dc25f8a3d1165065e4fb8d83028242c20cacad304f228ea0bac4091b3d024621b80911f96241a048c0911b9a3fca048c437012215c473188fb0ad613f46db82ab096d05ce64a847a823b1284252807a8123241c21b8571023a2c8c73c856b0392024208ecadf0716414a08ccff31aad044e1b7862a821b201c10c4103828624ea07dc50f1c3103b645c88d3055e2ff47b78279083623244568f871c95036e04f8238815722d447c82791181028e240827c8127065c10b409189fa0caa039d1851ea9011e39387290126251c079895b0726010c48d80731256036c4b180ab0d521ac435985c70cb619bc34186251a7237e4076804701f6040c048841f07da0d4c22f40918146028401480910b41040e08683c508c903ee079809300e602ac354865b1a720ba423d8d71008624ac48d82751ca607640a08894808f03cc04980db00e6258c05586a90cb634e4174847b0cde17bc35580431256011c48d895b128e1cac04c8b5f1a6e34ec0f78909064a25447dd901f103230da076c09f18da042c69e841f08460af415f8275032a34ba06dc04713de15c402180731256246c04980f30e5614dc35485ef0cb634e46fc82e91ae2036c4008d5d053e242206dc0f30126011c4f785370d52196c69c82e908f619bc4ad8043128e15c486e83d91bde25441928be31a6e106c04e8df30672036a039c0ed0cba1aac021804700e602244b480f3012634e407d8df681db010c48d8157121207e402380f312b6024c4a38099013e122440040998ce2183c42640898ae6133c26c886f0a460222039c0470ae609942a3841304ca011c2b98043123603cc4ad8093128e258c2448801013e02ac69d86a912a2268c2f7866f0a4a242463290811c71011e021807312e2246c04980f3013203b413f8279121224ac61c8047064a104c8b98f93228a0f644a08e8e81db25c40218073123603cc4ad80ed12120b7c2f580e719c2130421486a9096e25442f78171039608ec0f78fd881db25c4021891b18de2fec35484c10bde178a039c0f301263a9c0a0910105d242344b48df70b1a34e2023c9710a0e010c48d80f312b6024c4a38801013e34dc33886750d56184c29a8ccd00e5010e021826101da011c60240ed808625c404c84150126251c079895b0e5631bc354865b0cde34e4174826101be027405680a91a6e3a54254832503ce451204cc0f312b6024c4a38963017a31ba021c11301e6024c02182df1ae235541748c911a71010e089809301e614e435486a70d66196c3128d3905d20464495804312e203b4081404385d211ec23b86650126251c079895b072627bc04c83d9057a25441388043127213fc0af8969000a0bfc08e8ceb1ced046608981178af2096c60041139002024c4a380f312b6258c05586a90d6202f432d868312e234e402382e91ae211dc23d81131256096c14881690595044e079895b18da025c20e852512a104462b9802282070f644a840fb85d235c2079c093128e1034199811101e6011c89c8c1f020637ec4a88c3701f503ce04980f312c60ccc6e984c1220a10344a3872b12e230cc17482f3185625441d28df51a5a33fc294877b0a0636c42a541119ba61304206811312e22d7408885908227024c4a3913912a22fd4354865b184e0ba4081cfe3226103ce3958103125603cc484917b1a4e25440818bf50d4e2fdc6e984c1081a25c45ae8e150223106c05f41039a4e25446e99105039e10340498947225630e460e8ded1b5203ee174908d1c4103ce88281711ba6130416b8c4312e2246c8a68906817b0e4c8d2409381260f7c4b182f51ae214e43538bf7017a25c4079895b073e3622079c2f51ae214e43538bf70d5219bc6f4838f1cb902f617a83df12c63f8c4ad80bd0a160bd46b88c311e420df41928c3481270bd46b888012262256c1ef89630a721ac434183d512a23efc049810b1255024e17a80ed012625c2076c6a717ee1aa4337913112b6034621483971ede411c1f640439002251c32d8c2705d2104c33785c701a2010c1a683251a6e241c4ad40998132251c40080470e56042c081896308260f644f7895112720e4429b86a90bde196c3378c0118f6343406380ed08da0e2c1538909229e21bc48d89690622097c7008af281db106c21b83ef12b5026604c83df12c502664008047021602644a8852518aa025a04cc68119c6256c20d839f1aed011e04c80470d5202ae29c8bf100e70b7c4844047928e02ac4ad839300e615c44b185430e56196c3378d39008e0ba423b847b093e14e4358868322ba10744a880ed203e03cc7a28c9481e73d7410281811a3503b6055895b0ae2258c0398947072619bc32d8d3905d215cc4958477093e14e4358868322ba10742a18df9121232dc48d80ed1e4612dc2ac8bc281db15c42a084dd096613541c68346815701cc3958333202a02ac7f984b480e715c44a385731256258c2a08549100201cc076895117ea21c435882e90d06206c71840ed8a9215042b9857112c644e4039c92b1002042c393872912b603b411182df0a7236fc35486b10d66171c32d86830c4a34e47188c6d057e0ba41be835700e6108c0da834f0b4a010c30c828901a103b64ad894712123e7c074c2e901bb463c23b40998ae624ac2b8896305ea026440091310216256c34080bc8133345424f857112c6))))) (q (q (q (ReplayFast.packedGroup 6 0x184c74983851efe096c01a83890f461f3c7e64389883a0e5c2bb83db07c20d2433a86131d260e147bf825b0ce219a401a80391d8a0ba476b855518f21e2c7e7900e86ef0d2433886690e361c541bb8718870b0d2433886690e9a1d3c3a58377883a2f6441e8554869300d401c8d3717ca1e3a1a2c2d50f921ec41ed87a7072e00d401c814307e6046c33a86131d26065c7bf87cb058e1cfc1a283db0f4d0d16289803500720e5c2148d4f0ce2197433483e107861dfc01282ff184e15541748ed685ab0d141a482d5081a376a1b9c3e100490dbe1f0879e86db0f6c3d5434986921b8c1b5c7d3069d0d6625f870686930d241a9c1430e590d261a4834f8e0e12fc3ea4349869e00d40198d5f0b8a330c74990cf0eb10d1601a80330286383c39683450eb23a4c30885cb06921b8c6af834f8f420bd4205434984ce15cc70843458ae6050c12d829107f6425c3d683450dc602c47338d4104aa12cc2b343458e5a00d401990630e021e821a1d02f220d0cf618390e685530aa408d432ba2ee2472194c21304e90c1e0208d6a85bb2e8c5d782b916c9005e16e85251c2e005c26b8ae483f70ef43b9842503f50c060b88d5885ef050c4a742ef92a20bb625f888c81fb149c12f8f5f05423d7479380fd0862159a154cc23032d081e0a1811a83f7107443641bf99ae065a065c1bf04f209fc12e84250a920ef422d81fb07020a7c0a8845f098219fc2fd85ef0cde41c410382630552374c25b84b50fde113c0b889591a8a308c0658bc906722be2154c66f0bf601dc11b8dd3096a25744d88c1720be14ac82790c90551081e26082071ba628ba103c4c11ba61fbc51541fb837e09e413f825d018a08dc21285110a920ef422d82070d7e3ec42a684c105da07ec3f78a0a85db13041de82631ba612dc25a8171182e0bb404f90710cea184c6a2893b1da624da176c98d14b22e5452a4207837e09e412e85fb0cde41c4103905f19ae12fc0988d8314062904524919b1189081e3379071037e0974062827904fe08dc2a4845b05da07ec503875d010a01141f08a0b1406130c18041bf84ba1094288854919b21afc36185fb0bde081c3418c6d037e1e6c1c080c705da050c49042ed846e098c49d893305ab15dc206919b05a9031e83680c718450b8e25f88c485bb017c26a801685b73c8c6ff8bc30d6a12da16ac4270956044a169cd6907650b2e27a82c385be14d2158c50d18761aac79b85d70a690aae14381c903690a9e13f8f9a8547075c673429f8702462a0d1c1a318a507262b981c8852f104c8b9428984c244ea13ac04712dd08e626890c0846b144c71741e5811a0e4c04f8c83210240ca084c50d1e8e09ec09881e481db078411a81091b7608e403d80ed050e28d2076cdbb040a03b40d2852d203e09d2076c15b1b760a1c16f807b077a142c1bc85350d52196c07682e905ea0a246138a4a85130b7c28585350d4e2fdc354865b097e23144668f351cb636b43ef8b61119103b628585350d4e2fdc1de8bc500f636ec7c790e9097e03b426188cc847336ec0848235190a08e213ec13d17de1d4a11cc2391b7608141f2852d04eb3edc64a8ebd1d9908e680f83e4846b042410284b10a4216b42a18f53172e11e423b8d310d190426084821789623d4c2908dbb147a11e423b849b02aa019416e8550821301ec10b8235051204243c6884913b608e45258a31034a12fc8cc88d28473360c0a0827504ed042611a8289021205046c180230af2050486d81c308f6466417481a51c3e20ec4e89059140504260e181570d5217ec03d827d04720424758428985be01ec3e98c3904fa3ac409890e9201208e213ec07b047243a416f807b04fa014425f88b884fb01ec26084c3096e3cfc505427785be14e213ac07b0d5217ec11c826da216335a11ac9d9046a211c12cc07b047b12fc3e988d0846b1e2403d8235149212fc46880db2352296211ac4bf2192234210bc07b02ae15ec11a82df004608e410b81311d62299c3538bf7097e234c45c9007119908e625f88ac846b055c2bd807b004628d2110d10100ed085e80490e883f7297c53689d9108e1ea450741eb94da212479a8a4a83cb42342c441e180f6078425f8ea5113d07864ca8739093e12c403d899319c21aa435385fb17ee079440581e1026212fc44f86070092360c4ba898d01b626220f2c7d303b107864058739043202344c48dfd03b312fc44f41c385be33820dbc25f1ef506ae4da8ac504f628ca08dc96303c2065c0e181b712c2046c4b281d9120a06ac01185730c96259a0f0c11b035605f479241d982ae046a0e4c265052208820dec1eb1e4a0504845411b823625840dbd1010355046e08d81b7038625920dbc4a112c5046e23f89290356061439081b712ce143c0e189651e121aa435386b30bde2fdc3018625037a24147818e83098213240e48197205a339c5f48e7301de01bc08d41c99aae06aa0dec96308fe070c0db89651e121a9c5fb81bc838728f40d541bd92ce36b40d5827122de32320dbc1b712c506ee20d8bd8836f06ac0db81bb219225940d587d30e463bcc354865b08663bd481d41bb835615bc01141b783561c8c0dac7d31c1106ae0d5889081130ba431a4021899e148c0108088835712fc4b1419f989a431a0cccc812085065e0cb802513aa06644fc89f7094e050c48c8c711046) (q (ReplayFast.packedGroup 6 0x17146228d3707e61e841cb80c30f5a0f443e4404f809e0daa061c035007233a469b87ad07aa1e82027c00907c6013a03fc27b00fd013e1f0804e80ff00d401c8d6f18c24142027c04f00fe14ec6ff407f818609c403f40c381ae030c1a9804f07b6127401a80d90f961ec47e687a681b300d406c87910f463f343c740d9806a00e406c8d371d8a19c433481230e8e1ebc3c5841d0a3241a418a8f78824700d47e68fd70e75036639e87c10f4a01cc3be407f8186013c01a803907b601fc5a684bb02fe12d401880a9015a093c35b81e700cd01fe198804f04c2030c1ed807f041600c47c0407f8a06094c172807f075d035e06c804f040a148409180d7009e04d4126817f06a61f4c01c81ed17622d9c15c8ba4826b00d401c8b4d01b2013c102852102470b9406b81810062007a06cc04f01ae030c3e98261006a00e401980ad20963d7c2278b4d15ba2d44259833916a62d3c4978ac909ce2d1a06bc04f018608141308257015a43ec01c8037173211545ce80d7006e0814290803917320b94018915f003d035e01b82050a4200e45cc82e500662bac0188339003e04d409187cb0f6210a481e87a681872f6c027c353009e148406183450fa600e401b80d704e22e640e58b67045e0ae40968e971749035e01a8039169a00e401b80d7039a2e6206bc0391761013e06183450fa600e401b82ad01b2013c377875b0e6a09ec5cf875703be2eb40e281ec809f1f4c1a280d70fa60d1406180d9006a00dc6a886130d8a0c148b4804f097e1d0a182c035006e354430986c50c2219cc01c841b060a1cfc6b791330e7a403439d4305806a00dc6a886130d8a411478140d9806a00e43a487770eda1cdc13f8ccd0c22184c33986c51ade318c8b58769083640343b240c3806a030c20d80d9069e0c143a48737199a18348b443058fa6030c20d80d9069e013c1a282ad1cd600d4182873504f62d2a182c035006e354481086130a261b14182873e809f00d401b804f0ddd0d3e1a280c308361f4c1a9834f06d10d4e3e9839e869f1f4c1a780d90fa60d4c0e58345018639ac01a836d0c3e1afc182875703be0aec1388f41168e04b474b4305a2660c121b6c035006e17bc25f8d510ead0d4e1a280c31cd60e22061c353006e030c5ce4369806a00dc37886ef0e16408428883db0df10d4e1a287d301ae0d4c37f842106661bea1a9c7d3069e1f4c1a280d7084a0c1625f836c826b22ac5cd40d9868a1f4c06bc70b097e1f5a061c1350fa612cc0e583530186035c7fd85551a8e2e4206bc0d701b214f2061c7d3068a12cc1a98369026a07340198afb15fe2bf418284e715de07147ba83ff22da030a1b4c36907190c4e18980a286a70f6c3e98345069e0d4c1c28425097e1be21c2c4bf0e150d4e3eb84250f5504d61a984b3068a1f4c01a8033006e0e145708b57077e0ce45aa892f1692139c3eb81350ee21d5c20786df204214443d5414d9a16120c0a643bf8fa60d3a1c2c7d3068a0d3c1c287d7026a109420786df0f550e1625f870b1ba6108437d4353806a00dc5a28adb0fa600d401b8b33069e117419c8b42869f1bfc25f87c6868b1f4c01a8037068a0d3c1a98f3909662d145998adb006a00dc19c892f16862cf422e876d0dfe077c3e34353869e0d143e98353070a00dc01a8b41125e2ccc59e82b9073f1bc425f8770871300dc01a8b3e870b0d141a98563096d0d4e7c584b3180603fc6ce434f868a146c3e9834f09663ce46018d2b211d0d3e1a98033006e2baa1a2c56f068a0d3c01c803516990d4e2b7834f81ae03642a34345806600e457a43058ee21f5c13c875684ab05f412a82a502310b5601a8039006e1db43d88197004a3be46a842c982861c4a09ac035007200dc3b887d70eae1ee409a8d5080a700d401b8cc300a61da43e08d510ea1014e6618c45006a00e401b8d6f07e635343ad404f8dd6144c810400980120f8c1a78b1f001300d401c803305aa0d1416487bd070a1e8469b86750b9a0e7c3ac800902860a443968d5f1cca1b8a004c2d5068a0b241a98039006a0b541a282c90f7a0e143d08d370ce61b0c3ec8389073e1d6402787ad21961d14289854d098219c41c9868500a6355c00480070e0e0c14239868e860b015c02a84ca80a70b541a282c9006a00e43de83850f4234dc3ec86730d860e2476a87d4809f0d1416a82c9073e1d641c48039006a1ef41c287a11a6e19bc33f86750b9a19c4334865d07260adc027800900ae014c0198da30a223b8c613867d1f7e311c7ac831518be1cb46af810f0ba618cc2d983050b46121c342439f807200d416a834505921ef41c287a11a6e19d4309838b9d260d4a1c4c039006a0b541a282c90f7a0e143d08d370cea184c20d841d08421eb43ec8fa302861d64749872c870b0d1416a82c90f7a00e41c28be507aa1eb21c2c2d5068a0b241c287d904c61cb433a86131d263dfc3ac438585aa0d1416482630e5a1ef401a80391ade108433a86730c261b0c749875902b61d14289854d0982355c1a742c982860b221bbcd811d250b2601a803307c20ddc38e879105923dfc3a88e930c22172c6af84890db10b261f087910efa0f6c3d285770f8219ac30886c31d2633643a8827105910dde1f083db0aee00d401983490cea173430983771d260e141c4878f1abe37fc36a43898aee0f6c1f083490cea) (ReplayFast.packedGroup 6 0x30b43d586e10f3e050c64980f2808b002402785370012011428685070a12155406a80d9028642cc39840d982861c3206ac0090a121554283850b0a1a011406a80d90e761d1c39a8291099e346206cc0d5008a002428485550a0e056c859875a81ab00d401b8eb9026200242848144816f12fc375404f808a013c05b40bf8bde171c01a80331d26035203fc66f0bde00d401c807f01b23a4c05f40d98cde17bc3a68e9300fd02de0a180d90d52196c2fd85c702ae096c01a80330e521d0c79b813108f6360c17491ab0f3e396c6af87b9016e1b820a2ceb10aa903663ab81430d5217bc7498047001102fe69b875080ff00d401c807e809f1aa4022804f017e03640a181c90fa603f62f78035006e03f43868d930e1d04d62a78107898212da06cc0bf0d4e2fdc018814301b21304083870d0e620a9c155870e820f02fc3e986a901fa00c415540fd8bde3a4c2fd85c7006a00cc39a86cd1e6e357c0988d830e99036605f86a90bde03f435485ef1d26171c01a80330fa603646af8d5721921d3207ec143006a00dc38687311aae090c38740d99aae1b3206acd5f0d9902fe01a86a90cde17bc2e38039006612fc37580bf0286360c061c6e90dee3a4c6af8d370dde1b1c5ed86fa817f1aa433785fb006a00e409880bf0df634dc37b80c30ae615e43858d6f0dfd030e20b8d851e6e1ba205fc6a717ee00246e9840d220a13040e78da910ea15cc05f8fa50e15022e20685790122044a03fc7191a6e1c72027c157008b1dc403f804f0012022c3bb804522de09c487c85ea808b030c35485ef0089022e06186a90bde013c0a1813b0115030e0048277009f0b243b8804f00ff12fc378404f84221cdc00480310fa60ac430781d5011501160a1808a801300240278045073d014e0a186e8809f014c022804f028a1bfc69f85cd0d0e042c3818f130de5014e25f81430e5205143e3804f018634fc2e48c3b00a60864046836e80a7013c69f85cb0c46042c1fa404f809e011436384bf0dc1011606183e1028a050c022804f001200d401c803300a61c7438986c90236094c1c9810b1635014e06a81450186014c022800901b20f6c03f80fd011a35941bb875081b303540a280450012087406c80fd8f2200943b083490cda34fa06cc0350066357c6b285c90e7a30ec83740d580a6030c022804f006a00e436c86d31a6e19c433a8c3b0c263a4c366807f0d96448479b407f8ade03f2029c0c300a601fc1f187ca80ff014c0a2804500fe03540f3802481ab1ec40048035007200cc1d88d3705aa19d42e68d5f18be046a045c7131d261d2203fc08b0ce601fa045c0c3008a013c36c8035007234dc6a786d307a61b5203fc04f00a61b740618611036e0362029c045009e002401a8039006e116c02986cf0dce1b641038d6f084201fc33a86cb0c260364102817d1a9203545ce4053801201140618035007200cc02987c10eee042c58d8393072e1e8c1e987ae80a701140a18009011634fc2e28053009e00c4083408b808a030c0048035007200cc38987691ade19d42e681ca808b011409a824f026a030c02780090286024436487130116046a09ac1350186002401a803304ae08fc0ba856f038a1d2412f90630ec2357c0468cb0838b095c0e280c302ea022e69f810b0b9a172c3438623057a09c404541c5818605d4048823f04ae00d401982690bfe172c0e24269812241bc1b94175847e095c02280c300121ddc13481750f9509a669f85c9187641bc1f087a2847f04d4022823f219e1d6a0bac135008a1d6c12f8175018508fe09a80c3012215bc11f81970e7e097c1348d62847f030c1f080c304ae04d4004823f0e921d3469f808d0b92197463d83db0e9d08fe061856f047d09a67af83f71e4d095e02780450dce030c2b781350d9a08fe2068d62826b013c09a81430d92079c3698e930c1e1974061804f006a00dc1ed8eb920d61b520f3c3e1018504d606183e1026a00d401981e70286024408d8d5b0049079e022803500661e8c0f386110b96357c12741e7808a3a4c1274135808a04d40618035006e34fc2e28cc31d2608fc13881e684a7050c38c41e783ce093e0a1873083cf34fc2e686870117022c74f41358186013c004803500661b3c0a181e70e250116061804f001204d402286cf0ee2103486783330e92032c3b2851f074a33fc6258434808b00d401b8135049e34fc2e28cc31aa22fdc2a480c3009e00c4867911d0e6a01144e6424fa19e013c09a86cd01b2184c36291330daa08761ed80c2840f013c134825f0006081c10e86cd01b21b543098eba843b00d401b8d3f0b8a173466186871aa231643a742078186013c004803500661b3c389874903cf3a4c30885cb0397357c1f08760826b030c0278009006a00cc09a86cf0eda15d42048d6320ba1d243898e930c22172c6af83dd0ec104d686780c3026a0f8c0cb41358186013c01a8033006e354430885cb026a051436e81c59abe0dca0a2c3e3018504d601a80370186081c2ba840907ae417438d851119663a62091c035006e1d5c6a8877081b3013c0048035006e1b346a886ce81af05142f340c38faa0d6406180312351030e3ea84bf0e0e013c37180090eea1ef40618d3f0f92035c1ef87a081af013c3718009006a00cc0618031007234dc6af86750e5a184c10e838b03aa1d62061c0350072))) (q (q (ReplayFast.packedGroup 6 0x2ec84682f7087e089465a856b06fa0cdc7c984c100320b1406081d70a6622a435486af1096196c2c584f10766214a17bc2810ae636ec16382f7206e23f217bc4130ae611b421e88fc858f104c2b98299053615846d242818a4a14c47bf82c70532157c25b8da905010bc6031912e859305b416242c78a4a14c41628e511eee11da05dc0bb007e441205dc0bb088e112467d8333058a158c25a40bb8ae60b1c1648569053602ea164c4fd1aed0b1e12d857318a100d601a804682d305a416241fb83f61dcc42c886280bf43f47da405b80b6017c22b42c384ee3e420dfc1bf02350a066c183e483c3078447f418585ee0614511897b0fa621741408a71011a0b0c79a80770ade15d45538a9b0216316c7e28a95219e27b2161c02312f5093e7818e8306ca09ec0f886250c02163c15d82bd1e6e30a403780ef049d0616163885d0586050c4a781850962345423b847914e20ba40988740858f37740c242c38286253c0c281f103e6269c16389ec830b0614140caa3219212fc472418585ee01dc538889b11ca3cd43e9885c80770b2c01d9101143100ee50d82c3143600ec2618a1f0286248c26082e50276118c4e48185143a09dc16f86a90d5e17ec31e8cd7026211ec1648a0305d20bc45f08a12830b286c01d84c30602287a01dc18505ca00ec50e8305042d061650d82c30ec60aaa01dc305143e0b9450d85eb04e200ec10284bf1a9222ea01dc30505ca287c2f58a1b13920a0416189c905ca09dc3538bf70d5217bc50f82e505be050c491900902623bdc01d882d004e07cc0c28763009228543528d58860b0b9450d87630286248c25f88bb0fa604ec4168433139228540f9809f0602287413b86a90d4e17ec2f781210426351433b813102e2000c3504301994a0b92178ca1b0046280c2b8838100490b9650d82c305a628f450e42d393060b4c50c85171406286c25187630a6a1aa42f782cb0286248c0f882e5197e04c43e980231d4e231c4168543139210cc891830114290b961658a1b05a628644c18763143e192c14389c885ab098488942d39436440416142cb8586286a164c47b096a407c81742c3897e22ea0dac82d0ec60f6c5018a13070212fc45d81b5086627243fa8a14800f001c2c042b9800e3062148c0071fe909a6003836284bf001c2f24257800e169a129c0071945093e0038cf28487001c727423f800e17da07cc00701f108760038ca8840f001c2be4059800e01620f3c0070b41004600380108397001c2bf41c5800e1a5204dc007013504866618c450241070e55484bf11cd06de78d9108831b325c83741899c1e013a02ac05500f505d666d895a829b21a40a2cf3514f5048e79a8cbf221629ea05fc8d71e6a1f9202ac9b7017e01543e9883f1e6a432452040fd9e6e389a079c5350d5217ec66b88211e6a277a06ac5710045030e0858eb6817f013c7078a58816f12fc477407f897e229202bccd7197e25e202ac1431265013e52d8055157e015c25883db07c62a6455e8ab30702013c55c82ff08ee2f145eb8341066e0cfc30e9144809f4404027405780aa2afc24f83db1532050c4af87c3157a128c55c83e1093629fc4d9847908ee0e44174813105a5015655e8055009e050c4af886d1e6a432453f4055897e1f4c478404f897e23c2022cb71031206345b94039848e09141004037811a420c63d897d1d5e198a01acd8d065100ce5e78485178100c62898e9a801312fc13a4007801200c4354827700621aa40048bf10066001c46380b680671d0c01886a917e20022003c00700661d5c004800700661cd401886a90a1a14d424f875b094215548808ad8806700c4354860500120114019850d1ce614d40a3849f006a093c0a184970e5212842aa4035806e0024022803317d20ac4307403380621aa4004853902861c3401b80350bae3ae2003c0310d5200240198ce1000e00d401b80450012141c74c80310c3e339c2728742800f00d401b80450012141c74c80310d521814003805700aa39cc66e814d19c100ce01886a90012011439a8ce10d7e3c0c30f8fe709ca1d5a018c14301e601fc02780390066011415b803103a901fe0279003006500e601980390bf6002409d81c305862fac398404f8072002402785ef0bf6011401a807e809f013c16140338072002406a814301e602fc061803301b103ce0048131211a00e429c40d9a11a14e206ac0390bf600246c18131028602fc25f8bed0e5102fe01c85fb00121ba479b821305961baa03fc07f16be3a4c06c407f8e1e3cdc39a404f8bde17ec01a803709ea0904109870e807300e417a8039009e0bc4018841707460eea029c33b08f5013e6c180398d4e2fdc2f780310072013c02982ab0e99014e7498252809f1a9c5fb8039001200c40a187d3009e181c03f80bf08660124398404f8fa604fc0a18031055601fc07e832f1a66182c89891830be62ee201cc04f0186014c019c4bf028604f401c80350cde34dc2e3803100661ee439483330c16357c7c98e670dc1030e37b84bf0f3d014e0298039006a19bc69b86fb0bde171c0198e931abe1bbc5ed86c6809f19bc2f785c7006a00e40198143018612fc3cf84bf08f60ba4337865b006a00e469b804f0f7244e461387aa809f1f5c01c80350cde34dc004847b05e617bc02282b700621ee40918d891f0613f400483a517b6) (ReplayFast.packedGroup 6 0xba405d426f84ee1aa432d824388f6409c79d41f79e8a050c6dd82770d5217bc2fd803903ee011c46e89e519ae063c0988d0708f209c48138165045d07de0448025028609dc357863d0d5217ec16f81ed097e222c66b813108f623141748381064507b625f88ae8267135486040bb883241347f08fc900cd02ce22f82c71a39022605d80890ae20c02044c0bb03ee02240598133048609bc0f6809105c7050c745426f8122022406481328487024403f41ed81223fbc00b86ad0a6a1aa42fd80570d66189435386030bde38ac04784bf1162030445f4133817607dc04480b3002e050c04886ad008e26bc51688ed197e2fc47f781330d521a9c35989f30bde180c31280c0816702442a48055093e129c08e8ab51fde2b62044c3d903ee024401c814304de02cc4f7804704860b8c044813123463ffc0f6408993de022423d42e3848607dc24f8ad90286011c4f78091211a04c40f64243802e050c02381f705a627944ce88dd04e60ac430786211c2502ce1718017028609bc0fb853101660b4c25f88a1115e222c13982b10c420aec275834e816709bc25f80b3093e129c2508ad9119902ce0fb82e3028609bc04885330d52196c72d82e908f604c4059824285c707dc285850d1b4d09be7f780ba83ef36ec7be40bb817615c400b80d5028630041378f2708360f641bc82770d4e199416f81f7097e0b8c17b888911262f6444642f798e21fa43f18bd90fbd0b8e0fb84bf017615c400b80d5028630041378f2708360f641bc82770d4e199404888d711b623547a68c7905c507de05d8571002e03540a18c0104de3c9c20d83d906f209dc3538665012207dc53d8a8914e60e5c63c807a83ef050c05d8571002e0354600826f1e4e106c1ec837904ee1a9c33281f710ee217c5ec807a83ef050c02380bb05be31c205dc5711802005c06a814304de0d2401c887b1b76104c04880bb13de011c0fb85690876106c21f8fdd0a6e1aa41a28a7b135e3fac17b43458a6e1aa4337865b052e0c941a382e91cb60ce41a242979a3a2f8c53941f78ae2300400b80d5028609bc01c887b052e36ec1528066817715c4600801701aa050c1378349017607da1a4d0b7048a13fa0fbc0d50122050c2a48055094e07dc25f888f18e21f920fbc09101aa032625f88d68177050c06a80c905c60e4c05d8d710942210c4c782e91fa224da05dc0bb0a6a1aa425f85fb20cd032600b80d5028615c4600826f1b7600e425380bb0a6a1aa432d80c908f60ba41798f830a060e3c72d85350d5217ec0a180d50a6237941898329097e314c0f880270fc2236c37a869d03ee0d06238846f1c8e0042064c143094e03542988131065204c42538143017614d4354865b0bf6035404882431e6e0322182cdbb19ae08641558806807300e414083050a3615c40a180231ed90c162828c7d0cb6050c28d82810ae20d2401c82750122008c121ce8b033703a472d403986920a042b880910a4e148c29285050a9200e400b8305033637fc0f68131211a11ec17485330d521abc35386b30bde196c31e86030cca189472d80550402090c5158a2117b22f8420d90f0848701fc08f808f018212fc458420191da27cc4d78835145907b60598d71023a0ba40c2905b0bf6196c72d80fc8167336c1a580b283371494293828101220d2401c83050a0a032466d811f0a6e04c404686a908f6212c32d87b481933bac04687dd097e2052060cc43106a41e473940398502104c2b8819b0aba11b401c84bb066e037201cc2810336135c6dd85710046455425980c108f200e461b40c1833612cc140841309ae36ec2b8802322aa127c1b180391f26006414080910a3611ec1a082e90336135c6dd837d0abe15c401185230a4a2f1403b83490a4e08040608c3903da032411e824305fe0b748558a2e819323dc0648b7486c7008c61b84751c020d320cdc28122aa15c40488525096e12d41b1833708f6066c2b5843f21e90d8e14085710046149428d81c3096a0c9414085710046104c28d80910a4601dc1a4846d08360d8c5ec8ea286d312fc03d43638cce19bc68e8359816e2aea1a4c51b06922a3418284bf11bd0d3e19485350d66189435485ef069e0d4e4ce88dd106a27921a7c3130a6a1a9c30186a90bf612fc44588af18a6310c739802720f10d2628d85050a460ce40a183050a4e1494194813108f60ba41a282e3195a04c423d82e9097e235417f8e24868b4154712807a8673291408e84a715110ca619480098012222a194ccbf062b2674189c4bf11410c1606a82808603105460442f78bf6196c1d98ee71e6d0b1e1bf8dc085371fe44e282ec853302347ed42818a3614941f242438a4a146c3e981c28293077c0a44169862612d2022cb71008a1d5457640178ae6008c00b412f8a0604bc1d4801e802f3dfc0b485731b76005c2b38565096a0a6414d90f6830731c472d8868802f005c23c84d5212102ee2868509133635ec6388812802f04f47a28dbb002e0e8c61b832d1b7605a40c18e17017630da0c1c0171e8a36ec1d48c94802f36ec00b8753186e090c05dc0bb02d2060c25b8563065a36ec748843f22c9090e0b48c37065a36ec70b422580ea090a0b4c2811b760b1c112847702d211ea112c2811b760b1c11282c4806b14c401a422582ce15cc17a82e9050230046dd82c704b6104c24485250a0a)) (q (ReplayFast.packedGroup 6 0x462423b409b9c1e00d2044d0071c5a1b12035d10b197d014660b8d28806b0da403582231b760144076803504ee1aa42fd80090a4e360c098821303de089a028c03500f601ac0a18889118e029449e805102ae2482028c911006a09dc3538bf700a2401c2608f73126d01ae03d84bf006a050c035809b0176143403d80c10012030c84685350d521a9c35985ef17ee022407888d31c76093a078c035028601ec035809b0176030400480c3211a143429a86a90bde1a9c5fb8089197e38ac013865b08f60ba415b8dbb0c0e1f4c042858903b61a948d48be907f2396c4e840c38262050444488d3197e315c2728f46818300d46c181310286026c05d81411112315465f40bb80f623fc0f080090ae20f442088e89017612fc29a889f0d52358c2fd826d12e902ee62a8008813701ec04d81d9006a050c04d81e1014b4324004409b80d60adc01a807b0286026c004857b004612fc740888905ae1384084409b9b0634540988141093e32fc25f888880d701ec25f8035028601ac2868537006a050c03586a90bf6026c098814121fd026e3538bf70d5217bc2fd8035028601ac03d8dbb1d6211ec6c182f30012022404d88d3118a23348338dad0c9609c416a88ac8137360c23d86a90bf61f4c04d882b20de00ea04dc2e9006a360c00b86a90cb617bc13286070fa607ac89181712146207483289d08113222449e88c712224444153406b83c2005c4c04035820601ec01a823d108d019e20c8d8305ea04f434d403580f600d40358a6d00ce283c71686c5200e01dc25f910111a101ae01a8237018a01ec3c484bf11a210cc03d84bf11a200d452c80db2192292201ac9d900f600d451a406780f628d40338b1f14bd019e0338a6d039227642b9845b04ca098c49d8259108e456c68b8a5905020794524406784b2211c131893b0a9201ac1ea8a49006a27646348a5900ce0e942228d7680d70964423807b034a032c01a89d880cf0e9483990291ea234b201ac7890555003e07b83c10135002601c8dbb001209dc354865b001e00d423d82e92306029201ac009025e36ec01c813d02823f4c1048fc30072140c1c7800f001209dc354865b07660ba423d815f08ed003e0048dbb0072003c098847b230600d41508230806b003c098847b001236ec8c1803903ee008c2a1912302f20bc46928066801f005c01d8089004a00a400482770d66189435886830a62050c097800f04ea030c3fb400f804a09dc35886830d5217ec16f8cd70426279440f84f51c0500260148017028604bc298808902320374007802505a6266c29b86a90d4e1ac435985fb0bde180c3418035211a01ac07880bb0182314c00440c18a6e1acc31286a70c061aa42f78027018207b486640bb81762672078d08d0c4a36ec8d480230a86448c0b8811d01e220344cb8f0d12ed03c608f8f31219a207c78a89d080d7423403580230a8603c408ec7f71202244c6ae858281e332fc182406b8a620ca201ac53102620504121400f81ba0ba401481430232003c24f908d1d4a04c408e8caf19b638dc409400f8072050c09780dd05d200a400b80890a9214e435486b30bf617bc32d86250766396c61383b9071e003c00c813d1b6210d425d8055067600d40358201097e02fc447406b827a008c2a18d86806b13cc01a81bf191230540e5400f81ba0ba429c86a90cb60ecc1c78395184e396c2a480390a0636ec0a1812f01ba1a6400f807d20e6015408c821f22f214c404485390d5e18f41748029000a0c7c191835506fa0f941e7844d15ca32f40d78deb206212dc8478cb501e201ac007821d09162cc2097c19b030236ec01c820b003a092409e8f5302ca04ba124c19b030200e48828f948337066c6dd803904923c8c76642498a6202241f2419b8a6202240cd83e484870ce4194419b9b7600e47668331005200e40be8fbb074e0924179910305ce0f2c2b441198072133c25e90b7096a12541708c170232060483a4119a2020402071c20b100900f619d80e2805300f401482610832037a01ec029015202b401e8ff31d29015e01e826108f60b6c1798181049a4102020c26100ae441c020825480af00f40548118805300a4298808922720f92014c7d30052050c02b849f211a2b64098811d195e336c4c784a71375015e29c80570d661894354865b0bde17ec01480170286022401281bf026211ec1748e5b11d212fc10040578a721acc31286a70c061aa42f78017028614c4014805705a60ca41a980bb83da12fc450888b0a1a38ac6218e73004e41f202bc5390d661894354865b0bde17ec01480170286152405d8055033611ec174887107660ee427981cb008e080402b41cb897e182445288b1196e22fa0cdc1430a6204c402b8e8b04e902ee354865b033500a601490fb02fe43ec0c082611ebe02b41028fdf1e9200e434680b3a292019a014c2770d52196c01c87d31b763d140fb80290485029672a850280531f4c7a28dbb204e02ec0a182770d52022409887d3186e0ccc25f81f70bf606fc1928f451b761ac4341866f0cb6031401c8503071e0ecc174802919ae223c512829b203e3252014c3b3076a00a425f87d3018a050c44286ed1162084c04380b307e607d421180a5115a16fc17581ca81771f4c0fb8f45028636ec13b86a90cb617ec01c804704de04c461b8cd704260ccc19681ef214e) (ReplayFast.packedGroup 6 0x322079cf35005d02fe16f802f00d601fc4188c710075025e017806b00fe025c41882d3145a26140468e2b097e127c75288be812f025c079802f00d612fc05f40f3805e01ac0a64097805e01ac0a6806b0012013c021845b0612025c13d8279118e25e204bc06d0bda14d2036c6a70d662fdc3128f1f1a9500be0358009009e050c03f892712b600bc481827b1dda03ca017c14312b601ac03f89270e3e002402784bf005e223c13c82ab122d01ae1ef804380fe050c021806b012e28b44ad886913e6042c0368abb1e6a29ec88581f319ae17f430082730d6609dc4d7406d8286256c4f9807f145a21a408581891f8a0234036409780d6010c03f8143012e249c41889cb01ee013c08c8a2f023a06d4046908307b6288208ec07f009e04641f08a2e823301fc00484bf219222fa07bc06b012e01fc02189cb0286249c41880cb144203dc5178f3507aa00ea07bc07f012e12fc51e88be812f01ac0a180970ff6042c021891701ee013c02a8229070225742b7811904e616b4481411982861fec085886681ef025c0a187fb0086245c035810b04f2078c079c95922023a2a04bc06b008601fc04b882101e6152407b886b02320ab41ed82790a9207ec2278bb48233010c035809701ee21ac0798549042d03de021806b012e2084079827917f613a42708e5281e7010c0358097104207cc0278055031221ac00484a722163b7a04bc10b012e013c02a82291c1e27d425f88ef01ee0e040858c231c9217fa04bc10b097e025c07989f51e6a09744ef83d513d503ce0f982791f8a17f4098908d0cae03dc4774097897e042c04b81f304f202247e285fd011a04c42f38d8314f1025e51e88b080d7050c08d807f0086065c5148aaf10ca01ac02790f31c1e05045588d83001101ae557806b135a07cc0449059155a09dc55885e71dae0f8409882e90e820092035c06b009e38b43628f03098212dc0b884e119b901ae2a48055023a383c558404380862abc8798119008703cc035804300fe050c04b892712b6048c13d803522e20f6c4a641238286256c03f892700aa0e044638149111d025e021818900d603cc021807f0962025c51688c701af12fc45f409783e2042c13d8f3d0bf901b61f08a7a80d7025c09d89ae8087050c079809700d626bc55d80d7008501ae03f814300da249c51789851e6a0b94076806a80db04bc09d8123028601b408d8109118e077c474406d84f6042c036413b897e231c452412f80aa04bc4d689b1021608a2097c055025e050c4ae811b0a1a129c29a810b0702395a097c055009e0474091c8c7016d047600484a700d503ce0798868812f025c09180f381e61b6c1554097824601fc25f80970ed60aac45f4097824612fc04b88e902331ecc1554097812e046409184bf009e040c08588ef0dfa047413881e3024f126c47541238246025c1ed8aba824701fc5168aaf10d2042c04b8abb0232013c5648a970a221e6c138811da2323d3a08cc0970a9204640c48aba8233025c1508ca522de02da079c4bf0fc9025e079813b01e6149c00482770d621a0c03f82df023228b4557886902161184232809708360df42a18eff186a12cc7ae41198a92015413b86b10d0601fc25f88bf11d23c543f240f381e6040e86a82aa81e7050c079888f097e256a079c04f01e623a447687e51e6a097446b839d11c503ce027807f01e603fe25f886881e703cc25f814481e703cc13b86b10d0612fc516810b073a362c54b40f3897e2aba05dcdc720bd01fe0ab807e8137118c183407f817601fc04d80b7013601fc4d8886b0286257407b80ff0a2603ca07fc111009d03de04690c914f903ce04d814300fe25744d881f10f7e0aac4fa827f01e605c425b84c11de20852079c27f04d6257203fc07f002e013c0a180f30e3e240c1558c6f122e1aa40fc827f0bde2fec887823a81e703dc03f8265002e013c05d80ed0a0e36ec15580ff026203ca07fcce10d5217bc2fd847b0556448c0b880ff21463daa07fc80f18e2265a07bd0c900fd03b6253803480ff02ec03f8035094e0b8c25f88a50fca31fc46b407f817600d425382e300d601fa05dc09b157602ec4d7886901af048c060c7fd211902ee0a1895a81370f8c01a814307b6026c05d894d12b6378c05289588177026c1ed80350176030454b89af031a21a2060c189006a026c1ed8de3037a030425f88e281830a7c25f88ea81770f6c1f08a6f1bc629ec53c80a59c1e0a7c027409b87c20f6c0a1811b10ca26b4012818d1525021628382af1dee40242c484c7004e061c352407b81fe0aca01ac03507c60294042807b028624dc11180351c1e03b2042c03500f602140a18223006a126c0768716810b12ac869407b806a03046f18085141202ec41589810136284406080350a3a179c03d80d7138e032c59a81a5140e0e947a881270286083c078c07d20e5035e03d808501761d7425f81d5117102ee042807b097e1f4c45c4085828601ec05d809b127a2984060808510921f4c7404085932a07c43c682b7006a042c25f88d30bce0aac09880850bf902ee060809b017601ec01a84bf03c2035c44f40bb818200d405d807b097e179c09880c302862222061cc5709c23d1a060c0a5006a01ec25f8a3d1199029605280bb947a00d2052c03501360da446983db07c20f8c0d288c5119600d4258807b0986)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef45d583e501d601c40d98b17077a0f2c03a821d06ae2f3a06bc035064246740b383e5077a035c0b58bca81af05740028c0d02d62f3c5978b6d17560d8407780e4819301640ae800502ce01cc004803507b21ae406b80c881cb01d403781b30439035e29986af0c7a1aa42fd813105d211d41918e25165e2db45d58b1706aa03ac03881b31e6e0ae2064c477017f05ac02c40bd9b7631448828fe5048e049430590728173336c4ce40978a0e046c05e8609002e106c8ac408b82820162039d0df1909019e86f806680b3022c00b847b05d2360c03987d3211a38cc18a80b9211a360c01a847b05d2022c00b8e33012e1ac434186a717ee1aa4337814300e614c405f8025034209d43ce80591c5502fe6c1847b083230e41698f031d06130420d84b5066e0cec072846c817342346c1847b05d2022c00b8e3300e61f4c05c4097801233841ba85348117360c0048479220a0ccc03987d317b63e4c096808b074a1ae4846853508f2360c0049105066601cc3e98bdb1f2604b404583a51ba613040b8908d006a1aa42f78097017e30e401280c9151e3d9c53940c9804a002425f83811b5e054446a40bf801233d41579012812f1aa432d8d83001211e4882833300e61f4c5ed8f93025a022c1c78f108117374c5818bb880e700d40a1808b012e36ec23c8d83001211ec1798f83014a005c143908d05d214e435486a70d621acc32d866f17ee1a0c31284bf1cb6228447080730742009408b803a814b18ac8828dd30302182c5814097811642346c1800908f60ba404b85390d5217bc32d80a5002e396c18984bf017e2382052cd830012029423c40bf8fc2013445740b9801236ba04bcdbb08f211ec1798d830012025c00b80350286022c84682e90a721aa42f7865b1cb6008c2a1912302e202dc0d08025163e0b4c67a806c816f252c42b8f0d13d1025e31591051ba605ec248801f0c1603c430b408b806a42346c18531028609d404580091ff214d4353860303e208ac35886830cca2fdc354865b1b06002423d82e908f2423404b885303060296256862a812f4234715847918e212b46c18009151e19bc3158a89002e4074539805907b20092045c99d18e22052042c40d002d01fe27a85070a1a084c48640738012228444586f511c2016408f40498a0e14cc3538bf71b7636248828f8900920eb41d5860b1bae060425f808b1139017e068801680b31084627842120a242945fc8d61050a0a0c6e8838304ae016432485c11a0635bc1f7839b064d015e89b8016809f1de48bc403d802e00f40274055887202d402f404f88f236ec1998dd3220a04943058d7706f6155c8a2403d802e44042a1802f88f236ec64083331dca3d4c05c860b123d005e017803d002e013c1f18a28809f005c1ed8035005e00f400b8a2d1442013c0528a2a809f00bc01e8a2d2202035a017c0171bba00ba01ec03d07c2005a01ec017007a013c01783e3006a015402b8aaf097e1f4c474405784f601cc8b88a7a80ab005c1ed802f152e12fc3e988e2809f062400b403d807a26bc01784bf0fa62292021c4a3006900f600b918d007a010c02a804f147a005a027c035002e0f6c00b88e90dfa013c471829f024d01566528016808712fc01ec017096200f400b85ad0a82150c7a982170f76005c290802f040a11dc7a78bff0d1900f600b8549031100a613c80851df5005e00b802f0fa600a406b8a2c8053010c6dd802f0fa6050c00b803d00521edc4d7895b11da09dc16f86af0d6618f431280551d62360c23d82f3156a00d400482e92306013c61789f322be37fc16a86790af609c454b845b01ce17ac15d8be106ca10b40ee829080ab010c01e8029135e09dc35485fb0286256c6dd8131027a084c0f7867904fa29ec06e82770d52196c1748d8e805300f40218dbb005e1f4c02a8057026204f403f802917de12fc45282770a4e1aa47b8850280ff015c09e8131007a015402784bf008636ec01787d3114a09dc16f86a9201217ec4588213040a13dc33c837911c623ac669803480af010c6dd802f0fa642347588d8308f60bcc004804f05861a9c5fb84bf11d63bb4803827105aa22c202ac02f0fa60b8a01ec043005e1f4c0a1803d009e01540148d830262015c25384bf197e223a02bc0431b0604c40ba403d8446010c0178143002e01fc4ad82b10c1e1b0478184c1096e12d40b890a313e6098466d813108f6015c20c803c80ff010c01787d3028601fc0848e8a80ff010c13d8eed005e1f4c0a181df111e23ac1588eb10d8204c478184e5197d005e03f8043005e055c7838017009e141c04b80b7017e42340988ccf01f902fe0218ce10d5217ec2f780fd13e623b44d7818f2145025e04b80b7816e010c00b804f19c21abc31e86a90bf600bc61c81571e0e12fc47488a51e6e00d4098838108f60ba419140b781da010a04bc04302ae26bc0608043002e00bc0ab89af1b7632fc0988eb108f610648a981d305e60a2484c801e80ff050c4ad802f1e0e3a2a035c261040a0a74128817720ed010e55d802f0fa602da017c04300d60f8c017835880d700bc021807f0286008c2b88575009e21ac517895d0f7e2aec15589f501120882017c097005e21a405f827700d6002402780c90fca01b4138827922de2082064c0ff005f02fc13b802f00d60024027905901e61e4c53d89df0556) (ReplayFast.packedGroup 6 0x48e004890a823f00244a4411d8012267a089c00911bd042600488f6820b002447940f780122302079c00911f103c6004870881db002456340e780122b4a06cc009140103460048a908183002445a40bf801227f205ec00912f902e600489e6816f00244b940af8012229a052c0091381025e00488368117002441340818012220203fc00911cd01e6004880280db002443040598012205a026c00910a901260048a8c808f396472d402f849a0732004c073001100a61028502801300a40a080230116436c8cc8029028200bc846804718e2008c86d87d301164404004804910c6061442f8ead083646540408ea6809300a40a080d90d52196c0178ef5184d00be01485310282008c04590db005e2c7c8cc83e4805f00a40a080d90d5217bc011854321b61f4c0048143005e231c75391a9002e448c0b880b6805f00ec01480230a860504846808b0a0e00bc2f585890982075c25a8ea7067606b2017c0290076050413c802f0c0e2792017c029028203643538bf70c0e00a4011814121b6022c88089e31d5a3a9c082804913ba460c07940298052088c01740499b76465a014c049211a04f4098802900120b7c6dd8047009a00944d0850700b2084c27c85370d4e46945fb9197002d016602482df001233444d0404d809235c4174804d0bfe180433086b320490136024908d026235c4174800905be011c0a1807f042613e4643404980b209dc35485fb0052011c2988dbb009204c409e821303de19e41f24049809209dc354865b023e11ea024c0091b5e00a401282770d4e19940048dbb02ae039c02682cb04e209e401a806d026211ec23c804923060bcc7b18097034201e40f6409793ca025c03cc2d5014a005a02cc0bf008d00be02c813119b6011a014c0b9005200bc03c8016805f00bc05c8ce10d5217ec6dd80470012050c20480bd083602bc06880c100b204c464a8f2b0219034600e801b0bb5030600480af1b7637d41bc862a817b00bc05c8cb317f902e60178029008e0b7c6b882e901da03041ec90c2809b12b41bc901f010500be0048047009a00a405c81311e5e336c01740b9a11a11ec05c808185d238cc00b402f882636ec09e802f002e02f443f89c30102464a05ec035094e01e60748e32805f02f403c8543095a00ba05cceb100f101360238009009a016409880b919b625fa05cc0b9009a0164098804719ae180435980ed0a7102e602680590262011c0048cdb138501360048029008e09dc35486a70bf6196c332804d13fe417c66b887f02623ac401a8acf08f60ba41ec90a9155606ec057404d82ae013400488c2809b002402684bf116d013613b86a90bf6011c66b81311d6200a4611808f00121acc31280f703e617bc16f847b097e055417486a51c66341c120801704e2027480d9072805300246d780290076045c0238143005200ec1458059026230e4668810c8053011c6dd8c6f0d4e199402682df006a01b40988eb108f601248c1867901a23e4c1998017012e00a405c89e281a336ec0368131009a11ec8c180490cf23ac401a8c6f0d4e19940048079002e025c65680b9a03a3ea204bca89203a29ca03ccbdb0c5501b6026803518de1aa42fd8dbb008e141c7119135042613dc27c81ef03ea01b44f2805f0cf20de47d68109151101b601a8dbb097e22bc02f867906f23eb466988da809b011c02c813119b60c4c05c404985be011c824915f02e23bec663404781a201e400481430092050488080230116436c06c8047009a055c0828ea70c56460c00b86790245013646380498092055c13b80d10286011c25f888700da09e44428205009a017e0c09048809b050c4458047006a36ec13b86a717ee1aa433780d100f2002404b867908260de4446906100bd01266dd80d100f200240a18047006a0164253813d19c21aa435984bf0bde189444588830fb6025c1d084130092221c00b912b009a2212068c1430a6209d400481430e66034413b84bf0d52226432d8ea7020a0ba48c18f63023903460a184bf0116226203cc143001201e402381430fa6332a03cc7d30286011c6f2807907b203c400b85070fa6050c02380351dde1aa4353866f17ee034417640f1996601e400480af08361642057c0af1bb210543e98c3901e2452c00e813d1f1e375c02c918302262ee40aa8dd31f9613f4653822e80f3050c023811b18de1aa432d8125002e01e420d914b1f1e047e174811e80f3050c0238079023504962838c6f0d4e2fdc26286a90cde196c0d08dc91da240ac72d41238d4e2fdc354866f01a2035c48a827900d9047e72d83b3002e0e3c8b6411d9296309c4aa410d9e6e335c0864119a03e36ec00f8c8f060e40fa04dc09b0969042613b86a70cca1abc34582df04460bfc63c848d091e0f1c0e0814b0b6a383207fc17b2209015630580551f2d039e16f85eb1d86130407340fd8802005a07bc1db20fd03ce893867881e3098440440e79ba6005a070cdb301c23b62072c895011a237206bc0d7147a22f206bc0d70ece321206bc143124a035c4178a271e6a00ea06bc7d31179024604880168193046c401891d20e2254a05fc073019214e4357863d00b2057400281670a6200d405f82e908ea0c8c18f8b6d17560d541f281b3162e2cbc1de8224817f14c402c8073019214e4357863d01ae0df40ae800502ce00d405f8b2f16da)) (q (ReplayFast.packedGroup 6 0x6d2004c0d5118e01741088025029a002402a83910bfe198477a83b680bb012c1ec8025027a036c0cb405580120aa2025c1c300ad00d60958043006901066358d06807f02dc7a84017802a005c0f283d50312042409d803f028a0f640dd80ec807f096c8d58017008202941ea804903ca062402581a3007d012e00b81e5008202941ea81890092068c0254041802e079410883d50342056c00b8109002e07941ec813b028a03b40c380e0802f12fc1ea81e5031a03c400b82051f6e075c1c78041043204c423d805f191d010680f83d5022603c42ff8661076e00be1748172802f07941ea802f002e12fc0978113015e03cc07b906f04f617e42fd8bf70c3e3c7c781401783ea01040f2802f00aa0f5425f812f0226063408280f7021630f404e81a3002d01060f2802f03ea01042a0805507aa00e425f812f022606340828c5302163b042ff85fb0d06187c15e8271019e15a202ac1f501220f5425f8113031a068a020c4bf01ed00be01781e507aa010401f84bf0226068c0574041897e00bc1ea80f300820f64025c0570246021408881191a0212ec7e08529033d01060898117020a02cc62e403f83863e8a017c1e507aa12fc0c6402b8116023405c401b9a3a0fc404f804c802b005461c806700a9005601f8015083236ec0178019003600aa017c2610106012c256833105e6047a00eceb100ed00561308205003a02c40338041007e36ec00a84bf01ce038c33c815f00d610a42888239229201dc174812b187d00768c8803f1b76056c13080ad0095005600a802f003a040c05680df04c203c4025cc95003e3e0c04d9140805f3fbc02e401d803a040c05680a9002a037c02e826101e245547d38f231fba00bc025833c8207098402e915502060cc464082f3095a047e8a491448207098402e8415002a03c40718289003d037e61c805d80ba0054059c105026a042202ec015020a02c401f80f30842019c089841900ba02746ba8c64808300540204055883201746ff803f0af6005402a80ed097e041202ac015007e07b40ad80ad013a02c421080b3009202946dc85130ce61b0c2a684c100a902ce00a80b3097e044a059c0b1084202a404e8dbb1b7219cc3618ed5121e01da058c0b101650326065801e8167032402ec26101bd011e07f811f024900fe6dd8dff008e15642ad84b7007e12d2023c261008e3f7c128817f0302012c05940478416011c025c2f32081011e105820d067a098486e9149071900fe033803902fe00fc259856d054a40d2020c1b10225005602080471ffa2ca405480150602040c3ff4015808e3ff40258b29015a017420a817d002a0d0c34d404b9a92011c5948205016202747fe804b0ce21b048838d57064a130469b80d100763c0c08e404b987607fc00181ef1e5a012c88f404782fa012c20c8dff1bce15ec160804683bf077c5e341f5897e02ba0f6c0f3097e039a0f5c0c1097e02fa0e4c1c9042907960a1800282a7054c0a58b13213e2c420f0c3e307be30e40a18b1f02c612fc0d041df97920fac5a741dd9e360e320ecc123010a3e4c09280fd0032382a0ebc52d0051049e0428123024d005e05b81c3002d00d618e803483ab0c8401a41d3864600d20d4c2f90069069617d803483370bf401a4199863200d20bcc3830069054e18d803482970c5c01a4135870200d2095c2ff006904a61f383ae802f100c00b4127880a005a092c407002d048e1998016823f0cd400b40b5816a005a08cc441002d04462228016816302c400b40ff8756005a065c3ad002d03262078016816f0e9400b400f86c2003a04dc129013500ae130821a800f00ac003409b82a604aa03cc52322f901566dd8e94808f43440d440318a46405a001c17900f203140cd82ab000602dc04d803100aa046a001c19b2192066c0bc82ab00f203142198017023e0324001915500f2032c093811b021609d40cd8ea7006a0ba41c08046819305e403c80c503360aac219801701fe035406440ff80f203140cd8179055610cc00b866f0cfe03fc06a811a81ff052c0658127159601e2065c19b163e046c04d8111016d01e603c87d3033500c600b812507ce05e40cd809b0fa6046c03c8b1f034a049c13c86d702960f4408f80cb1a6e0c9425a84bb098205c40188e990246143c80f8077095a0662065c2790cea19cc30986c31aa240140b884f50269015620983330c560cbc67e80548137066c0bc8275055604943e980790a92026c06580170296103419980ff0c56182c67f8ea903a5026e3e98079118e0494065814b07aa047c3e981250842116c1f3817900f2069459a91290196048c339814b0d86407c2d48b511daa066404d8e7d00ee124c64c811883a70e947a8405581fe015400f41cd825e042c07b41cb81a2047413f80b8839307cc0f880bc8387110c00b41bf8bde17ec66b8b391a0d06ee08580e0836b440403b4009801242ea064c009019106c60048202806f002401b41af8012070a0d2c0090655065600481948157002405541638012058a0d0c0090b5501de0048076833700247b6418d801245fa0c4c0091d55061e0048e9c830700240d8417980121cba0bbc0090e0905d60048a7482bf00245544151801227c20a6c009153d052e0048952829300244e74145801228ea09ec00910e504ee004887c825f00243f64127801224b2092c0091239) (ReplayFast.packedGroup 6 0x63c66e80a5203e0a4a00dc015017d00663e98279021200640c9818f0082339a00cd00b03162de2009c0dd00120044024815f07ca004c20982e9184e19646228019064a0cdc14b8f1d0836039c2b8846c803300240af82e90092309c32c8bf700220f940098413096a12ec2608019002a3a1c0738143007234148a380030342091403b8dc51cf204ac6ca4019896a12ec0e7800902be0ba40248c270cb21994179801107ca004c6d48f9308f20064096812916061fc403b80390256311c0f64013882636ec0488123002607b425a84bb05d20bcc28884c102e2309c32c8bf7198615342a7841b024e03f404e80cb003e060405f81951a8a216c0014013824612d425d81cf010a11ec1a68da9002a32d2008c7d31b76002402488c7028604ec05f805f00050026008800908b636ec010801d003602140918547096a12ec023806b003e032c03e80fd0a060dec2ab80130a52451200dc0110286000c3e988c7001200dc00d80b90056022c01e8c5d0cc6196c06c86010cfe117c718841b029237c40e4401b806e00746dd80110286000c3e9800900463de4029860f0c2219cc341801b08ca10840188139021605d406887f3007500c632e8c3b0022050c00187d3118e01340188e5a80a7002401b80231ef20044010814300061f4c4638053060e0154026817522ea027c80f82710cfa04740e5841b04e600e46de803a80ab0044004802100a60c1c198803700463de40a180030fa60e4c7d08fb9083601540b8805902420a6202cc06d01020ea401c90b71e1e0f3a02ac1f304763514138809f00da02041d4803916323284259830d079d014e004803700463de46dd80110286000c0f980210fa612ec0b8823b1a8a09c404f804d00da0e4c7d08fb90102106c01c85690a8215cc03580971d962fa402c4023806e00440a180030fa6231c0048325097605c401186110bfe351404f83eb009a3ecc018c2e908f604c40184023806e00443e980090cc21a0c22f846508420fa40118ea70a820ba41d980d1009a307c085803a807b02e40158dc8806f04d4004403199ae00ac10c401d803a0042010c09b003b150c011401183ca12fc004845b016600440ab8113003a01dc01080f3091204bc0338f7f006e01fa010d18b0f0201fc20d842100ad007625f801102ae02bc0f880090422044c0108eb1095a3b6c0f6813105d23cdc6e185f902c6311420c8c0704ce210401e4011897e044c004803109da050c0018055018a005400e8011020201da008c4bf0226002401884ed028601540628003002a0074008804b072600e47a28dbb08fe014c7878c37192a0c941d48faf1f71004625f84ed028601540628003002a007406081af14860e448418077010e023c28a812b0021015600180f7025e019c75981ae8063079425f80f70226002401881eb002a005c0e6818d035e33c415f4031897e03dc0048031039a063475f4031801212fc08980f7046e116c062801d00aa01dc03c91470166305c192812307263ee420d83c90061015611b8009097e044c7a2847f00a604c461b8cd713720c9409185f90bf602bc1c98c450c3e2f941f682bb00fe106c1388f0f1c6a35fa029c4bf0226002422d847908f6127c17480b3006a01fc0258e5b0cbe18f40e94035984e18ec01a4009897e002406280150fa60414089817701823d1461c8143000607cc00e809102660f641c981af0616310403c8087011e01dc09585150022014c098847b05d20d0427d4053818a005461c81430006007425f80f7018236ec4dc8f7d015d004602181f3097e05dc27084ed059a11c423780110bba04dc66b81d50c7e17fa00ec4bf01ee03040f680530c1e184c61d86c519ae401c098801c80a712fc05581ed01ee0304683906d02e212ec0838123014201540f68171020e12fc05580f71e8a03046dd80af00a601dc1bc901f1bad014e0b884bb065a12dc25f847f0a1e078c07d8cb902aa40e40378c9d03b604c42cd805315d101560b884bb064a07cc25f80c3046a3c0c7b48f4b00de1b0c276861b037210ac0cd8366801336ec004805504ca050c00188c72356020c0124055801212fc082811310b6104c0f0912b0006019c25f80c10006044c09780bb00fd002625f800903ca06340898067035e01547748379015d019e09780170182036c02ec0b703b1015625f800903ca04bc07b807700aa005c02e80c1011207b202ac077097e07940c681af178a04ac588400983ca36ec00488c700aa019c041c13d032e017e02f80db0109019e6dd88c700ce015420980830116025c0c1808103e6050405484b5097613040b8855308520f6403640a984f211ec19d81bf035a187c151409b9b9e04fc6c340838726231c6dd805f01b2052404d8f23096e12ec0838325065a020c00f88191b9e0ba419d8fd1182a069c05e81291d1e114a041c08d015a3b9c041409b9b76017c046839302f6026c1928307015a04c423d82e9076e3f440548658815b086406185f9015302f4622901f1e3a054204dc17b1b76017c25a84c100d6007c77a8083811a0e4c1db8fd10cb2198c05e8bf70c02407c10a815109ea3d92035c2f3033a3e72033c413024612d425d817b008e019c89680ff003d019e20980cb016a10c407e405fa0be036c2fc8123198612ec0b8817b1a8a0274023c0470192049202ac8c701a200ec02680b90112))) (q (q (ReplayFast.packedGroup 6 0x59c00080210032001400f8007004a0d5c0138003800604ac0068b270dca002c07c4003801204c400083bd003200840018143003600e4018801300462e4c2778bb6804f009420d800902ba04c400083bd00320084001814304e200bc65c80a309a6006c01c80130046139c5c9402580020ef401080030032009401a8bcf03322f02012c00902ba059c00083bd0042000c00c80250022028c00d803105ba06645db4025801205740028021000600645da80330061007e001842f19560e1a000c01f0002003e758802108ee009c00b815d06e1000600080170309000601080030032003c00b89ab15422aac01080030032010c09a80071ea633bc00081592171003e00b80210286003c4d48951004a13040278168804b07c413d8f6918ae029c7a5400f804a008400180190986010c09a800719de00048cf8bd504f6003a012c0210006006454e89a50986010c13d8bb7004a2f4a00fc017003d008e0118ace8063006c0188135159e09ec4dd4025805e32e200dc01b026a0092008c0111b2d00e608d813512d1000600081dc806f000464d4035800206da018c001035500be0008f1a80072f7c001402d800231da015c5210005009e28e8002804b0004519401f8002035a00dc001146d003e00184bf147a228a003c0030002007c5df8031174e00bc01380050366006c2908223000e0f8c1ed816b16563e641198b1317be01d4007820518ee2f2200fc0030036088c0138005000e0f8c1ed8c17178e00c45d381b3005e05ac5958f9916262da45ef8075222a03ac11f835d1791006e0018001004e001400383db006200b40b58b2b16262da45ef801b08fe14740a7853f17661504156801f182e3484280824b0049007e001851d0932074484d401b800600045958b6901d6001c0b58bcb17be00c45d3802f005a009c00283e307b6006c1888bc7177e0d6c2428e3d003e00aa018c167000d00b6000800306a22e9c0168bb31c1e3c6a016c02f004e00140d9802d0062079c0058b2a806303d4595402f80de2da2015c027000a06cc78c81c4804f0574003401f878206dc5e44007800200bc0158bc716ee007c08a802d16562c4c5b480eb004e01d40188035177e0b6412f8207000e2ecc2d883c1038e168c5e4822300f500d600185e7000636ec1ed831100c60142018c00316562c4c03a8b77004e2da4075802b178e007c08a8147005a0f6c5d3816f036601bc25785bb177e36ac6b3830f179a0d7c1688252805f000c0158bc716ee007c08a83db0a3615bc5ef84af1aa62efc0b68b2b16262da45d380eb004e01d403781b30b7500ae0018e0f00060f6c60b8bbf16ee007c08a81470056006c0b68ba716562da4075806f04d22f3486284b3176611f45cd401b80060f6c60b8bbf1796006c2428af7030a2cac5898b69034a06a404a402b9c3a000a00fc01f0009009600183e307b6049414a81de803f059423c401b80060f6c19d8c171776052c5df4009804211e2000c00307b600ac1be8035004a04d401b800106060b12000c00307b600ac1be8035004a04d401b801f0aee1c9465a81570036050c039800100122f9c0b0815d008a03943f54001800609c40ab85770e4a37846dd8505004a05e409a837d003e32d400d801d04b60a3c1468d13059e00bc0188167084a1f1466c86c10cd20e647678d35065a3f045a890950002214457c86bd0d110026001827107b6055c00d801d003e3304188800903d2114c66a80a3212a21da004c02502ae007c004814300e605bc098810d005e00c476485f8806f000c012801f0aee1c9465a815700e6006400e800902860adc0b682c902ca05ac0178031059e09c400284250f8a336412d86bf056a43342fd85ef1752214457c80c70d3d00d6001802b06fa007c2bb8725196a0f6c0ab80190036007415b8b0516022b540758035162e05b4164816502d60b3c5858005160e096c0d98191056a2c542fa403582a606645878fed162100ae0158003003e15dc3928cb5056e2c4c5b48b2b15ee03ac0668069021e138c2e84031803a007c0048073151e023443f402f800601cc1ed800910be0234539402583c2007400f800900e60adc012808d03f900ae00180dd066e00740158de3228900ae001801f01ba0cfc78b90568047109456040218962000a00fcddd0005006e6f180028013000c6f18009037a000a004c017028601cc004893f128a251c00e894b0036006408d401d9c1e000a004c0031c1e03a4004401b826a462a004c1430032002408d401987c6000a004c009002e050c4aa897112da04d401a4009802e050c0048c2b05dd002626080090969005e1ed8002802b000c28e84ab06e23b5a009c185136a10944df400380e6000a008c06118e900261928ec70245000e0048015027601240098143000606840088017021202fc0f9805d0726027c09085c50bf2024c069401580321224004801b0fa60054009804903da30e4076801d08420084768832500ca11ec1748e5b0cb22fdc00f40218ce61b0c00fd16902ae029200ec12300ae12ec7c98fc1025a00fa00cc1e500120514004801b03e61f4c00a80130032012408481ed1e8a00e4025801d042617ec61d861f0132007c0c590d6803f002400d81f3002600643e98109002a3d140f68039003a084c2ff86610bf2330c02580491b762fa4052901f005e396a00ecdbb0326) (ReplayFast.packedGroup 2 0x431473f90e3006d000e000802b044600240b58f9902ba39fc0028029006e0c441c680a3000e061426980032342070403881c501de03ac596400396ca2dac1e08b208003002400083bd0006057400a400380120004010801902ce0574006800b19de001c0138005004a0d5c001400d877a461a005c00902ba)) (q (ReplayFast.packedGroup 1 0xb4102823302ba0022002c003000200ac008805b046239a4813400380060004015800502ca39fc1168029006e32e2002c479000200ac7cc815d1972) (ReplayFast.packedGroup 0 0x7400c800f002e000c000802b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26726 : (runProg 6 (evenMask 217) (s26726,get4 s26726 0) p26726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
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
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h84 h102 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z587 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26726 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4949 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1270 121),Z5586,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2342 u125 125),Z3570⟩,⟨⟨(R (R Z436 u74 74) u75 75),Z5056,(R (R Z436 u74 74) u75 75),(R (R Z436 u74 74) u75 75)⟩,⟨Z1568,Z5769,Z1568,Z1568⟩,Z2619,Z3760⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5317,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1779,(R (R (R (R Z7043 u28 28) u74 74) u75 75) u92 92),Z1779,Z1779⟩,(R u121 Z2963 121),Z4235⟩,⟨⟨(R u117 Z1067 117),(R Z5431 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,(R (R Z7588 u28 28) u92 92),Z2047,Z2047⟩,Z3323,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4971,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),Z5617,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,Z2404,Z3616⟩,⟨⟨Z615,Z5212,Z615,Z615⟩,⟨Z1592,Z5801,Z1592,Z1592⟩,Z2671,Z3839⟩,⟨⟨(R u1 Z830 1),(R Z5340 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R (R (R Z7192 u28 28) u75 75) u80 80) u92 92),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u121 Z3048 121),Z4285⟩,⟨⟨Z1114,Z5472,Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R Z7688 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385,Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4995 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5664 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2438,Z3661⟩,⟨⟨Z650,Z5245,Z650,Z650⟩,⟨Z1634,(R Z5844 u120 120),Z1634,Z1634⟩,Z2825,Z3883⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z5374,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u102 Z1963 102),Z7334,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 Z3202 126),Z4351⟩,⟨⟨(R u7 Z1148 7),(R Z5506 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R (R Z7751 u28 28) u92 92),Z2207,Z2207⟩,Z3446,Z4647⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5027,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1536 126),(R Z5692 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3713⟩,⟨⟨(R Z702 u80 80),Z5276,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1698 65),Z6929,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u54 Z2882 54),(R Z4111 u120 120)⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),Z5398,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u7 Z1995 7),(R Z7437 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3256,Z4431⟩,⟨⟨(R Z1203 u20 20),Z5544,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u108 (R u76 Z2284 76) 108),Z3501,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4953,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1277 121),(R Z5591 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2377 126),Z3579⟩,⟨⟨Z457,(R Z5196 u100 100),Z457,Z457⟩,⟨Z1579,(R Z5780 u120 120),Z1579,Z1579⟩,Z2629,Z3769⟩,⟨⟨Z773,(R Z5324 u120 120),Z773,Z773⟩,⟨Z1805,(R (R (R Z7097 u28 28) u74 74) u92 92),Z1805,Z1805⟩,(R u57 Z3020 57),Z4248⟩,⟨⟨Z1079,(R Z5444 u100 100),Z1079,Z1079⟩,⟨(R Z2054 u38 38),(R (R Z7592 u28 28) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3333,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4978,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1364 u28 28),Z5625,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2413,Z3632⟩,⟨⟨Z628,Z5221,Z628,Z628⟩,⟨Z1598,(R Z5814 u120 120),Z1598,Z1598⟩,(R (R Z2689 u20 20) u50 50),Z3859⟩,⟨⟨(R u65 Z849 65),Z5345,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),(R (R (R Z7251 u28 28) u75 75) u92 92),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3058 121),(R Z4303 u120 120)⟩,⟨⟨(R Z1126 u118 118),(R Z5478 u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z7694 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3412,Z4603⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5001 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1484,(R Z5670 u100 100),Z1484,Z1484⟩,Z2443,Z3670⟩,⟨⟨Z654,(R Z5250 u100 100),Z654,Z654⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5851 u120 120),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,Z2842,Z4059⟩,⟨⟨Z928,Z5380,Z928,Z928⟩,⟨(R (R u102 Z1973 102) u118 118),Z7350,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3211,Z4371⟩,⟨⟨(R u71 Z1165 71),Z5511,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2217 108),(R (R Z7760 u28 28) u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3454,Z4667⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5033 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1544 126),(R (R Z5705 u100 100) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u108 Z2486 108),Z3719⟩,⟨⟨(R u7 Z707 7),Z5285,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6962,Z1712,Z1712⟩,(R u54 Z2890 54),Z4191⟩,⟨⟨(R u84 Z1009 84),(R Z5409 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2007 71),(R (R (R Z7448 u28 28) u80 80) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3260 u125 125),Z4439⟩,⟨⟨(R u84 Z1213 84),Z5550,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2306,Z3517,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4959,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1288,(R Z5597 u100 100),Z1288,Z1288⟩,(R u126 Z2386 126),Z3595⟩,⟨⟨(R Z461 u12 12),Z5201,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1583,Z5788,Z1583,Z1583⟩,Z2644,Z3823⟩,⟨⟨(R Z780 u12 12),(R Z5328 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R (R Z7130 u28 28) u74 74) u92 92),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u57 Z3030 57),Z4260⟩,⟨⟨Z1088,(R (R Z5451 u100 100) u120 120),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z7615,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341,Z4559⟩⟩,⟨⟨⟨Z194,Z4983,Z194,Z194⟩,⟨(R (R Z1390 u75 75) u92 92),Z5631,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2426,Z3644⟩,⟨⟨Z635,Z5227,Z635,Z635⟩,⟨Z1603,Z5821,Z1603,Z1603⟩,(R u114 (R u84 Z2707 84) 114),Z3863⟩,⟨⟨Z864,(R Z5354 u100 100),Z864,Z864⟩,⟨(R u117 (R u102 Z1903 102) 117),(R (R (R Z7256 u28 28) u75 75) u92 92),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,Z3071,Z4311⟩,⟨⟨(R u7 Z1132 7),Z5486,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R (R Z7735 u28 28) u92 92),Z2136,Z2136⟩,Z3424,Z4623⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5016,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1495 u125 125),(R Z5678 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2449,Z3691⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5256 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1659,Z5868,Z1659,Z1659⟩,(R u117 Z2863 117),(R Z4076 u100 100)⟩,⟨⟨(R u84 Z944 84),(R Z5387 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1977,(R (R Z7359 u28 28) u92 92),Z1977,Z1977⟩,(R (R Z3234 u61 61) u64 64),Z4391⟩,⟨⟨(R u71 Z1172 71),(R Z5522 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2269 108),(R (R Z7767 u28 28) u92 92),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3470,Z4704⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z5039 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z5756,Z1553,Z1553⟩,(R u57 Z2522 57),Z3737⟩,⟨⟨(R u7 Z716 7),Z5291,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1743 102),(R (R Z6992 u28 28) u92 92),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z2903 u64 64),Z4203⟩,⟨⟨Z1023,(R Z5416 u120 120),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z7502 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3293 126),(R Z4459 u120 120)⟩,⟨⟨(R u57 Z1239 57),Z5557,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2319 u46 46) u61 61),Z3545,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4965,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5612,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 (R u102 Z2394 102) 126),Z3611⟩,⟨⟨(R Z517 u12 12),Z5207,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1588,Z5795,Z1588,Z1588⟩,(R Z2662 u113 113),Z3830⟩,⟨⟨(R u1 Z821 1),Z5333,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1824,(R (R Z7173 u75 75) u80 80),Z1824,Z1824⟩,(R u57 Z3034 57),Z4275⟩,⟨⟨Z1105,Z5466,Z1105,Z1105⟩,⟨(R u57 Z2099 57),(R (R Z7646 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3376,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4990,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,Z5645,Z1461,Z1461⟩,Z2431,Z3651⟩,⟨⟨Z644,(R Z5235 u100 100),Z644,Z644⟩,⟨Z1614,Z5831,Z1614,Z1614⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3875⟩,⟨⟨(R (R Z890 u20 20) u50 50),(R (R Z5360 u100 100) u120 120),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u102 Z1954 102),(R (R Z7310 u28 28) u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4324 u100 100)⟩,⟨⟨(R u7 Z1141 7),Z5492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7740 u28 28) u92 92),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3430,(R Z4639 u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5021,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1499 u125 125),(R Z5685 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2453,Z3707⟩,⟨⟨Z687,Z5270,Z687,Z687⟩,⟨(R u1 Z1672 1),(R (R (R Z6907 u28 28) u75 75) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2869,Z4091⟩,⟨⟨(R Z969 u67 67),Z5392,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1987 7),(R (R (R Z7401 u28 28) u80 80) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3246,Z4415⟩,⟨⟨Z1184,(R Z5530 u100 100),Z1184,Z1184⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7830,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3489,Z4731⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5049,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,Z5763,Z1557,Z1557⟩,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z3756⟩,⟨⟨(R u7 Z725 7),Z5312,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1767,(R (R Z6998 u28 28) u92 92),Z1767,Z1767⟩,(R u57 Z2947 57),Z4219⟩,⟨⟨(R u117 Z1053 117),Z5423,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2022 71),(R (R Z7528 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3306 126),(R Z4473 u100 100)⟩,⟨⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2332,Z3563,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4950,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 Z1271 121),(R Z5588 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2344 u125 125),Z3572⟩,⟨⟨Z446,Z5193,Z446,Z446⟩,⟨Z1571,(R Z5771 u120 120),Z1571,Z1571⟩,Z2620,Z3762⟩,⟨⟨Z761,Z5319,Z761,Z761⟩,⟨Z1787,(R (R (R Z7058 u28 28) u74 74) u92 92),Z1787,Z1787⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4243 u120 120)⟩,⟨⟨Z1070,Z5433,Z1070,Z1070⟩,⟨Z2048,(R (R Z7589 u28 28) u92 92),Z2048,Z2048⟩,Z3325,(R (R Z4501 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4972,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,Z5620,Z1341,Z1341⟩,Z2405,Z3618⟩,⟨⟨Z618,Z5213,Z618,Z618⟩,⟨Z1594,(R Z5808 u120 120),Z1594,Z1594⟩,Z2672,Z3840⟩,⟨⟨(R u65 Z840 65),Z5342,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R Z7193 u75 75) u80 80),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u121 Z3055 121),Z4288⟩,⟨⟨Z1119,Z5473,Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R (R Z7690 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386,Z4587⟩⟩,⟨⟨⟨Z247,(R Z4997 u100 100),Z247,Z247⟩,⟨(R Z1473 u61 61),(R Z5665 u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2439,Z3663⟩,⟨⟨Z651,Z5246,Z651,Z651⟩,⟨Z1641,Z5845,Z1641,Z1641⟩,Z2830,Z3885⟩,⟨⟨(R u114 (R u84 Z905 84) 114),Z5375,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u102 Z1965 102),Z7338,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u126 Z3203 126),(R Z4359 u120 120)⟩,⟨⟨(R u7 Z1149 7),(R Z5507 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2210 u44 44),(R (R Z7752 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3449,Z4648⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5028,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1539 126),(R (R Z5699 u100 100) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R (R Z2478 u46 46) u64 64),Z3715⟩,⟨⟨(R Z703 u74 74),Z5277,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u65 Z1700 65),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2884,Z4115⟩,⟨⟨(R u84 Z1003 84),(R Z5400 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z7444 u28 28) u80 80) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3257,Z4432⟩,⟨⟨(R Z1205 u20 20),Z5546,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u108 (R u76 Z2287 76) 108),Z3503,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4954 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1279 121),(R Z5593 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2380 126),Z3589⟩,⟨⟨Z458,Z5198,Z458,Z458⟩,⟨Z1580,Z5781,Z1580,Z1580⟩,Z2632,Z3789⟩,⟨⟨Z774,Z5325,Z774,Z774⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R (R Z7118 u28 28) u74 74) u92 92),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u57 Z3021 57),Z4251⟩,⟨⟨(R u54 Z1080 54),(R Z5445 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u102 Z2058 102),(R (R Z7594 u28 28) u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3335,(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1365 u28 28),Z5627,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2415,Z3633⟩,⟨⟨Z629,Z5222,Z629,Z629⟩,⟨Z1600,(R Z5815 u120 120),Z1600,Z1600⟩,(R u114 Z2694 114),Z3860⟩,⟨⟨(R u65 Z851 65),(R Z5349 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1899 102),(R (R (R Z7252 u28 28) u75 75) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z3059 121),(R Z4304 u120 120)⟩,⟨⟨(R Z1127 u118 118),Z5480,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z7695 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413,(R Z4611 u120 120)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5012,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1485,(R Z5671 u100 100),Z1485,Z1485⟩,Z2444,Z3686⟩,⟨⟨Z657,(R Z5251 u100 100),Z657,Z657⟩,⟨(R Z1656 u80 80),Z5852,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2848 u53 53),Z4063⟩,⟨⟨(R Z938 u20 20),Z5381,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z7353 u28 28) u92 92),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,Z3231,(R Z4375 u100 100)⟩,⟨⟨(R u71 Z1167 71),Z5513,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2220 108),(R (R Z7761 u28 28) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3456,Z4671⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1545 126),(R (R Z5706 u100 100) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u108 Z2497 108),Z3722⟩,⟨⟨(R u7 Z710 7),Z5287,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R (R Z6972 u28 28) u92 92),Z1714,Z1714⟩,(R u54 Z2891 54),Z4195⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),Z5410,(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z7450 u28 28) u80 80) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3261 u125 125),Z4440⟩,⟨⟨(R u84 Z1219 84),Z5551,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2310,Z3519,(R Z4934 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4961,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5608,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 (R u102 Z2388 102) 126),Z3596⟩,⟨⟨(R Z462 u12 12),Z5203,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,Z5789,Z1584,Z1584⟩,Z2645,Z3824⟩,⟨⟨(R Z783 u12 12),Z5330,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1817 u67 67),(R (R (R Z7132 u28 28) u74 74) u92 92),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u57 Z3031 57),Z4263⟩,⟨⟨(R u54 Z1089 54),(R Z5452 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2089 57),Z7630,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372,Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4984,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5633,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,Z2428,Z3645⟩,⟨⟨Z637,Z5228,Z637,Z637⟩,⟨Z1604,Z5822,Z1604,Z1604⟩,(R u117 Z2761 117),Z3864⟩,⟨⟨Z881,(R Z5355 u100 100),Z881,Z881⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7295 u80 80),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4312⟩,⟨⟨(R u7 Z1135 7),Z5487,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7736 u28 28) u92 92),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3425,Z4624⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5018 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1496 u125 125),(R Z5679 u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2450,Z3692⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5257 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5872 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2864 117),Z4083⟩,⟨⟨(R u84 Z945 84),Z5388,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),(R (R Z7361 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3235 u61 61) u64 64),Z4403⟩,⟨⟨(R u71 Z1174 71),(R Z5523 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2271 108),(R (R Z7768 u28 28) u92 92),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3471,Z4707⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5040,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1554,(R Z5758 u120 120),Z1554,Z1554⟩,(R (R Z2530 u50 50) u53 53),Z3739⟩,⟨⟨(R u7 Z719 7),Z5296,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 (R u102 Z1744 102) 114),(R (R Z6994 u28 28) u92 92),(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,(R u57 Z2940 57),(R Z4207 u100 100)⟩,⟨⟨Z1044,Z5417,Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R Z7512 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3294 126),Z4461⟩,⟨⟨(R u57 Z1242 57),(R Z5563 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2320 u46 46) u61 61),Z3546,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4966,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5614 u120 120),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,Z2401,Z3613⟩,⟨⟨Z519,Z5208,Z519,Z519⟩,⟨Z1589,Z5797,Z1589,Z1589⟩,(R Z2663 u113 113),Z3833⟩,⟨⟨(R u1 Z823 1),(R Z5337 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R (R (R Z7178 u28 28) u75 75) u92 92),Z1830,Z1830⟩,(R u121 Z3045 121),Z4279⟩,⟨⟨Z1107,Z5468,Z1107,Z1107⟩,⟨(R u57 Z2100 57),(R (R Z7647 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3378,Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4992 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5650 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2433,Z3653⟩,⟨⟨Z646,Z5237,Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5835 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z3880⟩,⟨⟨(R u84 Z891 84),(R Z5361 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1957 102),(R (R Z7322 u28 28) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u108 Z3103 108),Z4335⟩,⟨⟨(R u7 Z1143 7),(R Z5500 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z7743 u28 28) u92 92),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,Z3441,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5022,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1530 126),(R Z5686 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2454,Z3708⟩,⟨⟨(R (R Z699 u74 74) u80 80),Z5272,(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨(R u65 Z1689 65),Z6920,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2876 u120 120),Z4092⟩,⟨⟨(R u84 Z997 84),(R Z5394 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),(R (R (R Z7413 u28 28) u80 80) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3247,Z4419⟩,⟨⟨Z1191,(R Z5531 u100 100),Z1191,Z1191⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7831,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3491,Z4921⟩⟩,⟨⟨⟨(R u1 Z402 1),Z5050,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1560,(R Z5765 u120 120),Z1560,Z1560⟩,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z3757⟩,⟨⟨(R u71 Z745 71),Z5313,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,Z7006,Z1770,Z1770⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4223⟩,⟨⟨(R u117 Z1056 117),(R Z5428 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),(R (R Z7529 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3315 u120 120),(R Z4475 u100 100)⟩,⟨⟨(R u57 Z1250 57),Z5579,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2334,Z3564,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4951,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1274 121),(R Z5589 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2345 u125 125),Z3574⟩,⟨⟨Z447,Z5194,Z447,Z447⟩,⟨Z1572,Z5772,Z1572,Z1572⟩,Z2623,Z3763⟩,⟨⟨Z762,Z5320,Z762,Z762⟩,⟨Z1788,(R (R (R (R Z7072 u28 28) u74 74) u80 80) u92 92),Z1788,Z1788⟩,Z3018,Z4245⟩,⟨⟨Z1076,Z5435,Z1076,Z1076⟩,⟨(R Z2052 u38 38),(R (R Z7590 u28 28) u92 92),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3326,(R (R Z4503 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4976 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,(R Z5622 u120 120),Z1358,Z1358⟩,Z2407,Z3619⟩,⟨⟨Z620,Z5214,Z620,Z620⟩,⟨Z1595,Z5809,Z1595,Z1595⟩,Z2674,Z3854⟩,⟨⟨(R u65 Z843 65),Z5343,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R (R Z7217 u28 28) u75 75) u92 92),Z1871,Z1871⟩,(R u121 Z3056 121),Z4295⟩,⟨⟨(R Z1124 u118 118),Z5474,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2121 121),(R (R Z7691 u28 28) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3388,Z4591⟩⟩,⟨⟨⟨Z268,(R (R Z4999 u100 100) u120 120),Z268,Z268⟩,⟨Z1475,(R Z5667 u100 100),Z1475,Z1475⟩,Z2440,Z3665⟩,⟨⟨Z652,(R Z5248 u100 100),Z652,Z652⟩,⟨(R (R Z1653 u80 80) u92 92),Z5846,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,Z2833,Z3886⟩,⟨⟨(R u114 Z908 114),Z5377,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u102 Z1968 102),Z7340,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u126 Z3209 126),Z4363⟩,⟨⟨(R u71 Z1158 71),Z5508,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),(R (R Z7753 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3451,Z4655⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5029,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1541 126),(R Z5700 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3716⟩,⟨⟨(R (R Z704 u74 74) u80 80),Z5280,(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z6949 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2885,Z4116⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),Z5401,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u7 Z1997 7),(R (R (R Z7446 u28 28) u80 80) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3258 u125 125),Z4435⟩,⟨⟨(R Z1207 u20 20),(R Z5548 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u108 (R Z2289 u100 100) 108),Z3505,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4956,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1280 121),(R (R Z5595 u100 100) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 (R u102 Z2382 102) 126),Z3591⟩,⟨⟨Z459,Z5199,Z459,Z459⟩,⟨Z1581,(R Z5786 u120 120),Z1581,Z1581⟩,Z2634,Z3800⟩,⟨⟨Z778,Z5326,Z778,Z778⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R (R Z7128 u28 28) u74 74) u92 92),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u57 Z3022 57),Z4255⟩,⟨⟨Z1082,(R Z5446 u100 100),Z1082,Z1082⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R Z7595 u28 28) u92 92),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,Z3337,(R Z4512 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4981,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5629 u120 120),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2420,Z3635⟩,⟨⟨Z631,(R Z5223 u100 100),Z631,Z631⟩,⟨Z1601,Z5818,Z1601,Z1601⟩,(R u114 (R u84 Z2696 84) 114),Z3861⟩,⟨⟨(R u65 Z854 65),Z5350,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R (R Z7254 u28 28) u75 75) u92 92),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u121 Z3060 121),Z4307⟩,⟨⟨(R Z1128 u118 118),Z5481,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),Z7699,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3415,Z4615⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z5013,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1487,(R Z5675 u100 100),Z1487,Z1487⟩,Z2446,Z3689⟩,⟨⟨Z663,(R Z5253 u100 100),Z663,Z663⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5866 u120 120),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,Z2850,Z4067⟩,⟨⟨(R Z940 u20 20),Z5382,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z7356 u28 28) u92 92),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R (R Z3232 u61 61) u64 64),Z4383⟩,⟨⟨(R u71 Z1169 71),Z5514,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,(R (R Z7762 u28 28) u92 92),Z2226,Z2226⟩,Z3458,(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5035,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1546 126),(R Z5707 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2504 u80 80),Z3733⟩,⟨⟨(R u7 Z713 7),(R Z5289 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u38 38),(R (R Z6982 u28 28) u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u54 Z2894 54),Z4197⟩,⟨⟨(R u84 (R u68 Z1015 68) 84),Z5411,(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R u71 Z2012 71),(R (R (R Z7451 u28 28) u80 80) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3263 u125 125),Z4443⟩,⟨⟨(R (R Z1232 u72 72) u120 120),Z5554,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,(R (R Z2316 u46 46) u61 61),Z3521,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4963 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5609,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2390 126),Z3609⟩,⟨⟨(R Z514 u12 12),(R Z5205 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1585,Z5791,Z1585,Z1585⟩,(R Z2660 u113 113),Z3825⟩,⟨⟨(R u1 Z814 1),Z5331,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R (R (R Z7134 u28 28) u74 74) u92 92),Z1819,Z1819⟩,(R u57 Z3032 57),(R Z4267 u100 100)⟩,⟨⟨(R u54 Z1092 54),(R Z5453 u100 100),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2093 57),Z7631,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3373,Z4561⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4988 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5636,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2429,Z3647⟩,⟨⟨Z638,Z5233,Z638,Z638⟩,⟨Z1605,(R Z5829 u120 120),Z1605,Z1605⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z3866⟩,⟨⟨(R Z885 u20 20),(R Z5356 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1914 117),(R (R (R Z7297 u28 28) u80 80) u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4315⟩,⟨⟨(R u7 Z1137 7),Z5489,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7738 u28 28) u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3427,Z4631⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5019,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1497 u125 125),(R Z5682 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2451,Z3694⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5268,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2865 117),Z4087⟩,⟨⟨(R u84 Z948 84),Z5389,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),Z7389,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3243,(R Z4409 u120 120)⟩,⟨⟨(R u71 Z1175 71),(R Z5525 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7796,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3472,(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5041,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,Z5759,Z1555,Z1555⟩,(R u114 Z2602 114),Z3741⟩,⟨⟨(R u7 Z722 7),Z5305,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 (R u102 Z1755 102) 114),(R (R Z6995 u28 28) u92 92),(R u114 (R u102 Z1755 102) 114),(R u114 (R u102 Z1755 102) 114)⟩,(R u57 Z2941 57),Z4213⟩,⟨⟨(R Z1046 u53 53),(R Z5419 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2019 71),(R (R Z7522 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3302 126),Z4463⟩,⟨⟨(R u57 Z1244 57),Z5564,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2321 u61 61),Z3548,(R Z4940 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4967 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),Z5615,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,Z2402,Z3614⟩,⟨⟨Z599,Z5209,Z599,Z599⟩,⟨Z1590,(R Z5799 u120 120),Z1590,Z1590⟩,(R Z2665 u113 113),Z3835⟩,⟨⟨(R u1 Z825 1),Z5338,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1839 u44 44),(R Z7179 u75 75),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z3046 121),Z4283⟩,⟨⟨Z1108,(R Z5470 u120 120),Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R (R Z7649 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3382,(R Z4577 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4993 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5652,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2435,Z3656⟩,⟨⟨Z647,Z5238,Z647,Z647⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5836 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),Z3881⟩,⟨⟨(R u114 (R u84 Z894 84) 114),(R Z5362 u100 100),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u102 Z1959 102),Z7332,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u108 Z3114 108),Z4339⟩,⟨⟨(R u7 Z1145 7),Z5501,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R (R Z7746 u28 28) u92 92),Z2189,Z2189⟩,Z3443,Z4643⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5024,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1533 126),(R (R Z5690 u100 100) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2463,Z3710⟩,⟨⟨(R (R Z700 u74 74) u80 80),(R Z5274 u120 120),(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z6922 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u54 Z2879 54),Z4095⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z5395,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R u7 Z1992 7),(R (R (R Z7424 u28 28) u80 80) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3254,(R Z4424 u100 100)⟩,⟨⟨Z1196,Z5542,Z1196,Z1196⟩,⟨(R u108 Z2280 108),Z7834,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3495,Z4922⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5054 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,Z5766,Z1564,Z1564⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),Z3758⟩,⟨⟨(R u71 Z746 71),Z5314,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z7028,Z1771,Z1771⟩,(R u121 Z2956 121),Z4224⟩,⟨⟨(R u117 Z1058 117),Z5429,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,(R (R Z7568 u28 28) u92 92),Z2030,Z2030⟩,Z3319,(R Z4483 u100 100)⟩,⟨⟨(R u121 Z1265 121),(R Z5584 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2336,Z3566,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4952,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1276 121),(R Z5590 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2346 u125 125),Z3575⟩,⟨⟨Z450,Z5195,Z450,Z450⟩,⟨Z1578,Z5773,Z1578,Z1578⟩,Z2625,Z3764⟩,⟨⟨Z768,Z5322,Z768,Z768⟩,⟨Z1791,(R (R (R Z7085 u28 28) u74 74) u92 92),Z1791,Z1791⟩,(R u57 Z3019 57),Z4247⟩,⟨⟨Z1077,Z5441,Z1077,Z1077⟩,⟨(R Z2053 u38 38),(R (R Z7591 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3328,(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4977,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1363 u28 28),Z5623,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2409,Z3620⟩,⟨⟨Z621,Z5220,Z621,Z621⟩,⟨Z1597,Z5810,Z1597,Z1597⟩,Z2683,Z3858⟩,⟨⟨(R u65 Z845 65),Z5344,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z7250 u28 28) u75 75) u92 92),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z3057 121),(R Z4301 u120 120)⟩,⟨⟨(R Z1125 u118 118),Z5476,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2123 121),(R (R Z7692 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3390,Z4595⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5000 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1481,(R (R Z5669 u100 100) u120 120),Z1481,Z1481⟩,Z2441,Z3666⟩,⟨⟨Z653,(R Z5249 u100 100),Z653,Z653⟩,⟨(R Z1654 u92 92),(R Z5850 u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2834,Z4055⟩,⟨⟨Z917,(R Z5379 u120 120),Z917,Z917⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z7343 u28 28) u92 92),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z4367⟩,⟨⟨(R u71 Z1163 71),(R Z5509 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2213 u44 44),(R (R Z7754 u28 28) u92 92),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3452,(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z5031,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u126 Z1542 126),(R Z5701 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u108 Z2485 108),Z3718⟩,⟨⟨Z705,Z5283,Z705,Z705⟩,⟨(R Z1706 u113 113),(R (R Z6961 u28 28) u92 92),(R Z1706 u113 113),(R Z1706 u113 113)⟩,Z2888,Z4119⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),Z5402,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨Z1998,(R (R (R Z7447 u28 28) u80 80) u92 92),Z1998,Z1998⟩,(R Z3259 u125 125),Z4436⟩,⟨⟨Z1210,Z5549,Z1210,Z1210⟩,Z2295,Z3506,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4958,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1282,(R Z5596 u100 100),Z1282,Z1282⟩,(R u126 Z2384 126),Z3593⟩,⟨⟨Z460,Z5200,Z460,Z460⟩,⟨Z1582,(R Z5787 u120 120),Z1582,Z1582⟩,Z2637,Z3821⟩,⟨⟨(R Z779 u12 12),Z5327,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R (R Z7129 u28 28) u74 74) u92 92),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u57 Z3029 57),Z4259⟩,⟨⟨(R u54 Z1083 54),(R Z5449 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2083,(R (R Z7596 u28 28) u92 92),Z2083,Z2083⟩,Z3339,Z4555⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4982,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1389 u92 92),Z5630,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2423,Z3642⟩,⟨⟨Z632,Z5225,Z632,Z632⟩,⟨Z1602,(R Z5820 u120 120),Z1602,Z1602⟩,(R u84 Z2701 84),Z3862⟩,⟨⟨(R Z859 u113 113),Z5351,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u102 Z1902 102),(R (R (R Z7255 u28 28) u75 75) u92 92),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3069,Z4308⟩,⟨⟨Z1129,(R Z5485 u120 120),Z1129,Z1129⟩,⟨Z2131,(R (R Z7734 u28 28) u92 92),Z2131,Z2131⟩,Z3422,Z4619⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5014,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1490,(R (R Z5677 u100 100) u120 120),Z1490,Z1490⟩,Z2448,Z3690⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5255 u100 100) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5867 u120 120),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u117 Z2862 117),Z4071⟩,⟨⟨(R Z942 u20 20),Z5385,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z7357 u28 28) u92 92),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,(R (R Z3233 u61 61) u64 64),Z4387⟩,⟨⟨(R u71 Z1171 71),Z5519,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2241 u75 75),(R (R Z7766 u28 28) u92 92),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3469,Z4703⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5037,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1547,Z5753,Z1547,Z1547⟩,(R u57 Z2521 57),Z3735⟩,⟨⟨(R u7 Z714 7),Z5290,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6989,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z2897,Z4199⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R Z5415 u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2013 71),(R (R Z7491 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3291 126),Z4451⟩,⟨⟨Z1235,(R Z5556 u120 120),Z1235,Z1235⟩,(R (R Z2318 u46 46) u61 61),Z3524,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4964,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5610,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 (R u102 Z2391 102) 126),Z3610⟩,⟨⟨(R Z515 u12 12),Z5206,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1586,(R Z5793 u120 120),Z1586,Z1586⟩,(R Z2661 u113 113),Z3829⟩,⟨⟨(R u1 Z817 1),Z5332,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R (R (R Z7135 u28 28) u74 74) u92 92),Z1821,Z1821⟩,(R u57 Z3033 57),(R Z4268 u100 100)⟩,⟨⟨(R u54 Z1095 54),Z5465,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2095 57),(R (R Z7633 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,Z4563⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4989,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1447,(R Z5644 u120 120),Z1447,Z1447⟩,Z2430,Z3649⟩,⟨⟨Z641,Z5234,Z641,Z641⟩,⟨Z1606,Z5830,Z1606,Z1606⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z3868⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5358 u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u102 Z1951 102),(R Z7298 u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4319⟩,⟨⟨(R u7 Z1139 7),(R Z5491 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7739 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3428,(R Z4637 u120 120)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5020,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1498 u125 125),(R (R Z5684 u100 100) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2452,Z3696⟩,⟨⟨Z686,Z5269,Z686,Z686⟩,⟨(R u1 Z1669 1),(R Z6901 u75 75),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u117 Z2866 117),Z4089⟩,⟨⟨(R u84 Z952 84),Z5390,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z7396,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3245,(R Z4411 u120 120)⟩,⟨⟨Z1182,(R (R Z5529 u100 100) u120 120),Z1182,Z1182⟩,⟨(R u108 Z2274 108),Z7825,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3475,(R Z4727 u120 120)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5048 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1556,Z5761,Z1556,Z1556⟩,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z3752⟩,⟨⟨(R u7 Z723 7),(R Z5310 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R (R Z6996 u28 28) u92 92),Z1765,Z1765⟩,(R u57 Z2946 57),Z4215⟩,⟨⟨Z1051,Z5421,Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R (R Z7526 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3303 126),Z4467⟩,⟨⟨(R u57 Z1245 57),(R Z5569 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2325,Z3550,Z4942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4969,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),Z5616,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,Z2403,Z3615⟩,⟨⟨Z609,(R Z5210 u100 100),Z609,Z609⟩,⟨Z1591,Z5800,Z1591,Z1591⟩,Z2666,Z3837⟩,⟨⟨(R u1 Z827 1),Z5339,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z7182 u75 75),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u121 Z3047 121),Z4284⟩,⟨⟨Z1110,Z5471,Z1110,Z1110⟩,⟨(R u121 Z2115 121),Z7654,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4994 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5663 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2437,Z3658⟩,⟨⟨Z649,Z5239,Z649,Z649⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5837,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 (R u54 Z2787 54) 62),Z3882⟩,⟨⟨(R u114 Z897 114),Z5373,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u102 Z1961 102),(R (R Z7333 u28 28) u92 92),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R (R Z3119 u92 92) u122 122),Z4343⟩,⟨⟨(R u7 Z1146 7),Z5502,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R (R Z7749 u28 28) u92 92),Z2204,Z2204⟩,Z3445,Z4644⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5026 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1535 126),(R Z5691 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3712⟩,⟨⟨(R (R Z701 u74 74) u80 80),Z5275,(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨(R u65 Z1694 65),Z6926,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u54 Z2881 54),Z4103⟩,⟨⟨(R u84 Z1000 84),Z5396,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1993 7),(R (R (R Z7434 u28 28) u80 80) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3255,Z4429⟩,⟨⟨Z1197,Z5543,Z1197,Z1197⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7852,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3500,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5055 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1566,Z5767,Z1566,Z1566⟩,Z2613,Z3759⟩,⟨⟨(R u71 Z751 71),(R Z5315 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,Z7035,Z1773,Z1773⟩,(R u121 Z2957 121),Z4227⟩,⟨⟨(R u117 Z1064 117),Z5430,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2038,(R (R Z7578 u28 28) u92 92),Z2038,Z2038⟩,Z3321,(R Z4487 u100 100)⟩,⟨⟨(R u121 Z1268 121),(R Z5585 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2339,Z3569,Z4947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26726 ok26726)
