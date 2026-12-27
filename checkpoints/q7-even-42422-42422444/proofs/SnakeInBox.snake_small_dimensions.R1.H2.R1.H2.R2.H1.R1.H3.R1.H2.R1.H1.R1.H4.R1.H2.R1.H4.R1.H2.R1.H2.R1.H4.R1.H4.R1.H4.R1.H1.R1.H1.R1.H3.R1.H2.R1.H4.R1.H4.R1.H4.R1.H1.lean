import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s40057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 8191075029336124031002) (lf 57349)) (node (lf 12819095707) (lf 8053899275) (lf 12819095707) (lf 12819095707)) (node (lf 17114325175) (lf 9371999931821271629878) (lf 17114325175) (lf 17114325175)) (node (lf 9371950412022486253726) (lf 7305541231908302716936) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1122437) (lf 3416479) (lf 855785095410728998) (lf 1122437)) (node (lf 810742502000967812) (lf 8043744272225569259548) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117661570228358) (lf 128649974825032) (lf 117661570228358) (lf 117661570228358)) (node (lf 69826438291503) (lf 7453250292487068925960) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 1008905279020367879) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 954857685714108460) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 9371999954911015813216) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007261) (lf 6051252709085342334988) (lf 2007261) (lf 2007261))) (node (node (lf 7896026205551422750854) (lf 139646433034247) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 963869283149594676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 134702523744288) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7305649324896429572116) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335429) (lf 3359063) (lf 6272631663363885400096) (lf 1335429)) (node (lf 10625756967207516225564) (lf 8264916049926136627228) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744801) (lf 954868682172563520) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821457) (lf 5682272789415183171592) (lf 17248821457) (lf 17248821457))) (node (node (lf 9731940485) (lf 9060515851) (lf 8191291208715307974694) (lf 9731940485)) (node (lf 12416589991) (lf 85769960849436) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 8634085149367948017748) (lf 14698537163) (lf 14698537163)) (node (lf 17248936113) (lf 1071957875511640072) (lf 17248936113) (lf 17248936113))) (node (node (lf 12013707411) (lf 963870384875814966) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 9371927868729675431980) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 1103472077786349576) (lf 5839151171) (lf 5839151171)) (node (lf 1153061708849987774) (lf 828753600296828940) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10404098780955983101962) (lf 1008923973335646294) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322663) (lf 1053941275965554740) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253801626) (lf 134702523793446) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162407) (lf 936849887495585812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 7674638256163890004000) (lf 2483101701)) (node (lf 15100813457) (lf 9371756723147742019612) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 105559962189888) (lf 15235326147) (lf 15235326147)) (node (lf 128658095751330) (lf 7674539163777948139528) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 385055) (lf 85771235917852) (lf 7305793455477668479024) (lf 385055)) (node (lf 1400875) (lf 7084369473998944649260) (lf 1400875) (lf 1400875)) (node (lf 14832771213) (lf 1008923971121053782) (lf 14832771213) (lf 14832771213)) (node (lf 2007251) (lf 8191264170624869285896) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645083369476) (lf 963875882702389312) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751766673) (lf 7084369478396991160372) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 1103486371706159116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 855785093665898508) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 119853613269003) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259563) (lf 9371810780636921724982) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701915) (lf 134703329247300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424565) (lf 7305604289999667413014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8191291205416773091360) (lf 13221798021)) (node (lf 12013854883) (lf 8633941003393546321948) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 117655797940296) (lf 14295801989) (lf 14295801989)) (node (lf 131407411962059) (lf 7010501413119470108680) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 94564711235595) (lf 999907981276201030) (lf 1695903)) (node (lf 26941055082509) (lf 864785693300752428) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 119853613351002) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283269) (lf 116557292929096) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499315) (lf 963869282075738164) (lf 1499315) (lf 1499315)) (node (lf 14430134471) (lf 1103496267847827476) (lf 14430134471) (lf 14430134471)) (node (lf 3162383) (lf 7231799298206673846292) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 6845923339) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 9371909859828724056118) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195679) (lf 1103496271203270726) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522881) (lf 936849887629803542) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548869) (lf 3178833) (lf 7305658335394219212826) (lf 548869)) (node (lf 14966841503) (lf 128652189565034) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833759) (lf 981890277923422272) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818464) (lf 8781280757807751200776) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 221195) (lf 3441023) (lf 936849888703545382) (lf 221195)) (node (lf 56628540203047) (lf 8265123215508996046876) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 139646433427528) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718443) (lf 7010555456314998652936) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940553) (lf 98962757812231) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 9371900847131911159852) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 139646433280100) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563640414) (lf 828750301761896460) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237129) (lf 1008922871206674443) (lf 1237129) (lf 1237129)) (node (lf 11437512784544503578662) (lf 8265123228703135580212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275482) (lf 1103496268653133856) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326235) (lf 7231871355800711905300) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 3391835) (lf 7231862355198526914592) (lf 1335431)) (node (lf 10805829789) (lf 774704905868115996) (lf 10805829789) (lf 10805829789)) (node (lf 1153027620231053472) (lf 963875880085143616) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1859683) (lf 828744803935240200) (lf 1859683) (lf 1859683))) (node (node (lf 95118293049477) (lf 810733703893778460) (lf 891813892698193962) (lf 95118293049477)) (node (lf 1368201) (lf 1053928082765594652) (lf 1368201) (lf 1368201)) (node (lf 15772377291) (lf 1053958868151599188) (lf 15772377291) (lf 15772377291)) (node (lf 1712305) (lf 7674701293364533772296) (lf 1712305) (lf 1712305))) (node (node (lf 12013756563) (lf 100062269456395) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 1008900882584829996) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 134702523547656) (lf 14698586323) (lf 14698586323)) (node (lf 17249067201) (lf 7674593209172499939340) (lf 17249067201) (lf 17249067201))) (node (node (lf 120407194837147) (lf 117657073123414) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 98964100399156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 1103492970520854566) (lf 14832853205) (lf 14832853205)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 936849888300892192) (lf 4630618117)) (node (lf 1335331) (lf 819740900799725596) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 105561170165824) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 6272613635771236352008) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187979) (lf 1053928081825431563) (lf 8191246178216592326704) (lf 1187979)) (node (lf 11745468587) (lf 8043600165833586163756) (lf 11745468587) (lf 11745468587)) (node (lf 120960239353996) (lf 1053959967663226966) (lf 120960239353996) (lf 120960239353996)) (node (lf 2023603) (lf 5534689831825006821388) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 1008911876090232843) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581233) (lf 819754096281436212) (lf 1581233) (lf 1581233)) (node (lf 14295802005) (lf 1103496267310956556) (lf 14295802005) (lf 14295802005)) (node (lf 3383707) (lf 936849886958714892) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 119856096542810) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12752142506) (lf 100062403821622) (lf 12752142506) (lf 12752142506)) (node (lf 69825498701903) (lf 134705074077790) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359031) (lf 7674566193072293806102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3473779) (lf 828755800930730020) (lf 319495)) (node (lf 8338730055520019054755) (lf 981870486714122268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 1053962166686400584) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857656139978) (lf 6494001586253917896712) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1140957193) (lf 1053936877918584843) (lf 1071978769453793374) (lf 1140957193)) (node (lf 97318390292645) (lf 954857684640268332) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 119854821326938) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 117657073008712) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466515) (lf 1053941275965325364) (lf 1466515) (lf 1466515)) (node (lf 16577650887) (lf 1103478675795738646) (lf 16577650887) (lf 16577650887)) (node (lf 3293455) (lf 7231817312605183361044) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 128649974808587) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 981884782378696758) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610245099727) (lf 1103503968053215306) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195205) (lf 7305793441184017317910) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3293521) (lf 7305703371390492999706) (lf 548875)) (node (lf 53328528793629) (lf 139646433427467) (lf 53328528793629) (lf 53328528793629)) (node (lf 175926223028272) (lf 1053947873035092032) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 6493920521460625080328) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1269899) (lf 85770966892555) (lf 8191210143922015158310) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 981870488727535644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8634040113371674230868) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7674638242969750470664) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252833928) (lf 98962892029963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 963864885103083564) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 128650914381926) (lf 15101206673) (lf 15101206673)) (node (lf 141304358887647) (lf 7674566187574735667212) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1220745) (lf 116554944118795) (lf 1220745) (lf 1220745)) (node (lf 101717107957927) (lf 981883682867068980) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 1103478676735262756) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 7231889370199221420052) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3162463) (lf 6494001599448057430048) (lf 1597579)) (node (lf 123708011454623) (lf 7822230220953321111580) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 9371909865326282195008) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 8191029983444245594120) (lf 6778806307) (lf 6778806307))) (node (node (lf 6346382602072256233604) (lf 85770967253020) (lf 7674737340853250474026) (lf 6346382602072256233604)) (node (lf 12416491657) (lf 810742495758942252) (lf 12416491657) (lf 12416491657)) (node (lf 14027415749) (lf 1053958869091172436) (lf 14027415749) (lf 14027415749)) (node (lf 974931) (lf 7674728314962298044424) (lf 974931) (lf 974931))) (node (node (lf 29139004465171) (lf 1053942375476805643) (lf 29139004465171) (lf 29139004465171)) (node (lf 1369129474381430800) (lf 94566053871660) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134467) (lf 1103492968507588616) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7305676342096147333132) (lf 3162371) (lf 3162371))) (node (node (lf 10671579283) (lf 1053959967663112203) (lf 10671579283) (lf 10671579283)) (node (lf 12416639157) (lf 1144013269855305780) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 134702523875376) (lf 1843421) (lf 1843421)) (node (lf 3244331) (lf 7674737328758622568468) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 8191210140623480274976) (lf 9463472261)) (node (lf 2886000675) (lf 9371765730346996776988) (lf 2886000675) (lf 2886000675)) (node (lf 46734143692867) (lf 116554944118856) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400242012121219142) (lf 7231844327605877866504) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695889) (lf 864785690750451723) (lf 909831590682116158) (lf 1695889)) (node (lf 11745452195) (lf 819749698234925100) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 1053959968602800214) (lf 5436465227) (lf 5436465227)) (node (lf 1108019663920054450) (lf 6124985642184786214924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12147990677) (lf 105562445217856) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 7896071253637961613364) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 1103469879568367636) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 7674701295563557027852) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 123152013983755) (lf 86322065875085) (lf 86322065875085)) (node (lf 104465551409306) (lf 8265096208204882935862) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364451359) (lf 1103492972131467326) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244351) (lf 7674593214670058078230) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 3408249) (lf 936849888569327652) (lf 1368199)) (node (lf 55528894341157) (lf 1053928081825792028) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 123152148201544) (lf 56630687883331) (lf 56630687883331)) (node (lf 876645) (lf 7305658325498614562824) (lf 876645) (lf 876645))) (node (node (lf 2214731785) (lf 1144008871808172039) (lf 8191246189211708604484) (lf 2214731785)) (node (lf 96768634470564) (lf 94564711465004) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040714443) (lf 1144034160576233562) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 7674521151578461880332) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 9060515912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 8265096207105371308084) (lf 169328347856916) (lf 169328347856916)) (node (lf 122609976533143) (lf 1103496267982045206) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 6125039689778361270292) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 8053882891) (lf 6375596055) (lf 6375596055)) (node (lf 17114341567) (lf 9371954895824997842998) (lf 17114341567) (lf 17114341567)) (node (lf 140202699612319) (lf 5534653800828964536328) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227975) (lf 7674737329858134196246) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 7453376403172240179226) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 774704902646890524) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926222913568) (lf 8265096213702441074752) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490641) (lf 7453151213295266594824) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 80999653353768227677749252) (lf 116557292929035) (lf 7453376409769309945894) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 8634085118581622439964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519692063694858) (lf 981901275053113428) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2105583) (lf 891813890416492552) (lf 2105583) (lf 2105583))) (node (node (lf 1812127763) (lf 98964099989515) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8265123224305089069100) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 1103463281693196296) (lf 5839167571) (lf 5839167571)) (node (lf 140204310257855) (lf 7010501415318493364236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1515657) (lf 1053958868151468043) (lf 1515657) (lf 1515657)) (node (lf 101717107859607) (lf 8634085131775761973300) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1103492970386636836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7305703368091958116372) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7305676353091263610912) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 810733701544968220) (lf 106113677893777) (lf 106113677893777)) (node (lf 97322144410151951708749891) (lf 981890279936835648) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459491) (lf 828747002958528520) (lf 7181459491) (lf 7181459491))) (node (node (lf 253963) (lf 1008892087498440732) (lf 909828291610361904) (lf 253963)) (node (lf 1515697) (lf 810742497637990444) (lf 1515697) (lf 1515697)) (node (lf 13624713357) (lf 8634058128869695373398) (lf 13624713357) (lf 13624713357)) (node (lf 679987) (lf 7674737322161552801800) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 105562176553024) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 1144008871808647212) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 828759097855049740) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1008926172358901850) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8265006136212335362102) (lf 12953526453) (lf 12953526453)) (node (lf 1810589) (lf 1103496269726875696) (lf 1810589) (lf 1810589)) (node (lf 3244337) (lf 8191291198819703324692) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 7453376406470775062560) (lf 11074117765)) (node (lf 11476967587) (lf 8043645193033766928412) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 1144030862041055304) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449960523) (lf 8191075019440519381000) (lf 7449960523) (lf 7449960523))) (node (node (lf 1302663) (lf 981879282806915083) (lf 999906881764573252) (lf 1302663)) (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1008926170144309338) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 7010429357724455305228) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295670933) (lf 1053947873035026443) (lf 14295670933) (lf 14295670933)) (node (lf 12282405043) (lf 8633941016587685855284) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 1103486372243030036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 8191291194421656813580) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084556) (lf 1053965465221333003) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 69823350956087) (lf 9371900852629469298742) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 1103496271069052996) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375425) (lf 7674638250666331865110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 828755801064947750) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 8265096193911231774748) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 6845923400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 8781397851398063046664) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436088337) (lf 98965106786356) (lf 5436088337) (lf 5436088337)) (node (lf 96768634421388) (lf 1144008871808401452) (lf 96768634421388) (lf 96768634421388)) (node (lf 8781650092566125297862) (lf 1144037459110953056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 25233924214) (lf 7231817308207136849932) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282224791) (lf 128649974579207) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 9371900851529957670964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761493) (lf 1103490770692259866) (lf 1761493) (lf 1761493)) (node (lf 3227927) (lf 7231844334202947633172) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 139646433263627) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117039) (lf 1144014369366769718) (lf 140200686117039) (lf 140200686117039)) (node (lf 8265145767599913156766) (lf 6272523563778688778248) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424585) (lf 6051252716781923729434) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 7453223280784909303834) (lf 90117)) (node (lf 14966579355) (lf 9329115238) (lf 14966579355) (lf 14966579355)) (node (lf 17114325167) (lf 1144014369366933558) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297))) (node (node (lf 1187977) (lf 3359103) (lf 882806693175001126) (lf 1187977)) (node (lf 1368103) (lf 963856088875843612) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 8053899336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503516619794991923246) (lf 7674611221371986198536) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 1008905281637974068) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 954857685848326188) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252492816) (lf 1144037459111116896) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17181868252) (lf 6125039685380314759180) (lf 17181868252) (lf 17181868252))) (node (node (lf 10805764245) (lf 139647037456456) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 8634040095779488186420) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1103489671583268896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7674584206371291693076) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597573) (lf 3424599) (lf 6493992592248802672672) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 774704904525938716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194036617376) (lf 9371900858127027437632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101206689) (lf 5903633718300100444168) (lf 15101206689) (lf 15101206689))) (node (node (lf 95118293082253) (lf 9060532235) (lf 828759099868315690) (lf 95118293082253)) (node (lf 1450151) (lf 1144000075715608604) (lf 1450151) (lf 1450151)) (node (lf 15772278987) (lf 1008922872817385556) (lf 15772278987) (lf 15772278987)) (node (lf 16040730801) (lf 7231979435594699227144) (lf 16040730801) (lf 16040730801))) (node (node (lf 14161191059) (lf 981884783385329718) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 1008900881242652716) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 1103473177297993736) (lf 5839151123) (lf 5839151123)) (node (lf 1153061708313116862) (lf 7231871351402665394188) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85232590831888008332066826) (lf 117654455762951) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 98964100382772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 1103486373450989606) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211559) (lf 7674701299961603538964) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 882806692772347936) (lf 4630585349)) (node (lf 15101075617) (lf 7822239228152575868956) (lf 15101075617) (lf 15101075617)) (node (lf 13624729795) (lf 1053947873035321408) (lf 13624729795) (lf 13624729795)) (node (lf 6778806309) (lf 8191047997842755108872) (lf 6778806309) (lf 6778806309))) (node (node (lf 647199) (lf 85770967498780) (lf 7674728336952530599984) (lf 647199)) (node (lf 10994466657705893576714) (lf 819749695013699628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832672909) (lf 8634085150467459645526) (lf 14832672909) (lf 14832672909)) (node (lf 2007219) (lf 8781559980984648679432) (lf 2007219) (lf 2007219))) (node (node (lf 10537312403) (lf 981890280943468608) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 8264961099116549947444) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 1103489670241091596) (lf 186922681532436) (lf 186922681532436)) (node (lf 3449251) (lf 882806691430170636) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635348) (lf 1053962166686400523) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819259547) (lf 954863182198407222) (lf 12819259547) (lf 12819259547)) (node (lf 53332690001999) (lf 134703463465030) (lf 53332690001999) (lf 53332690001999)) (node (lf 3473717) (lf 828750302432985110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1105927) (lf 3359091) (lf 8781650066171335786528) (lf 1105927)) (node (lf 15235080355) (lf 864776898415689756) (lf 15235080355) (lf 15235080355)) (node (lf 116561454579844) (lf 1144031961552699464) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411962027) (lf 7305649318299359805448) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 94567328940076) (lf 1071965575314260038) (lf 1695919)) (node (lf 3288703013) (lf 8633941012189639344172) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 1053962166686482522) (lf 7449862223) (lf 7449862223)) (node (lf 8523800663) (lf 8191020978444014092300) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 116553870278667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 981883680853655604) (lf 12282388643) (lf 12282388643)) (node (lf 14967038151) (lf 1103503964429336596) (lf 14967038151) (lf 14967038151)) (node (lf 3211535) (lf 7305586274501646270484) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 9328967780) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 8265123229802647207990) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862871) (lf 1103503967784779846) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 999900282413105174) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 6494019610548032061466) (lf 548871)) (node (lf 8191210140627843104918) (lf 1144042956669140999) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588483047582) (lf 1008911876090298432) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457250336) (lf 5534689829625983565832) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 352267) (lf 3473791) (lf 999900283486847014) (lf 352267)) (node (lf 10846928735012479320070) (lf 981870487385358364) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 8043744303011894837332) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 7231916385199915925512) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 98965107015732) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 8043744281021662281772) (lf 4228243495) (lf 4228243495)) (node (lf 1712335) (lf 128650914381924) (lf 1712335) (lf 1712335)) (node (lf 1720444884563640382) (lf 7231844329804901122060) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1515671) (lf 1008922874092453972) (lf 1515671) (lf 1515671)) (node (lf 11437512784544503578646) (lf 981883681524891700) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224209946) (lf 1103503965234642976) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 7305658332095684329492) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3440987) (lf 7305649331493499338784) (lf 1597575)) (node (lf 123705863954589) (lf 9371720694350722990108) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027619828400288) (lf 963875880219361344) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913040483) (lf 7231799291609604079624) (lf 6913040483) (lf 6913040483))) (node (node (lf 10537246853) (lf 810733698323546123) (lf 909828291207708714) (lf 10537246853)) (node (lf 12416589989) (lf 9371999917527620468764) (lf 12416589989) (lf 12416589989)) (node (lf 129207314800843) (lf 116556286427220) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248690353) (lf 8191210127429340741640) (lf 17248690353) (lf 17248690353))) (node (node (lf 14161240211) (lf 100064618659894) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 9371954890327439704108) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 1103486371437723656) (lf 14295916739) (lf 14295916739)) (node (lf 2105569) (lf 6494019602851450667020) (lf 2105569) (lf 2105569))) (node (node (lf 10537361555) (lf 117654589980679) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 1144013269855158324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810651) (lf 1103496269055787046) (lf 1810651) (lf 1810651)) (node (lf 3326247) (lf 8191237155624174780436) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 999900283084193824) (lf 2483200005)) (node (lf 2617548835) (lf 819740900933943324) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1053947873974894656) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 6493974564656153624584) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 1053928084040663068) (lf 7674755358550294872112) (lf 1187975)) (node (lf 11611234467) (lf 8264961094718503436332) (lf 11611234467) (lf 11611234467)) (node (lf 120959836651660) (lf 117655798054998) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 105559827677191) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450129) (lf 9371765743541136310324) (lf 1450129) (lf 1450129)) (node (lf 9003002017000365523092) (lf 1103503963892465676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 999900281742016524) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 1144034160575987719) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752142490) (lf 1053942375476953142) (lf 12752142490) (lf 12752142490)) (node (lf 69825498701855) (lf 134706147819630) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424567) (lf 828753600967917590) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3506547) (lf 7453250307880231714852) (lf 581639)) (node (lf 1351717) (lf 1008892084880998428) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 119854821228616) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857656139946) (lf 828753600028393480) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214731789) (lf 94567060668460) (lf 7305793463174249873470) (lf 2214731789)) (node (lf 97318390292621) (lf 963864884029227052) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 1144034160576086106) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 828744804203675660) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856606773254) (lf 119855827861576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1482805) (lf 98964100153396) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 134702523662358) (lf 14430036119) (lf 14430036119)) (node (lf 3326223) (lf 7305604288900155785236) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 128652189450340) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 1008906378800791606) (lf 12953575607) (lf 12953575607)) (node (lf 140202699612375) (lf 1103512764146368586) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227973) (lf 7453367393773962166294) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 891813891624452122) (lf 286739)) (node (lf 53330676293663) (lf 6641602571436743295004) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926223028256) (lf 105561169920064) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321425) (lf 828743704423596040) (lf 15101321425) (lf 15101321425))) (node (node (lf 1400971) (lf 100064618266635) (lf 7305793449980110340134) (lf 1400971)) (node (lf 12282290339) (lf 9371927859933582409756) (lf 12282290339) (lf 12282290339)) (node (lf 58829174300739) (lf 8265123246295321624660) (lf 58829174300739) (lf 58829174300739)) (node (lf 140203773485263) (lf 8191147077034557440008) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1204243) (lf 1053941277911760948) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8634040091381441675308) (lf 11879702695) (lf 11879702695)) (node (lf 1712273) (lf 139646433427558) (lf 1712273) (lf 1712273)) (node (lf 141304358887615) (lf 8191075021639542636556) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1515669) (lf 116557293076564) (lf 1515669) (lf 1515669)) (node (lf 105015777091751) (lf 9371927873127721943092) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733373595) (lf 134702523777060) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 7453250299084138692628) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3318163) (lf 828753601639006240) (lf 1335443)) (node (lf 10805813393) (lf 7896017197248293535772) (lf 10805813393) (lf 10805813393)) (node (lf 6644342851) (lf 8265123235300205346880) (lf 6644342851) (lf 6644342851)) (node (lf 7181492323) (lf 5903651732698609958920) (lf 7181492323) (lf 7181492323))) (node (node (lf 139275) (lf 954848891969896476) (lf 7674755355251759988778) (lf 139275)) (node (lf 1515685) (lf 7822230229749414133804) (lf 1515685) (lf 1515685)) (node (lf 14832771275) (lf 9371999948313946046548) (lf 14832771275) (lf 14832771275)) (node (lf 974899) (lf 8191237149027105013768) (lf 974899) (lf 974899))) (node (node (lf 46732801122323) (lf 1053942377691824182) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 1144008871808630828) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1103496267042521096) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 14698143899) (lf 117655797940235) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 1103489672657010736) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 8191246162823429537812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074084997) (lf 3506539) (lf 7305793446681575456800) (lf 11074084997)) (node (lf 3422871587) (lf 864776895194464284) (lf 3422871587) (lf 3422871587)) (node (lf 55530236715075) (lf 116555078336584) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012121219110) (lf 7305631303900850290696) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302667) (lf 94562832187399) (lf 936853188446388286) (lf 1302667)) (node (lf 15772016811) (lf 9371765739143089799212) (lf 15772016811) (lf 15772016811)) (node (lf 5436465223) (lf 9371999949413457674326) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253))) (node (node (lf 14295474325) (lf 105562176798784) (lf 14295474325) (lf 14295474325)) (node (lf 3557187619) (lf 8043645206227906461748) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 1103473178103300116) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 123154362843232) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 954863183272247350) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1103496270666399806) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309887) (lf 7453250300183650320406) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 3424633) (lf 7674728330355460833316) (lf 1630343)) (node (lf 11611185315) (lf 85769960620060) (lf 11611185315) (lf 11611185315)) (node (lf 56630687948871) (lf 1053965465221333064) (lf 56630687948871) (lf 56630687948871)) (node (lf 876589) (lf 7453232278088559411208) (lf 876589) (lf 876589))) (node (node (lf 3288473609) (lf 1144008871808172043) (lf 8781560015069509140550) (lf 3288473609)) (node (lf 792728653582860428) (lf 94564845682732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 123152148234336) (lf 14966972615) (lf 14966972615)) (node (lf 139654554370230) (lf 6051225687487578062860) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10671546515) (lf 6711476235) (lf 10671546515) (lf 10671546515)) (node (lf 169328347742228) (lf 954862083760619572) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804653068439) (lf 1103503964563554326) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277077) (lf 6493974571253223391252) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 9329115236) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 100062404050998) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699579599) (lf 5682227753418909384712) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260743) (lf 8191246163922941165590) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 7674737332057157451802) (lf 1106053)) (node (lf 53330676293649) (lf 7822194192156302082076) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389105) (lf 954868680830386240) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 7674512142180183867400) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 9887580933094851559428) (lf 117656804573195) (lf 7674737338654227218470) (lf 9887580933094851559428)) (node (lf 11879637157) (lf 1008892086491807772) (lf 11879637157) (lf 11879637157)) (node (lf 12175328519691862294538) (lf 9371927890719907987540) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1958097) (lf 909828288926007304) (lf 1958097) (lf 1958097))) (node (node (lf 3422740499) (lf 864791193073483830) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 981879283478380588) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 140203773386943) (lf 7453223273088327909388) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 828750302433935496) (lf 1053958870366240852) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802102669479) (lf 1008905280631341108) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 1103496268921569316) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7674638249566820237332) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7453250305681208459296) (lf 1089541)) (node (lf 123705863938193) (lf 810733701679185948) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 1008911876358930496) (lf 13356277955) (lf 13356277955)) (node (lf 106993846205060452603936802) (lf 7231817306008113594376) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 385035) (lf 85768618082311) (lf 936849889374634032) (lf 385035)) (node (lf 1450121) (lf 8633886968994110799916) (lf 1450121) (lf 1450121)) (node (lf 14832722061) (lf 981902374564741206) (lf 14832722061) (lf 14832722061)) (node (lf 1666396739890462770) (lf 8191246156226359771144) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801122309) (lf 105557948629003) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460909) (lf 1053936878858616876) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 1103464381473275916) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 7231916387398939181068) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 119853479051271) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 864791190724673590) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1103503966308384816) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 8781587009179482718228) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 7674737335355692335136) (lf 13221601413)) (node (lf 12013838499) (lf 8265006121918684200988) (lf 12013838499) (lf 12013838499)) (node (lf 11953868501719538221060) (lf 117654455763016) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181459531) (lf 8781370829800298774536) (lf 7181459531) (lf 7181459531))) (node (node (lf 1433735) (lf 1008900880973791243) (lf 1071964475802632260) (lf 1433735)) (node (lf 26941055131685) (lf 8043645201829859950636) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8634085152666482901082) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626117) (lf 105561169854475) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482931) (lf 864790092555223092) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 1103489670777962516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 8781587004781436207116) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 123154362990688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823350956079) (lf 8265105215404137693238) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195735) (lf 1103503967650562116) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408193) (lf 882806692101259286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 828759099599880230) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 954848889621086236) (lf 11611185285) (lf 11611185285)) (node (lf 963883583311200390) (lf 128649974808648) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076833839) (lf 828755799051681800) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 954862082686615563) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1053965465221382240) (lf 1712209) (lf 1712209)) (node (lf 3080313) (lf 7305604284502109274124) (lf 3080313) (lf 3080313))) (node (node (lf 14429708439) (lf 128651921014856) (lf 14429708439) (lf 14429708439)) (node (lf 1098977826827436180) (lf 8043744285419708792884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843415) (lf 1103472079396962336) (lf 1843415) (lf 1843415)) (node (lf 3277079) (lf 7305631310497920057364) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 139647305891940) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117023) (lf 100063612026934) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161194654) (lf 6493884492663606050824) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3457353) (lf 6272613645666841002010) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 6272640667264605274138) (lf 155653)) (node (lf 12819095703) (lf 139646433280011) (lf 12819095703) (lf 12819095703)) (node (lf 17114325151) (lf 954868679756546112) (lf 17114325151) (lf 17114325151)) (node (lf 53332689952801) (lf 7674476113383164837896) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1138699) (lf 3383707) (lf 891813892429758502) (lf 1138699)) (node (lf 30239724199971) (lf 963856089010061340) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453701) (lf 128650914381896) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538449985582) (lf 8191120055436793167880) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805715081) (lf 1008905279020367883) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 8634031084182186917932) (lf 3154468903) (lf 3154468903)) (node (lf 1513262256791076880) (lf 128649974825060) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2089087) (lf 6272613637970259607564) (lf 2089087) (lf 2089087))) (node (node (lf 1237141) (lf 981901273039798283) (lf 1237141) (lf 1237141)) (node (lf 65424633159703) (lf 963869284357554228) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 1103490771094913056) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 8191093040436098662420) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138823) (lf 3490135) (lf 828752502127362080) (lf 1138823)) (node (lf 10625756967207516225552) (lf 774704904660156444) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1153027620231119024) (lf 8043744292016778559552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821409) (lf 6124994647185017716744) (lf 17248821409) (lf 17248821409))) (node (node (lf 10537279629) (lf 128651921014795) (lf 7305703380186586021930) (lf 10537279629)) (node (lf 12416508041) (lf 1053928081826037788) (lf 12416508041) (lf 12416508041)) (node (lf 14698504387) (lf 9371954912317672259668) (lf 14698504387) (lf 14698504387)) (node (lf 2105553) (lf 7305766411889671651336) (lf 2105553) (lf 2105553))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 1008900881376870444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 1103475376321282056) (lf 6107586627) (lf 6107586627)) (node (lf 2105599) (lf 7305658327697637818380) (lf 2105599) (lf 2105599))) (node (node (lf 10404368998033136959498) (lf 117656804687958) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651925158) (lf 1144013269855141940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 1103489671985922086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 891813892027105312) (lf 1409392645)) (node (lf 123708011454609) (lf 8043600157037493141532) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 105561170149440) (lf 14161600707) (lf 14161600707)) (node (lf 6778560549) (lf 6051252706886319079432) (lf 6778560549) (lf 6778560549))) (node (node (lf 647215) (lf 85768752300043) (lf 8191237171017337569328) (lf 647215)) (node (lf 90068884478223274941366282) (lf 7822239236948668891180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960239354052) (lf 1008923972329013334) (lf 120960239354052) (lf 120960239354052)) (node (lf 2023651) (lf 8191291192222633558024) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 981890277923356683) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 819754094939258932) (lf 11879686289) (lf 11879686289)) (node (lf 14295916741) (lf 1103490769752735756) (lf 14295916741) (lf 14295916741)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888305635340) (lf 119855828107354) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819194011) (lf 963870381587365942) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701911) (lf 134703731900490) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506485) (lf 7231844335302459260950) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3391859) (lf 828753601907441700) (lf 73735)) (node (lf 12013887651) (lf 9371810766343270563868) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1008926169741606984) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 7674584199774221926408) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 94564845453323) (lf 936859785516154954) (lf 7600842271574581133446)) (node (lf 3288702989) (lf 864785694508711980) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 119854821310554) (lf 14027448523) (lf 14027448523)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 117653516124167) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 1008905279020531764) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 1103512760522489876) (lf 16577716439) (lf 16577716439)) (node (lf 3244303) (lf 7674521155976508391444) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 128649974808583) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719620923834398) (lf 981884781036519478) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862863) (lf 1103512763877933126) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457347) (lf 7674701301061115166742) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 828755800259641370) (lf 155659)) (node (lf 1318945) (lf 1144042957273284714) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 105559827742784) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 5903624711100845686792) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 3506559) (lf 1071957877524906022) (lf 614411)) (node (lf 10847144907794593103878) (lf 981870487519576092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477224663142154308) (lf 963886875201421396) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040943791) (lf 7305703361494888349704) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027071633) (lf 98962757812235) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 8265105209906579554348) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 1144042956669141092) (lf 15101206735) (lf 15101206735)) (node (lf 1720444884563509310) (lf 7305631306099873546252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416458901) (lf 116554944118791) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 981883681659109428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558295504352788506) (lf 1103512761327796256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391773) (lf 7674593213570546450452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7674584212968361459744) (lf 1204363)) (node (lf 12953329823) (lf 6715425576528734748700) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 8634040102376557953088) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 7305586267904576503816) (lf 7181475939) (lf 7181475939))) (node (node (lf 11610988677) (lf 819740903148535836) (lf 936849888971980842) (lf 11610988677)) (node (lf 11879620745) (lf 6715425585324827770924) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 1144030862041186388) (lf 129207314768067) (lf 129207314768067)) (node (lf 140753461969072) (lf 7305793433487435923464) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 7748434236364146507923) (lf 100062403674123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 94564845912108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1103489669972656136) (lf 14295916691) (lf 14295916691)) (node (lf 2105537) (lf 828755799320117260) (lf 2105537) (lf 2105537))) (node (node (lf 120407060603027) (lf 117654589980683) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 1053941276905127988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1103512761730449446) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 8781532965983954173972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 1071957877122252832) (lf 4630683653)) (node (lf 2885984291) (lf 8633895967397272535068) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 9371999937318829768768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 828750301493461000) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302673) (lf 85769960259595) (lf 882809992917844030) (lf 1302673)) (node (lf 129204227498147) (lf 819749696892747820) (lf 129204227498147) (lf 129204227498147)) (node (lf 120960239304844) (lf 1144031961552814166) (lf 120960239304844) (lf 120960239304844)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 105562176782400) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 864790089333997620) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 1103512759985618956) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 1071957875780075532) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 123152013983751) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752076954) (lf 100063611781174) (lf 12752076954) (lf 12752076954)) (node (lf 52232909938767) (lf 1103489673596534846) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522871) (lf 7231871356900223533078) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 3252619) (lf 828759099465662500) (lf 1122439)) (node (lf 29140078338083) (lf 85768618442780) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 1144034160575987784) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857655943338) (lf 7010510420318724866056) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288473613) (lf 94566053412875) (lf 7453376422963449479230) (lf 3288473613)) (node (lf 95119232770189) (lf 981879282807144492) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1053962167626055770) (lf 13893198023) (lf 13893198023)) (node (lf 17114783959) (lf 7231799293808627335180) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777031044682629126) (lf 123154362794056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 29140480991253) (lf 1144013269854912564) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631495) (lf 1103489670912180246) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178773) (lf 7453178241490100633620) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 8053882887) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 8634085132875273601078) (lf 12953575599) (lf 12953575599)) (node (lf 122610245099679) (lf 1103512765488545886) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162439) (lf 7674728322658879438870) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 909828290133966874) (lf 548883)) (node (lf 35736342732817) (lf 6715389547731715719196) (lf 35736342732817) (lf 35736342732817)) (node (lf 1441187619047604256) (lf 1144019866924679232) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 7231790284410349322248) (lf 17248821471) (lf 17248821471))) (node (node (lf 1663115) (lf 105562176487435) (lf 7674728331454972461094) (lf 1663115)) (node (lf 12282355879) (lf 1008892085149630492) (lf 12282355879) (lf 12282355879)) (node (lf 12175256455500754599946) (lf 981901273710936148) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203773485231) (lf 855785093397463048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 1053941278180196404) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 963864886311043116) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1144042956669255786) (lf 15101206673) (lf 15101206673)) (node (lf 141304358756543) (lf 6272631652368769122316) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1319049) (lf 116555078336523) (lf 1319049) (lf 1319049)) (node (lf 105015777091735) (lf 1008905279289163828) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 1103489671851704356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490079) (lf 828759098391920660) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3342687) (lf 7305658338692754096160) (lf 1597587)) (node (lf 12953329821) (lf 8043591149838238384156) (lf 12953329821) (lf 12953329821)) (node (lf 5033746499) (lf 981890278594658368) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 6125012661583527231496) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 981870486713761799) (lf 882806693846089776) (lf 253969)) (node (lf 1351817) (lf 8043591158634331406380) (lf 1351817) (lf 1351817)) (node (lf 14027415693) (lf 1144030862041350228) (lf 14027415693) (lf 14027415693)) (node (lf 811091) (lf 8781532959386884407304) (lf 811091) (lf 811091))) (node (node (lf 29139004465157) (lf 100063611633675) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702701) (lf 1053936877919060012) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1103503963624030216) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 7674611223571009454092) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 1144031962157006934) (lf 14698111123) (lf 14698111123)) (node (lf 12953526455) (lf 7896071254737473241142) (lf 12953526455) (lf 12953526455)) (node (lf 1810645) (lf 1103490772168654896) (lf 1810645) (lf 1810645)) (node (lf 3178801) (lf 8781541973183208931348) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 7674728328156437577760) (lf 13221568645)) (node (lf 6644097059) (lf 7822284264148849655836) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 1053958868151468104) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 7453205256490795139080) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433739) (lf 94567060275244) (lf 891820490707484740) (lf 1433739)) (node (lf 15771984035) (lf 864785691287486508) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 1144031961552978006) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 6493920523659648335884) (lf 2007221) (lf 2007221))) (node (node (lf 12147925125) (lf 105559961894923) (lf 12147925125) (lf 12147925125)) (node (lf 3557187603) (lf 8265006135112823734324) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1103478675661520916) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 7674737324360576057356) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 123152148201483) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 8634031089679745056822) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 1103490773510832196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326271) (lf 7231916392896497319958) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1122313) (lf 3449251) (lf 7674737337554715590692) (lf 1122313)) (node (lf 12148056227) (lf 1144000075715379228) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 123153356161096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 827437) (lf 7674593206973476683784) (lf 827437) (lf 827437))) (node (node (lf 5435957257) (lf 864790093561856052) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470540) (lf 1053936877918814252) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040714439) (lf 1053965465221365856) (lf 16040714439) (lf 16040714439)) (node (lf 25233924214) (lf 6272586616372495335436) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282159251) (lf 9328951368) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319140) (lf 8634031088580233429044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 1103512760656707606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 828750302298767380) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572614550798358) (lf 139646433263623) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115691372703) (lf 1053942375477182518) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699579551) (lf 5903588682303826657288) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293511) (lf 7674755344256643710998) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 8191246166121964421146) (lf 1138821)) (node (lf 10625612834976808796176) (lf 7895981168451274506268) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 141300197744825) (lf 954868680964603968) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305041) (lf 8191020976244990836744) (lf 15101305041) (lf 15101305041))) (node (node (lf 9887652990688889487364) (lf 119855827861515) (lf 8191246172719034187814) (lf 9887652990688889487364)) (node (lf 12416508069) (lf 85768752889884) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 1008922871475208276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 936849886690279432) (lf 1958065) (lf 1958065))) (node (node (lf 5570224147) (lf 100064618414134) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 8634058105779951190060) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 1103466580228128776) (lf 5704933443) (lf 5704933443)) (node (lf 1153061708850118878) (lf 7674584201973245181964) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1269787) (lf 116556286296075) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 9371954894725486215220) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867210) (lf 1103512761596231716) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277089) (lf 882806691967041556) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3490145) (lf 828759099197227040) (lf 872488965)) (node (lf 123708011454621) (lf 8633886960198017777692) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 8634085138372831739968) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7305604282303086018568) (lf 15772442819) (lf 15772442819))) (node (node (lf 647179) (lf 85770967482396) (lf 999900284157935664) (lf 647179)) (node (lf 1515657) (lf 810742498980167724) (lf 1515657) (lf 1515657)) (node (lf 14832771269) (lf 9371927891819419615318) (lf 14832771269) (lf 14832771269)) (node (lf 2023669) (lf 8781541966586139164680) (lf 2023669) (lf 2023669))) (node (node (lf 10182836931262867980292) (lf 954868679756480523) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 9371999926323713490988) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 1103473177566429196) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293443) (lf 7305703363693911605260) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 119853479051275) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515701) (lf 8633941017687197483062) (lf 1515701) (lf 1515701)) (node (lf 53332690034775) (lf 1103512762401538096) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 6272586621870053474326) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 8191246169420499304480) (lf 11074183301)) (node (lf 15235063971) (lf 864776897073512476) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 117654589980744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 94564711235591) (lf 909835988728627270) (lf 1695879)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1008926171352268890) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670533) (lf 1144019867529101376) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 9371810779537410097204) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1103490770289606676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 5903633724897170210836) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489035404) (lf 123153356161035) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 69823350956063) (lf 963870382527004726) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 1103512763743715396) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440961) (lf 891813891356016662) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989884648439812) (lf 3187075) (lf 7231916401692590342182) (lf 1188989884648439812)) (node (lf 12148056197) (lf 8634031075386093895708) (lf 12148056197) (lf 12148056197)) (node (lf 113263053914246) (lf 8053882952) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826438324271) (lf 7231889363602151653384) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940489) (lf 963869282075574283) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8043735273822407524396) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 123153356210272) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105589) (lf 7674539165976971395084) (lf 2105589) (lf 2105589))) (node (node (lf 14429905047) (lf 9060679752) (lf 14429905047) (lf 14429905047)) (node (lf 1098979476296204436) (lf 8265105214304626065460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843413) (lf 1103473178908606496) (lf 1843413) (lf 1843413)) (node (lf 3293463) (lf 7674566191972782178324) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 128649974824971) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 1144014369366786102) (lf 12819292335) (lf 12819292335)) (node (lf 9371954918371161129118) (lf 828739306377019400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490121) (lf 828750302701420570) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 828753601236353050) (lf 286725)) (node (lf 14966579351) (lf 128650914381835) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833775) (lf 963875879145504832) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818512) (lf 8190984947447971807240) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 106507) (lf 3408255) (lf 909828290939273254) (lf 106507)) (node (lf 56628540137507) (lf 8634040082585348653084) (lf 56628540137507) (lf 56628540137507)) (node (lf 40136939708425) (lf 1144042956669141064) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503584176538181550126) (lf 828759097586614280) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879456905) (lf 1008905281906409524) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 954857687056285740) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 8053899364) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826438225983) (lf 6493974566855176880140) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319063) (lf 1008922873824018516) (lf 1319063) (lf 1319063)) (node (lf 11437260579116744491030) (lf 9371909858729212428340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275530) (lf 1103492970118201376) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3359067) (lf 7010501426313609642016) (lf 1204359)) (node (lf 10625756967207516209168) (lf 8633850931400998748188) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1153027620231119008) (lf 8265105220901695832128) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445746397716005126304) (lf 6493929528659879837704) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11611021453) (lf 774704900767711243) (lf 882806693443436586) (lf 11611021453)) (node (lf 1515687) (lf 85769960865820) (lf 1515687) (lf 1515687)) (node (lf 15772246211) (lf 116555078467668) (lf 15772246211) (lf 15772246211)) (node (lf 2105521) (lf 7453340364479616499720) (lf 2105521) (lf 2105521))) (node (node (lf 12013723795) (lf 100062269456391) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 8634085127377715462188) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1103478674856214536) (lf 14430150867) (lf 14430150867)) (node (lf 17249067233) (lf 7453232280287582666764) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671595675) (lf 117654455762955) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925142) (lf 1053941275965571124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1103490771497566246) (lf 15101305051) (lf 15101305051)) (node (lf 3260711) (lf 7453367392674450538516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 909828290536620064) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 8264961085922410414108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 1144019866924908608) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 6125039683181291503624) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81605370723245044590002182) (lf 1053928083772227612) (lf 7674737344151785357360) (lf 81605370723245044590002182)) (node (lf 10994736874783047434250) (lf 7896026213243641315372) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114362766885004) (lf 117654590095446) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023635) (lf 8781650052977196253192) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 1008911878707740736) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 8633895980591412068404) (lf 12953460881) (lf 12953460881)) (node (lf 14832804037) (lf 1103492968776024076) (lf 14832804037) (lf 14832804037)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 119854821228555) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12013887643) (lf 100062269603894) (lf 12013887643) (lf 12013887643)) (node (lf 53332690001951) (lf 134704134553680) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522869) (lf 7305631311597431685142) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3424627) (lf 7305658340891777351716) (lf 188423)) (node (lf 15235113123) (lf 954848888547246108) (lf 15235113123) (lf 15235113123)) (node (lf 47833655337027) (lf 119853479051336) (lf 47833655337027) (lf 47833655337027)) (node (lf 129207851638955) (lf 6272640657369000624136) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 1053936877918584839) (lf 999913478834339920) (lf 1187857)) (node (lf 3020201997) (lf 9371810775139363586092) (lf 3020201997) (lf 3020201997)) (node (lf 14027448519) (lf 1144034160576069722) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 117656804573256) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466531) (lf 98962757976116) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 1103469879702585366) (lf 14967038103) (lf 14967038103)) (node (lf 3260687) (lf 828747003763834900) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 128651921014884) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 8634058111277509328950) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 1103496271471706186) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178821) (lf 8191210135125922136086) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 7453250302382673575962) (lf 286731)) (node (lf 35736342749213) (lf 1144042956669141003) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356162593) (lf 105559961960512) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 6124985639985762959368) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1155211) (lf 3539327) (lf 7305766428382346068006) (lf 1155211)) (node (lf 10847144912193109417990) (lf 8634058096983858167836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477220814650114056) (lf 963886875335639124) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17114718415) (lf 7453277314084833198088) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 98965375451188) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 963864884968865836) (lf 7449600047) (lf 7449600047)) (node (lf 1843409) (lf 139646433427556) (lf 1843409) (lf 1843409)) (node (lf 141304358953183) (lf 7453205258689818394636) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1319061) (lf 116557293060180) (lf 1319061) (lf 1319061)) (node (lf 11437512784544503480342) (lf 8634058110177997701172) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765570287405265141786) (lf 1103473179177041956) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 8781397857995132813332) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3539291) (lf 8191093047033168429088) (lf 1335435)) (node (lf 15100813471) (lf 7084360458003596869660) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 963875881427320896) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 7674521149379438624776) (lf 6778806339) (lf 6778806339))) (node (node (lf 11611119757) (lf 864776894657298443) (lf 7453376411968333201450) (lf 11611119757)) (node (lf 1450149) (lf 7084360466799689891884) (lf 1450149) (lf 1450149)) (node (lf 8634058124478159274122) (lf 116556286443604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 7453367386077380771848) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1053942375476805639) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 1053936877919043628) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 1103490769484300296) (lf 14698602707) (lf 14698602707)) (node (lf 17248821441) (lf 7010528436916257636364) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698127515) (lf 1053959969609433174) (lf 14698127515) (lf 14698127515)) (node (lf 12416639157) (lf 9371999930721760002100) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 1103496269324222506) (lf 15101305045) (lf 15101305045)) (node (lf 3195179) (lf 7453376399873705295892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 7305766425083811184672) (lf 4630814725)) (node (lf 6644080675) (lf 819740902141902876) (lf 6644080675) (lf 6644080675)) (node (lf 1613893) (lf 1008922871206674504) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7010483398720960593928) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 810742494416699403) (lf 891817192172601406) (lf 1433745)) (node (lf 15772000427) (lf 8633895976193365557292) (lf 15772000427) (lf 15772000427)) (node (lf 1695823) (lf 1053959967663243350) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 10537312389) (lf 105559827677195) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 7822284277342989189172) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 1103464382010146836) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 7305766414088694906892) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682651) (lf 123154362826848) (lf 121506840682651) (lf 121506840682651)) (node (lf 11946770586) (lf 8043735279319965663286) (lf 11946770586) (lf 11946770586)) (node (lf 69825364451415) (lf 1103490773108179006) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 7305658333195195957270) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7674638258362913259556) (lf 1237127)) (node (lf 55528894275619) (lf 85768752660508) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 123152013983816) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207784521898) (lf 7231871349203642138632) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5435957261) (lf 94567329103916) (lf 7674737351848366751806) (lf 5435957261)) (node (lf 97318390243469) (lf 1008900880974020652) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 9371999951612480929882) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 7305586270103599759372) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777044239291965446) (lf 6711476231) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 169328347856932) (lf 8043735278220454035508) (lf 169328347856932) (lf 169328347856932)) (node (lf 135804653068487) (lf 1103490770423824406) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 6051252713483388846100) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 9060679780) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 1008906380142968886) (lf 12953575583) (lf 12953575583)) (node (lf 140202699612367) (lf 5460866824533992112136) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211591) (lf 7453376400973216923670) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 7305793443383040573466) (lf 548899)) (node (lf 53328528777233) (lf 7084324429206577840156) (lf 53328528777233) (lf 53328528777233)) (node (lf 1441187619047604256) (lf 8043735284817523802176) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 7305577260705321746440) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155085) (lf 9060286475) (lf 8781532975879558823974) (lf 1155085)) (node (lf 100617059360931) (lf 1008892085283848220) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175328513094792527882) (lf 8634058127770183745620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1144045712696787118) (lf 882806691161735176) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1812111379) (lf 98965107179572) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 9371909854331165917228) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1103458883646619656) (lf 1728595) (lf 1728595)) (node (lf 140204310388959) (lf 828752500785184780) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1515681) (lf 1053958870097805396) (lf 1515681) (lf 1515681)) (node (lf 135802505339063) (lf 1008905279423381556) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 1103490771363348516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7231916391796985692180) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3375457) (lf 7674593220167616217120) (lf 1597603)) (node (lf 15100813469) (lf 8264952078723155656732) (lf 15100813469) (lf 15100813469)) (node (lf 6644359235) (lf 8634058116775067467840) (lf 6644359235) (lf 6644359235)) (node (lf 7181459523) (lf 6272586614173472079880) (lf 7181459523) (lf 7181459523))) (node (node (lf 647185) (lf 981870486713761803) (lf 891813893100847152) (lf 647185)) (node (lf 12416589961) (lf 8264952087519248678956) (lf 12416589961) (lf 12416589961)) (node (lf 14832722117) (lf 981902373222563926) (lf 14832722117) (lf 14832722117)) (node (lf 811059) (lf 7453376393276635529224) (lf 811059) (lf 811059))) (node (node (lf 46731190509573) (lf 1144014369970962486) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450159) (lf 94566053888044) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 1103512759717183496) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8191120057635816423436) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 1144031961552699403) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1515703) (lf 8043645207327418089526) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 1103492971191943216) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 7674755343157132083220) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 8191237162221244547104) (lf 10000375941)) (node (lf 11208532131) (lf 7896071240443822080028) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715013) (lf 116556286296136) (lf 55530236715013) (lf 55530236715013)) (node (lf 1925227) (lf 7674566185375712411656) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 954857684640038923) (lf 936856486981271620) (lf 1695883)) (node (lf 8633859947400709554314) (lf 7822284272944942678060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 1008926170010091610) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 828743704692031500) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1053947874981527616) (lf 14295408773) (lf 14295408773)) (node (lf 3691405347) (lf 864790091213045812) (lf 3691405347) (lf 3691405347)) (node (lf 65427317907479) (lf 134702523645972) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178765) (lf 8191246158425383026700) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084564) (lf 1053965467167572064) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738356211743) (lf 954863184614424630) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658228184424395685918) (lf 1103492972534120516) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3350935) (lf 7305703369191469744150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188959098322862084) (lf 3473785) (lf 8191246171619522560036) (lf 1188959098322862084)) (node (lf 99517413499043) (lf 8043735265026314502172) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1144037459110920264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 8191102041038283653128) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 864790088797028363) (lf 3288604689) (lf 3288604689)) (node (lf 95119165653132) (lf 94566053642284) (lf 95119165653132) (lf 95119165653132)) (node (lf 16040845519) (lf 123153356193888) (lf 16040845519) (lf 16040845519)) (node (lf 25233924214) (lf 828747003226963980) (lf 25233924214) (lf 25233924214))) (node (node (lf 14429642899) (lf 9060532296) (lf 14429642899) (lf 14429642899)) (node (lf 1098979476296319124) (lf 954862085102796852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101255893) (lf 1103489671180615706) (lf 15101255893) (lf 15101255893)) (node (lf 3211543) (lf 7010483405318030360596) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 139647037456484) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117047) (lf 100063612010550) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161194702) (lf 6124949611188743929864) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3342663) (lf 8191291199919214952470) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 6125057710773940551712) (lf 1204357)) (node (lf 10625756950164884652048) (lf 8043555121041219354652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691323553) (lf 8634031095177303195712) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101304993) (lf 8781316786604770230280) (lf 15101304993) (lf 15101304993))) (node (node (lf 9887652997286160605194) (lf 123154362793995) (lf 7674755353052736733222) (lf 9887652997286160605194)) (node (lf 1368229) (lf 1053928081826021404) (lf 1368229) (lf 1368229)) (node (lf 13893198019) (lf 1008922871609426004) (lf 13893198019) (lf 13893198019)) (node (lf 17248936145) (lf 999900281473581064) (lf 17248936145) (lf 17248936145))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 981879284820557868) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1103469878763061256) (lf 6107619411) (lf 6107619411)) (node (lf 1153061708850118846) (lf 8781388846397831544844) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 50029859676187) (lf 1144030862041055239) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015642841239) (lf 98962892423220) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867162) (lf 1103478676869480486) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326241) (lf 891813891221798932) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 7305703374689027883040) (lf 1409359877)) (node (lf 12953329809) (lf 810733702887145500) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 1008911877701107776) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 7453178234893030866952) (lf 15772442787) (lf 15772442787))) (node (node (lf 385031) (lf 85768618082315) (lf 7305766433879904206896) (lf 385031)) (node (lf 828759099600830600) (lf 9371756731943835041836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027366541) (lf 1008923970986836054) (lf 14027366541) (lf 14027366541)) (node (lf 2007267) (lf 7674755336560062316552) (lf 2007267) (lf 2007267))) (node (node (lf 10182981046450943836164) (lf 963875879145439243) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1450157) (lf 1144008871808794668) (lf 1450157) (lf 1450157)) (node (lf 186922681647124) (lf 134702523580428) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 8191147079233580695564) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 119855827959898) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581241) (lf 864791192066850870) (lf 1581241) (lf 1581241)) (node (lf 53332690034767) (lf 134702926594110) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 7231817313704694988822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 7674755349754201849888) (lf 13221666949)) (node (lf 11476983971) (lf 864776897207730204) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 1053959967663112264) (lf 14295802051) (lf 14295802051)) (node (lf 13355938164155175485482) (lf 828752500516749320) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433759) (lf 94567060504620) (lf 936857586492899398) (lf 1433759)) (node (lf 24741897609229) (lf 864785693166534700) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 9371954915616207143002) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136348821) (lf 116553870278663) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 954862082686779444) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 1103492969312894996) (lf 14967038163) (lf 14967038163)) (node (lf 3326221) (lf 828744804740546580) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1144037459715145824) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 8634040096878999814198) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862875) (lf 1103492972668338246) (lf 140202833862875) (lf 140202833862875)) (node (lf 3506497) (lf 909828289865531414) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188989885118226438) (lf 3219847) (lf 7305703377987562766374) (lf 1188989885118226438)) (node (lf 99517413499013) (lf 954848890963263516) (lf 99517413499013) (lf 99517413499013)) (node (lf 117661100425350) (lf 139646433263688) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826438291535) (lf 7305676339897124077576) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715085) (lf 981883680853491723) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1053965466160939104) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105565) (lf 8191048000041778364428) (lf 2105565) (lf 2105565))) (node (node (lf 118209782145171) (lf 9329115208) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 963869283015376948) (lf 1499191) (lf 1499191)) (node (lf 15034138836) (lf 1103478676466827296) (lf 15034138836) (lf 15034138836)) (node (lf 3326231) (lf 8191075026037589147668) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 9060679782) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 1053942376416755766) (lf 12819292319) (lf 12819292319)) (node (lf 9371954918370892693662) (lf 7231754255613330292744) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162443) (lf 7305631313796454940698) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p40057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a4e18e8696a52303ec8fb428d80d20a323b3c4e90d59031e3b380c6a51f043c946c4e901c94a2e3d0809c8ee7216c3b952898912140a943c40f04394a160459210a5071fb43a55281866e039293fc7830fdd49f61db83a4a4b310d492c527b99de336c93cc5c51971479e8f380c6a3830c148e051e98fde200643f88008fe3024c18880e48ecb0d140724761818e47a40b6407b818e1d843b2887d10da1d2c3f8807b08e912be04a84aea33f031c8cf8760a4ef01c418980e4a4eb122c280526b83d60224935407b801201ea939c6030a0d49c62078a52a4df13a4300526d87064742935c11907064842934c64f0ed1499e01e809ca4cb193c3434769818e1da4931c83310ba1a1a3d8d2150f614986032848908ed471e8e380c6a4bf144c072476b8ed6031a92ec70707d1496e032816ca4b3197424e52578c0a186292ad2151019494e3b080c6a4a30b64197524fa3860a32432c88110ca1aea924c0652491493690a87b8a49703c403fc06500fd49260208076a48f03c417f91d0a48b01948ef5243881e0cc28fac6050a0d474603291f510661ea41458013000e47428fac0650ea61df48fa51e7a3ce0a3a920c7790f09475600c80c723aa1cd23d9c8330f651fae43687eaa47f096417a47f78fae1fda3d0c7a1018d1d8e3b180c6a3af031c8eb81a08c33031c28386190ec148f690b821ca4770194074809900f248e690a875aa46f147c2de8588a46b16f467c42c381160b0a902c8130fae1d7a177c08f02020bbc902523390e61f7239ec8330e7946fe06391bf00f148c628d91b68e8b1d1440e5147a28e1822917c88710532204414487390ea21ca916c769018d205e4408816a45746941b752298a1e1ab2913c6e30b8a1c32912c7c70fc6488e43d9100a4430d24212521f8cea310a3b7c76f10fe1d3290ec4f70bf9486e26f91f680a303f402851bd819a034c8de47ad90fa1eb290cc2510c9e0a423d2c86d0f49485e3cd921590da1d3a909c1bb043948260349208a423019c06391e902e1483e21e84cc8e731e9439c88590d0548361b7920ba34a1bda904c03f00ed469e8d386f6a40f03dc8fb475990fe1d62902c05901611ebe43f87aea3cf479c3d251fb80d247ea8f1c1e1037a031c04d87a18ec221f43ab473f81da0b841974051811e014405847338f421ea4399873f0e961fd48f152038eca031a8f1d1e300f5480643687f0a3ff1ea441987f4a3fb13bc30051fb84a20a328fcc4350aaa11e28fbc0c70ec21ccc3da832ea3eb01dc002816aa3e7026419691f18eb221fc3db51ef812a47b627280e4a3d747a406351e5a3ca031a3bcc86d0ef147a63bc91e790da1d928f2c767226205aa3ddc73f0f75478e00484768eeb21f43ba51e180ce010407891df80ee477606391bfa37e1d2a3c3c85b0f0d47368e687a0a3b707a40b551d990fa1e823c1c87f0f051fb643e87eca3af1e0c8eac87f0ec5474e3cb821ea38f471c3b4477b8ef6216c3d351d182d601dc8e7c775239b21f43a551cb90fe1dba8e4c349085544ae04a912aa38f0a2c8e2c73f0f512136440884ca3871ea4063873f0ed14706128828aa37f21f43b051bd80ae02c28ddc5bb0c4d442e36c910a8f9b221c38547478e8e1f328dcc26104c61b428a7c5b9229d46de29f91b5903a1be43a2c74510f146ce3a4917e91071b648d487498e92220a8d8c6b90b1146be0be83a8a35b029426651ab8db61bd28d4c6d90e19469e1b891a590e21efe44087bea34721c437c51998daa46623a1c8730e861f7420847498e9221bc37c51a1864e10428cfc7331012140a8cec5190a7d466e373846f0ab146661ac8376a32f04bc1b851958d720dc28c9c6d90df146463ec9178a31f097401c518d843218228c5c6090a3220ec8c4c8190a7d461e3a2883d0c114616304883d0e8a460e3ef8412a303146c2c4517f8dca1c328bec41307161f643e4c8850f9145ee40b8881107145e610c8412a2ef054c0eb51758a3e16223e0c7c108261d0c3ee5173910622143de5171877a45b28b7c35106e145b6369835b02b20dda8b5c5ab0e05219e43386baa2d3144c35651678f1e206643a8818904f209c442878aa2cb20548b1c885104d4586413888510dd457e35d882b10ea219a8aec559102a20864428820a2b70f2c1e6836705ad45663c7915790ea1f028aac34d06730ce40725153806600d432051518b72029411d81d8a29f08e405281d8a29b0c6416b514b8b5612a426251498c0e451e43988751075451637283d90711450e28c853ca283096c12c83cea27f0f2c1e7809304b20c6c16b513d87e20f2a89dc09509da110c2575139865e44de3d0887d0f691f3e43e87cea26b1ca438151338fe644c642d877aa25f0d6c1ba512d81ae037401c425d84b60974368447b80e613b423d512b89de12ba894c4f701c9449e2d884c8a24b13a4891c1fd0bf1448626885048c171704305483190fa20c288fc5b10999447606580d9048d446e3f6861990fa2022308c6190c221c0a88cc4e70bf701cc21d847c8bef17ec07085f6a22f139c23d51158d82444e2dc87029087220442151118d82443e2d88702a21b048c09581d6a2171bdc385910990de441e4428882a20b1b7437c5103825606da880c6df0df143fe295852d007143f637c86b306dd43ee12f8319053143e62de90f78a3e161a87ac46f0919) (ReplayFast.packedGroup 6 0x39299fd33f26994d46377892d2202280299fc59313aa4cfc35e871d269f2784344867113f94d362c989d526761c0a9a5c6dd26931be49a3d23308254d1611d822b01c94d0e3698702a68321cc880533f811202342dd85df0bc627044d6851f0b1d4cf609c81c6a677022404685a70b5e4cf22c9d33b0b2616e4462533d93824c844ca4593a67a255499587910fbe1e2c8b182190b260f4c2094593a676164c044808d0e4216ec99f533da676164c044808d07e21c842dd933d0f16458c99fc58b0b56270299ec089010e071c0e2820d084e0eec48881390b6a265299dc9e10ce219d44fe88e50d120b3c38186bf0cd54ce63449337859e19aa99ad16326414cce16783c8a663096416b532f86761092996c71907954cae04480872651164e37689ad14021bbc49686bd01120234043859312aa4404438878d105243e44e087030b5a2314994c2190389164e37689ad14021bbc36b86bd0d9202241f8859313824c9e91b8fdfa64a20aa2c9c92d135a023489e83c90e06164c0d781b3036a43ec2d488c50302265428c8fdf0df221c440b853f02720eec488532590e61be2991c4e90a2a0392990c51b0b194c7e03487f52402471498ed2032637003c1465319811a137441f5317811e03fc07253158b56168a3cac653108a1e52989c4af087a447a30dc10d0c354c460fe810d25190f8e180840f07c54c3e180840f245a1f4c1f1530d8b660772985c47726134a0c03c53078bd214bc2ce53058b2e440a91ec40f03ca48f2981c1ef070605aa2edc52f0b4e176c2ce53018ace06028e3c08900d20c2c0f591c6a55718fc95552ff8c821b4297ec6d50e054bee2db8702888b111c22286d0a3af022c18391d6a5f316c426251f9a3f20a327efcfdf21a14bde2f2872725eb1a3c38e52f38a36161a8e6c24b2492473414552f186b20dd2977c4d5107d4bb6037820501c94bae37687270bc61c82974c03d091601e4973d23901351a863508702a5cb1a2433647398e7247ea94bc06f252d4b8e3558702a5c303a401e80768c37186c12352df8e521c7a96ec11903414b6e2da8702a5b3102c96bc361079d4b561f780e4a5a70c54104928ea5a3082489452cf885e11d2966c68b01c94b2e10f809b0eb21e62964d23b08c54b1e21c8794a2530c8c894457189e615c424052c58ee21d6a961d217043d4b060b691310e754afe3528702a4eb0bf490492750e954af62aa8170a3a720fc8e952bb829209d401c52b988a204fa95bc7150e054ad60b6924103454ace3f48684a56319bc31f8280a53710ec241527584a249d2945c25d05014a2690a8078a4eb1eb4163526b8e821ef2933c83f25514986376871ca4b71c6c191840aa3eb47d440546bb904a1aea927c11903c2493c3ab5259a42a01da929c43b08c5493e3c081a0a48f473c03b52438b62091a91dc441087e1b4290cc077239e476a389c3230e26102a8ffc7270dda178c38e51f3907a181a1d5c0ed008e0b848f943a387461b241d551f9a3fe11da8fac7af058d47ce04391f2a3cf021c94551e380d2493a8f0c06923cd221607591e2910303ec944473380d61cca43fc1e323c121f607a927490eb13548fa486d8602490a435c08d24b121a6185926a90cf01ac90c486389b647e2430c0872475217e0f1929a90bb078c92d485b83c6491a42ac4d324c12146043926680ef019403b407d80ca01f203cc06500f1068604481a0851701a4145409d810e0272162c08b0589068e04481a2834b02240d2447780d611da04cc0870131125e046849688eb01ac23a447980d611e2148c06905210a3e034828e82e3019c0b8416d80ce05b20b7c06702dd05ae033816a892b023424a4499811a126224dc08d0935026e043809a813f021c04f42c781160b1a24ec08d0939212e43a8866904721d441147f990ea1fe23e5c8750f951e36440878c8c7721b431d473790da1cda3b8c86d0ee120fe43e92528e6321f439847ff90fa21523f1c87d0ffd1f863f187e08f8f1f8c3e347938fc61e4a0fac83f03e920f641f883c905b20fc4164825907e209240ec83f10391ff641f87fc8f2320fc3c8443990c210e2424c86110a12116430884a8ff721843fd484190c221123a0c8850e8120d644288488faf1f5c42f48338fae20d2409c7d710251fa6419885c8f3b216c3ce473590fe1cd23f2c87f0fd11aee43586ba8f2b21a435d474190c61aea31dc8410c7510e63f2843883eb1e540fa40198e82006239dc73b00311cde39b80188e6b1cd400c47318e62006291ec0f100ca48f28e0c0692381476e08c806723b54ab60f092aca29b024c8a6511780e6445a1bcc6d506f10dee36a837a853301c414c42d781260b5a23ec07308f9060603781808163023c058454b8da6152a1bbc6d506ed0df636a837c86eb1b541ba51038122440a0dbc091036d11fe039847e890301cc240512f8daa44ba23dc44308f543ee03890faa55f1c9c381523da47a01da956c089022e06ec0d052ab8c7a00e23a7c74f10da1ee4198520981e64822892c61b22494aa64048504a54f1f4c1f4448380e6120a952c7790fa14a8e2fe85ff254314bc2d1529f8d124a7639287228fa720cc3e94fdfa10e0e0c7ef51c38b8a2c2a403c7d7100d1e0643e87808f53470c148473d8516006439e87a8a53704540b552998122080c947529783f2039294ac1750259)) (q (ReplayFast.packedGroup 6 0x4d1e9a386faa89320643ee5353848a4d4aa23d317262551162889345a68a50f2a21c589104e0712a20c527287f1bc4368543982fa1bc4a1c54118d621acca08543d8b66189aa1dc3b1233150e6297859d11ca15d2a1bc1fb276d50d625484caa8671bfc25184c8a86317042c3542f815e0bd2a16c3d9082550ae86d8ea1090e438aa14ce6b2106121c842542784f20df2a12c2e11e5950662d89418a847090c215541d812a023c018801d2839506e2db941aa84316e4264541f8dda17e27b3cf751ece06f476b54178b4e505aa0ec4630995506e3699362a82b023c0489414a44b48941b8476989ba1da2a0cc095011e143c2645417812a02442ef85a0a82b16cc11e81d8a827146c29f54118a7e503e1b8940d8f8e207aa05c08f01260bd2a04c08f01260bdaa03c33f05e9500e04780932805501604a809325c9500e19d82f4a8031b7ca01438ba8020e2aa01c38b0df250063a3887aa7ff17042c452a1812a024495053fd807a01e491c8850a7f7023c04885b3046e07629fcc84b11114fde34486aca7eb1bb439053f3a39e05aa9f8c6af0d6a1562173c7bf05ce0dca9f7c26504ce1b429f6c6d104ce0f3a9f5d0f90b7a4fa641488390c114f9e04582fd24594f9630b85fea7c701a41258730a7c3137421a864f08f14f7e08c8760a7bb023426d883ea7b703b407b8df4a7b305541be53d78cae0b5a9eac1fb01c94f4e08593d183fa03929e7c4f5090143f620987db0fba1efc43990fca6af14bc9ab53cd80c24b229e5d3b701ca02441e753c9a68e44029e3d30908e948be9178588871f043407f8ee0870f0e1c359838e9f1f0bfc1818f8ea78b00f404d53c38b0612529e0c7870eba026a96ec1e925b94efe03c93bda4aa140a9ddd2590eb54ee6074803d0c3606e404d53b781260c6c07253b581e601da9d9c11502323b2a9d8c7350e994ebe3ed8412a75b00fc03b476180ce1d829d5c1e9034249040b647b18f620b0a9d4c2dd274f094416153a580c200e29d1c7270e390d061a093a1814e0bd2162c2fd049a0b6c162539f8ad64e760ff812503014e6e2b184f30901239627688e4a3d7078c8f5816ea733455c3ee539787d60d841e453958b7202bc0ee5393a20e1c22918c51924614e262e2922726ef182499dc83d111948c6913853f10322222502c33b085528060a8837693c309e41ba49d58b5e1c0a4e0c6d924612656297859e92ab0f4c91345938b262802496c78d1071244618d840a91cb110c23e48c5815e0be2451c5c10c11176e25485da8b27164c50288a310e2464a451c8290b262814044808d11464cec2d5937713a9228e4f0867511ca20a4451808d010e4e4c4e0892d272a26544aa87030daa357c6a38911015e04e446249558f1a1cac39689d512aa4cac9c4539593c220a433a88e527262704496878d0da61c0c395872d13aa255499588c5015e4afc26453938b262814044808d26424dd44ca938113a94e461ad83cea71f173c2c7538d902e14f29c5c5290a954d3e057934ea71323149c3c5ab015e06bc0ed538582fa4e0e3788574a6ff1bc41d353678b8a18224d6c35107b20e2a451c12f0112021c4d689d5114627049b381c7118a16cc9bf899527031b4c4fe537f8b26281436c8089011a4db67ef9320a6d71bc40be83a6a6cf1e2c04488a3138202348b19321132a1b4c4d689d5267627f29afc2cf079d228e4d689d50b4e228c36089fd8e561c0a451c9ad13aa169c09788a30b3a2784496c67113f9228e2c98a050b761b649b388870e1a0f4c2ee85e1114602140448087125a23140e3878f22ae4d7c1e5859907924dac47282c901ca143c0539126a6d719d44f049fd895227f2496c3d30b4e164c50281af07961b0c1b08703125a1cbc1ec8954a6cf17742f08089010e1e343df81c7118a06bc451808526be0f2c1e7831b22a203929afc34f06b64d7a9acc3d3079526b69ac8995025e4d84097936d26b226544d693731382181c2dd936710e21e349b5537b8b5612a42ce536b8112021c9b549ada6e627042c98a050a2e14bc29f89ad102e17149be5359a6da164c502937b0a524d644e088290b824df641c8606a6f704bc044808726f623140e3878f10e64d9a9bdd36d0b26281436c85b70df221e441e86070b7617049ab89c0a6db4db44ca8593140a1b6437c88710f1a4dec0a988c4a6f704bc0448087038d4de62e08fdf0b154dde4e093758b82162a9acc089011a145c2949358a6db164c50286d926da4dbe992883aa6db04bc9b989c10b26281436c8089010e4db49b788c50dea21c43c681c6a6e70224046932126e3146c8c4d18910554dbe2d68605041a164c50286d9035e076402b86f9025e164c50286d911460214438886f102e441c29f870d0a2e0f4c2d183cb02420d9c2528038a6db04bc2c98a050112021c30485bb0b8217144e089ad0a5e4d9c438878d26d7071c46293698b5a4d5a9b3c593232628128e4c72d23914d9622e87e510154d8e3968702a6c320e441d881710e614fc35886f88b271c942c9535f86e224429aec15d0a954d6e27d8606a6a314fc29e812f089e4d3e0ee84cd041a13ec307533f8a5216722c9c59313aa4d3c2f1933f13591d9619a8764a67f4cfc4158873220a28029a7d34f267e20ac43993510e394d662c689c0a6af06bc2cf53558d221a3c072934526a71454313534d8d22) (q (ReplayFast.packedGroup 6 0x435a7a1cea50056006c2bc8e93090e3d0c23190d69e87121c7a184870a9a00ac00d846300e201bc03190831fb6410c34d86a901e2078c86d90b500ee1384186864f242a480c864d477002211e27a1c03d295a37047a18ff38d4a13043814e938a9a01cc03790df1fba438482280f11d26404c08c885d22621d4403b803d00863d1425f90d49d2703740398dc301b23a4c0398dc30b564afa752c07300da00ac00d87391d4a3a64a4a8ff31f3e42762a484629fe73a94039873900da3a64a4a90e100de3f74038908509fa13fc06c812f007e04547f9874b0e9a1d4c3ba875923961eec98190cf213a3d14864819b28ce07340dc9013027e07a429c816d256b15342bf50c980de01cc7ee806d025e01c484280cb00c6006c85b82ff065e0b6405884b921ba023441f81e903360734809509d80da01cc74c803f01b2026c42881b9038206fc8229013078a519c85482dd216d3fce0368073275a3a62752c73900e601bc75294b51fe53a9695a8739032615fc06e80d900e63a9470a8fb30a8e3d5c2ff5077a4b2200a7c0c2b31f01407601e93bb01353d5e36994a29d4b4ad427f87391d4a15fc29c8197091603640398027007e0454a5a905d21e215142a392c51eae41dc0dc81bb203a12e42ce81b6a0ef01c4039909d007e04fc3b987512492482483b82ab21914b160e092c4a96b4ad42bf86d301ba03642fc85ff0b52528a7ffd4b51ffe06fc78654b5838206ec77d54b3917a19c446347458e8a450aa46c77502d54ad62a68ea509161ce427f807300de00ac00d81930af2118c70a8fe9032e00fc08a92b520a551d601f8115256b491c42e4ec78b5652ba75ec6d90e113ad625486689d4b1ce403680731d763ad40388e7100de38b427e84ff01ba03640318193032e385c729811503c63b1c2a6857f0bf217fc2c085290b521c142a592b523ca480c3b1876b07020e0c40087d71d4a1c6c75e86850d0e18cc14386bb0a421cdc24a80451d6e12e470052b580e201cc0368e71061a0c2c75e871b1d493b1e036807300de38b40f1811500e239c406e80d90ec20c34182830b1d7a39fc752871b0bfa16041e292b51c793ad603680731a5e037406c808d01123adc71e85991d2717f4721c725295d38c605784cc922f092ca3a4739890a122427e84ff01ba0364037806d00c6245c37f872d0e4a1a6435387391c8652cc75a85ff1d3e3acc7188e930afe15140c981970b3a387472c811503c652d4a468ec706064792a46c0db01b20dfc205948ca96b01b404384b91c0d3ad67428eb4a9671604038806f00da018c7358e771c4a39e47348599060639cc0468435092a201c3b581e3032e391a934c57908c547ae8a386fa9d8310d49f091e909293ad6242848909fa13fc0368e971d6a3aca721c4ff09fa122424289170dfe1c9434c873901ba03640368e430bfe3a1474b8eb58af247aa742c5792959390e759859f132a15142bf473981ba0364038806f00da018c2fe8e9f1cee3acc7188ec7061a1ce4721808903d21d8c3c18193032e38749568e588e7301b403880dd01b217f473b8ec70c9e0c340378e3100c6009c0db8193032e077470e8e59097204540f18ec1011a1ce48f28e85078a523248bc485091213f427f80dd01b201b401389171d2e3acc69691eb296617e42fe854d1d6a38ec97d81b69d6b1c14036806f1c5601c47378063011207a44348ea30e363ad41869268a96714a42d481930a9547ae036848500de1224715857f032e064c2a685651ca238540f1811502da1ddc3be877910021fa43cd91eb0b024ad471d85991d5e520e21a8494a3d701b40378e2b03c601c473780dd01b2009c2fe8705296638ec0db81b9290608748f5840d1d46496c75a830d24c952ce044886927be3a8c186871b1d6952c60f493dea95f03640139113036d52b6015801b08c5245e015801b122e118a9a1c2b90d5947ae03183830616224c8f549178a8e4d0a475c8eb122e09c44f754ab8f7e0dbaa54c38323c9529ea538df5037e38caa53c1c1037637caa52c5ff29471c9438152c581364b1409f54a180da021c0468dfd09723a6aa4fc30d05fe3a8434e8e86a93b525474c530b802e001c985549b841a066aa4cc5192335525e4b08139116138560398e150912122c7d24e1580e601b470b84851c295256244848b21a9524e3a587ed08e9524624490e0a91f0a443bd8170a91b01bc0368e3107063aaa9c9d393106d47ce38691f31119522e1b083a8a9130f648bf8411290f1f8444754858b5a06bc0eb547fa7c651fc41f476f827e1dbc03b548380e201bc200836107595206038806f06b20ea2a3fc3d507111aee37386bb233551f6410883687ef01c403783f707450b1e32e82c6a8f71d443f9848908ea002403c43e383ca0f8aa3cd1cf02dd51de17f931ea8eb0bfc8f147338e660a328bec1e903d645f2a39c361079551c6125946f861a0a32a36c50125134a24406512da25a11f2a35c4f508f94bd639292f4a8d30344067871b0d2d519e085841f0c2e091aa32c6ef0e3d518e18180ed2405518624b86830fd22012a2fd113016151762c181a4a8b7022c0448e83078a390292ec1f3061e4972a2cc1e9023205c2a2bc06703e248b2a2ac0ff039a02c2a29c53128a3112c368544f860a0a42a26c1ef02e1512e2d584a1260d4ad60f4811903764ad239cc65d0e71) (ReplayFast.packedGroup 6 0x420c34d86a9285642d432780f32192531a707c89b090e12240c98e0e9c230ae48614e0f9f223da47d449b580de3f6c0c98f609137226c0c989b4938b01bc03681e703e2388a4dcc07100da39d407c8e46936b26e403689b5130e113c3fc806f138a15547058f691ec927164dc87f9136a137c44d8987089e01c403789c51ed23d947c681f11c1e3b8425c8fb705723e6c0468063298d383e4c3844f1ed23e5c074803d00e23e3403193f11f05271603684df00de386c70589c5096212fc0f88e191bde01b40388e0f00c61a6c3548e1f1c224f849009462938b021c0468def097238624dcc9b50912226c3fc84df137201b4a60806f1c1607c403181971c1a03e4282880927ba20fc70c8087097237ba4dcc89b136a01b424487f90c0a52f24dac89b0ff201cc4da89b91f62271430281971ef52716039806d1c2e390c0378f6303e2135407a8063138a499a7afc8130a09390e03880731f160bfc15c8f98938b01cc043808d1dba12e47d749b98326226a4dac50f00e6226c4c387f90b7612f425881931f5e52b42a2859d0af226d44d089b90b9e160c4ef8e431ed526d63fc85bb113601cc0c984b11f5e52b44c384bd0a8a16742bc84fb089e26d44e286fb0ffa12324dac0730b0617042de8f6b1c8626d244dc02b0036226c2314e13903e1f1c1b9489b9f4201b43fc807300e201bc2a48e131f3e3d7c7c386a90af2226c7ca4fa180e601b4a5685491c263e7c2448fa0a99f151ca5654cd8d9e532e3648574a993036c06c872f0e4e102a44dc4df00c607c42aa889b298f03cc17f883f0ec21d2c0028076a98b37842458dd4a96f09448f15467860a47ea9ddc2e1277621429f8c2ff04960b848f3809d08da1d6c3d2828c9ccf01c403682ff05fa399a830c6df1c3b482c8b749878056006c36984628ff31fe470e806d130e418430981931d3d418670e87f9130e41849f881930afa121403694ad1d2d4fc670e898700da519a862c1af28e541864c394b69f674fc432849878ff238744c384870916113c03990610c263eca830c07303264eb24c3c7f91c3a01cc015801b130e184c0c9857d08c6525486b5049a0921224822505da0a6122482a4fb3832643824c3c57d130d3a4e15c90c4930f52b40c990d892074184244905c8ff31fe44ed890313a611bc36d89a10dea21c440b8e93090e15e44c34e939c3a064c3fc89db13a61b6c37a8871102e240c70e807100da39ac3278ea10d363a742428e970a92261e2a1898692073874a62890300e601b42bf818f03263a64a4a8e92920752dc70e94c50ff2276c039807100de064c0c7857902b252549d690851fba41144d089030d521b7485b86f51f66216aa5bce1d00e601b4a5b54c59c3a1524a564fb390e23e8e3df916e9c3b1fe470e807300da385c7d18fb1298a276c44f848b01ea01c47c58063298e15e44d08fb3139d531ea568e14a98b38740398fa31f6238547dcc02b003649a27d9c6dd0dea21c4437884310424fc42ac86470a42148c020824b276249227d1c0731c3a3ecc30987f91c3a13ec4e789d313b61b6c37a887710de1fec410848d089e11544c385b50a96145c293919b1341387670e8487091253147d18fb8a98b3e447b454c38c9e274a7d1c4891f423e0c1df82b91f463e6a934c57d08c538760368e1d1c2600ac00d94c31c3649a470a54c38a9a01b4a5d94bca98301b40388e0f05fe0ae4708425584aa094c3a054bf8dea1d0443754bd832e383270ec06d1c3a00ac00d94bd0c2615f470d84631c2952f63fc8f8f934211bc4e949ff939e19c44eb47f981ba0364039807100de01b403186031d4a1fe44ff8e1b1c2e384c7058e1d032e38340f194bd0afe17e42da85810a52152c25884bf1c3237bc04684d9086a125407586a90d36201c7088f8f0ed552f60368e1b0a9a52ee037806d1c16078c0388e0f00e6385c03186a90d36384470f8f8f01ee138432794b908f2004400a8760a9731fcc9009131240600340b649ff8c061fe4039806d13fe52de0c98e98a96b0acc73249ff9d4a1fe4038806d03263a74735869b13fe3a82a3bc6d5222527fe32789fe8ffb1ff443c546783263a727ddc08911093e0640087a29e870c2c93647f98ff2064c7a149ffa8ce27fa475c7bf06e51fe67a18ea511d63e04a3389ef0c0e20ec3fc864509193eb625a8edc9f0301cc7c048eb9e863a942438f911ed223ac7c1c2b31f0523ae7cb80711f1a01047dc82ff1f463eb4a3383b911d53eb620680f305b20cb47d3d2590f713e8e0388f8d05fe03cc125806f1eca03640cb8f7d03c6216c924926d06fe1d2c7d191d924b60a343278fba9f2f0ae47cd4f918056006c36984631ab53da635486a50d364c6c7d68f9701e63da47d38f8989664afa7b4c0711f12193c18684e100de3d8406d80d900c6009c014808d086a518432b865d1f220b5c16c91f70e0645ac0f485b9036e3da27cec03d23bd3d0e75280731e863e847cf8d57090e3e7498dc4bd257d3d0e0c78f432635519e8a486faa63715fc2a4806d00e63a949d6869b2856037435480d900e201bc031931921aa43648418fdb2086138432785ff061a03c40f187050d0e21643eb87a526361daa98cc07300e201bc0318487008642147ee9045216e0c3407881e300ee1d2c3a6875326321d643dd90dd066212d410c809b1e894eb686f90db890e)))) (q (q (ReplayFast.packedGroup 6 0x4f41778eb70f62030c0f18fcf1fe23f5c73f92091ebe1d523d8c0190c3a03c401f807300e201bc763909b1fe2431c08a87b124113b1e00c861d01e200fc73f8f629d6f0bbc00c80f10c3a00fc039806f1d8e39fc15c8eb71fb939fe3018e7e9d8f0bbc09e80190c3a01bc0398ff103c60454078803f0f6201da75dc5390afd3ae60f1811501e200fc3d8c74b0e9a1d443ba91cb0f3a217409f821f0a9a124e29c83858c0615fa177c13d0032187407880cb00e601c4037801b037207040dd838521363fc47aa901b03c602c416c849305de0bac83a90b12492092c18287b0892701bc0398ff100e2426c8638ec7241249b43a590ef0f5a0f149d390b0870b18740e081b9003203c403980cb00e201bc031801b09163ae41c28fdd1f9e3bbc7f480b109720b6415c8fef1fae3b1c04684d124121d2c3a9883f0f76083c19643858372187400c848b1d72070403980cb00e2006c1c290851e4a424c05882b9097241fc84c808d09a2124c73183c520ce423c180887e89270ae415982f0870b078c30e8115037200642458eb9038203c401f807300c63aec7a282b91e7a3b1c904885b24da1d2c3a6838507023d3c3ba83c510ba3cc404592751f1a20fc29084930c6e4b1a7a9c5ab09913aee09e801900da1874097806f1d760ae40cd4ebb9ea63b1c06c8027036e16ac0f1848b01e201cc25c8599298a4304878870310b6181426a926d06fe3aec87594c9113d3d4e76380d9004e06dc2d581e301e201cc26289870e063d4c75d84d709a21a648794f538116023485783c524da43b2763c07305fe0c2c18290bf078a429275dc1e301e200fc03191de9d7306ec078807300e201bc0318fff2012404c7e0901703c612e480c82b9011a1344808920905fe477275bc1e31ec522e673f88b89d5b06ec96e4e538c3a04bc716c06f00da066a09ec13d03c601bc03981e11f8201bc0398d6f1c034afc3528ec6827b006430e80f1007e03640398027027a38047168e53257e16d42dc85ab097a06dc7ff88b31c7a01cc0378f531fd2405c9278e149d1b48e49044e53825e01cc0378701130e35bc6ea8d4503ba04540e092c51c7b115445e4e2d80e601bc03184b509824afc3698d6f1bbe02342bf86a90d3615346da8de509ba531a700c01900e618740388da71c023fcc7924e0180de01cc0388fcf0c430454078803f1c2a4b143ad85390ef24ad442e413d80321874078803f027a49643cd413d8c060064078821f01b206e401380730c3a04f47ff81b70b4e07040398d450c4104f60dd81b901b2009c2d8813d036e12d42d887af0d82184c2ce47af8b62188209ec0731af2188200cc07300da187474c8019032e394c09e87af0a1e3ae23d7c60300da01cc0378e2d03c604540b687790f361dfc4198d2f01b2009c07c821f037206ec71e81b70b62160438186151d7613542ea413d80da01cc0378e2d0c3a3a6400c81971ca6078c08a816d0ef21e6c3be87bb22621ddc09e8eb901f239fc10f81b903821ebc7004e7f8c0a3a923d7c06d00e601bc71681e3022a05b43be87bb0196006c05882d90f5e3a3473f47af80da01cc0378e2d03c604540b687770f5e01c47388305274d04f603680731ca604f475b8045009a380425f8eac9d6f1d64036807300de38b408a80711ce2018c70a8e01097e3ab425a8e8d1d6e39fc2188f8c9d1b032c00d80b105b201c4039806d1ce20bac74682ff01ee0cba70ac1c11c29398e065801b05da02c209ed1cb0eb201b4039806f1c5a394c08a80711ce204bc031801b005206e49ca8e171c0212fc25a8ead1d6e0134218813d011a1cec1b5824b0502398a7c6c08b04a21cd270bc0451c2b03ac04d4e0b8ee21e1200cc01900da01cc69789b58e56443a44dc1c125951ff6022855781d64b1200cc54d00da01cc69780190afe16d495f401980da01cc75c861d1d3201bc71681971ca61ff430284d50aa2155c07c811500e239c44ed87f9009a1bd44378255113e018c4e784530a0a204c00c47fd80e601b42a6861d025e037406c8ebb1d4a17e42bf89db0a5216a436e854b089e1fe637a87fd091d1876039806d0ff218744da889b1c16064c70b4e0b80de01b40cb81931c1638342aa94ba913726d430e889b0ff201cc038806f00da018c6948e991cd638a474b84df03e21554217869b0d5250ac743864f08f21fdc70a8ff31bf926d630e889b00e601b44da8e991d2e121474e49b5913618744da4f8b80e601b47288e57090a394a7b4c4851ce9390e70284851bfd38ae74584851d21386e15c8e4a9c2b021c17f80ed0ed518863108702936b064c4da4e0f80de01b471584851c5d26d60368e151c3518760398071136a187484281931f1518764da80731ed2383c30e86211c863e0e6e187029ed7009c00d857d02c5390e310861d00e6064c6ae87029c1f26d47078e4300e6065c0c98f7a9c8726d40398f9f031e4112707cf691c1e010c4da87f900e6018c10680f103ce390c34d86a900ee438c98c874b09c60c3444f883e9c87079c078807300c6064c721869b1f6a138c03b874b27ba20fc7d780871f593da6707848b136a01cc86f81931f613d961c1885a9ec74b0c03b4f618e9601da70fc2e10139386639586269c1f01cc44d89b521aa064c7d2488585fe22124dac489090e1fe426f889b00e601c40368063136a07c42aa8e0f275a) (q (ReplayFast.packedGroup 6 0xfc08a920905fe1d2c3a987bb065e188478782b3011a10d49f18f008c430454904874b0eea4c0c3a68759007e018c20b809b05ba06fc159902720420f147fc454788d20064243861d007e04f40cb811500c63c2c0748417056640a2234c2ef0032121c30e803f00c603c40f18469097a130431286210d52251c79d446985de0064243861d027a018c2a386210ffe11a435484bf1b664afa234c0630c42121c49286a908d23cea4a3c1c120392496078803f248e03744c380630c42045406c814110ba1534233846b050a52943548f3e8fff078c078803f022a180c309892511361ffc0a082b91e7d249607884bf248e0504749454785de006424385470c391ffe07892468a8f078c078803f0a8e18944c392be8edf021c0468f268c4b01c40318f230d361aa40438e15212e41f43ab84e1060620fa2a3c071097e369495f44219d7604fa177c0190c3a00fc09e819705de108407885470c4a01dc244848700e2425408a80dd01b21d2c3ba87e302822174850854d08ce11ac25c85f9213e1ce62c084948c4b03c42438489007e018c31082b300ee38440318621091200fc08a874b0eea217423384b90572432c837808d27c518860f180f1022a482417f874b242a1dd48ec885d08de11ac98e45478566151a234c0f1007e11a22a3c1150c4203c424480dd01b201c47948f1d24921d2c3ba91d9028221749818f590a9a11bc7a885ff28e21c6c7ad446980ee070475c4417810e105a210c487091200fc08a807300e2018c82e903708423c4404380e9056640b420bc24b082e492423393b088431084159902c884301c481b803f00c6092c25c82b920be410404684352762482220bc24b010e03a4924874b0eea47649f1816d08d2030414642ef8afa121c24482ef057200ac00d846321850bbe2be8197056603cc01f80770e9647643ba811500e252b42448487212a415483982ff10ba092c237828c827b006430e806f00da04f4714811505de3a7424284d31d2e10840f885550c4a3a1c20b806d027a18740378e29022a0bbc74e801909a6121474b842103e215543128e870a8e1ddc8e58e53295a01b40378e29022a01c473580d9019614e409f81b90afa091c20f857907463a541c189208c4b01b40378e2900e239ac17f80fb29421d82210ce53027a01b400c82ef1d3a01c4735806f1d3e185c39c89db0c4a24941d183d3084118964ed806d1d3e01bc71480711cd60e0c2108e948a8f394c09e806d00320bbc74e861d00de38a408a80711cd64c0c74a81411d3e185c39c89db0843220c4ef871b29863a8220bc04b055e397a177c06d027a34a47f98dfd1f120064036813d1d361364046861d082e3a5c026842f00de38a408a80711cd634a403182ef293e1aa47008e871c7203b40f48762882f01b409e8d2926350bbe043807100da39ac06d8063005220043ac87351f1a125c1258e7b0cae397c16b82d905d202740768e86850b0114043811503c63854075875b0eae1de439b883f050a05aa09ec13d01e603a400c8489090e0bbc85d90b5097e3ce2177c6a9027a03a400c848900e64eb46e38f4909861a9c381413d8c3a00fc03b874b0eea1d3400c84890c3a01c4037813d1ca60bbc7f09089022a4c0c86984170842185c0a090e68843187400c8489130e1d6401f84b709723d2404d81b9223a108438144178c3a0064244806f1fc2045403890890e9a472c3a5803f00c64394046843527c63e3483890ad295a14e42a3813f0372398c26442ef827a261c98d414183e215540b6413d8032121c03890830912435c3a987bb0e961ffc8ec80db00e601b4014869b0d5250ac85a84e10c9e0c0c19791fb0d060b649eb90a6803318740398071003204f475b8dc3210a0504a4a90df0d361aa487190b7060603cc90487530f760cc420682ef257d050675b8073027a0504312861f1f05050600c8eb700e6187401f813d00de3f7477790df01ea0454038908500c6050487081f109aa105c3b790b705fe48243a5883f0116022485483c520251dbe75b80190c3a01bc0398fdd022a00fc09e8eef21be03d40a090e103e2135420b80d90196107c12381b9295a14e43b7441780de01cc7ee8071210a018c1d190cf06160e0c44991e482833adc03980190c3a00fc09e806f1fba3bbc86f8071210a16ec75289db0282105c1e983830746249220bc073216e0834867841f128e105c91986fa8283006430e806f00e63adc7ee803f027a3bbc86f85bb1d4a276c07a811500e24214106806d064e0bfc904874b0e9a1d4c15f877523961eec13594ad260614e40a090fd06613bbe03780731fba036403184bf0d363d1425886a921c6021c07490dd00ee42dc18184dd0e961d343a9883f0eb21eec0f8833121c210349dc4ec783e205aa75bc19702790bbe06c80cb0b72490a09ec073027a411417782b9207d1ec60f78f4285df1874039806f027a3f1c08a8071206a411400c920905fe1d2c3d687752606413c17787b11e1a3ffc1e293a920711ec630e8019027a01cc82282ef037201c481a92090ea61eec17f80f30196006c92880b085df01cc0378fc7022a01c481a92090e961d348e5875901e600fc09f853905de416c3d8905308a2026c78682b320564f8c04684b520b11ec603984bf01363c32177c0730056006c27d848b08c6417209ec61d003201cc038806f01e2) (ReplayFast.packedGroup 6 0x13ec26444698032187409e82ef082e108414284d309f6065c038806d0aae26e47238e731bee39fc0468469057239a2234c06d00e2065c72381e3022a11a40b687610ef20c04733879b1cda087c0dd83c51c6911a6261806d00e2065c723898701ba03642a685551cee151c18083031cda39e438d84690bfd151e0f18987022a036c06c807100da018c2a391e5044a0dfc206840f1cda4adc2054557882e3ee420b8e850032187409e82ef082e108414284d3032e045403685571caa02343128ea509fe07c42aa876105fe386a312cf8f0031155e30e8019027a0bbc20b8421050a39fc4d0846f0032187409e82ef082e10841428e7f13a511ae10f8f5f0f3d0a160cb806d0056006c231857d0af20a142ab88571d7e395c23580f70c4911ae08a806d08d6189615c8e9088d7078c21a84d9011a037406c806d00c60bfc3ff846b0aaa20043128ec490af065c015801b08c615f42bc82850aae045406e80d900da018c25f8e031bea023426c84350572078c6fd80f705fe1ffc23585551002381c312c6250929155e038806d1cea12fc6fb4285803600ac2318539022a01c40368045050a155c7234285808a025c08a80dd01b201b403182851cae395426c84351a3a0ae472593db124a07c40f481ef1cb238cc72785ff128e1c1438d885724ca396a68ec2ff061a392c3518e5a928f01b40318f8d078a3922492c063050a011404b8087022a01b48f2846b07061d647c68e4f013639241e294a6850b0114043811503c603ac1428e14912b184c312c5810bf111a630a8702884311a421042858eb61d643bc846b02da031423382848843105c25c84b105de04f40cb806d0056006c21080871c0a37d473f9269113d108620b84b9096e12c4177813d032e006430e812f01b201b401384211cae392c6fa84d301f618940f881e91cb238cc2cc81dd036d1896022806d00e2391c17f806323ce0b8468e4421882e12e425882ef027a065c30e811500320364038806d00c6009c0f184211c0a37dc6fd84d301f239fc17f87ff0a8e155410f8e070372529c310c599036d10860f182ef0c3a045400c807100da018c02281c101d6385c44d87591cfe11ac73a82ff1d21105e177813d032e187408a801900e201b40318469082e1884312894703c6225425a84211cde3a2c6ff82ff01ee070470b875908d5108625a81e3022a01b4031842f009a108406280b709c211ac3ac8e150d363822210c4b500da108468b8f888843078c038806d00c607040758285084239a418189249c031af46fec5750afd22560cb8621128e045430186131bfa10bc02681e300da12d444a80b709be226c703489580e201b403188951cd20a146fd489583c60454038806d01ee226c6fb88951c0d37f60f1807100da39bc7458eb305fe03dc2aa84df0ec1251e0368d1f1f11249634d8e788c4b006417784170c4211a409e81970c3a0454038806d00c6189449284d9086a251c7378e511d163a8c17f81e301ee52a24a3c11500e201b4031804d128e391c72793030eee1cd41258d1d856639124a3c04d022a01c40368063128e3a2473493030eee1cd412582b31cb9251e0f1804d022a04bc06e80d900e201b403180f7128e39b420783010ffe151c2a68555044a087473b8603038215fc2fc8df709824e2a4a3c0f703c60454036806305fe480c8f287370706092c1598e60924b01c403680631caa39cc7478ea703c603dc17f838323ca138434d8ec28c4b006417784170c4211a409e81970c3a0454038806d00c6189472a8e731d5e3a3c0f1842f009a03dc17f846b0f063e3474083c51d5a38fa3ffc1e301ee1d82312c019086a136409e82ef082e188423481970c3a01b431284cb0ffe1bfc38085b90b5616d4a5794a71c7a22ca3ffc07100da018c7378e51050a37fa312c4d9022a01c403686250ffe184c3d78d351a3e348c693889583e2155407b82ff0ec11ffe03684c1112a078c49287ff01ee349c700492580e201b495f8d2305fe349a44ac06d1a3e38023ffc4d90ec215342bf86d31c011896312807100da184c3d78d351a3e348c6938d1d03e2155407b82ff27bd1896038806d09824afc3698d1f1a46349c68e857f03c603dc17f854d27bd1886310808d00da130425a8d31257d1886046808700da345c7c48e02882f0064177841700da11a471582ff027a065c7c580f703c6187408a80630c423ac4217804d0c4a1ffc2a3846b043a3e3439a81b903823a0c1258e431cc639923ffc06d0116022444a8e831c821cb41e284288c4b105c17f80f700da103c754945b00da3ac4026842f03c6105c08a806308d61cd412594b488d71ddc23587628c430064177841700da11a471582ff027a065c7c580f703c6187408a8063090a134c73f8625081e3a8c310821f037638ec1e28e7d0116499a312c2ff01ee078c0368063044a1e6c2a38779011602249818e7d1c760f14751462183c6045403680630a8e022c0448e7d078a38ea210c1150ec220fc2a6876d0841151e3cd87970ef220fc235c46b02d911a615c813c882f01c40368f691cdd0bbe09e81970032121c1778469082e12fc6c18ff2882f11a430e803f027a065c03884171e060acc074901f05724eec8184417827a0ae423482ef027a065c00c861d0a8e105c07480f31e0d105e25881970c4200fc08a80631e0e105c15990228c43))) (q (ReplayFast.packedGroup 6 0x22226b1c0951ce600e26a7c3d312262e6451e8b7516b22ebc5c18039286e086491885c5015a40040df8f12930f261c69dc72b0b561c0c16581b51a76128425280950a1e189c6a78d538196029c7494d4f841a0f140ce80951d1a018c036806f00e201cc7b58e8b29663afc09c8d631ab2353c6a98d5d1a3235840f9830b09be155407a84871c2d39ee0fb80e49c1b0d0c4e24d3b8b5612842528095036a0b2c7398e8d007214440538627099a042c03082f8930f0b2c0da89871c1a128425280951a7627fc73d4d3b859606d44c38e0d0b5612842528095099a27fc7468d3b0071261e7068ea9130d3ade1da83a29d63006447c4ea9859606d475b84a1094a02547548e8b1cf53aa675b8ec509f6067425080950e5a144c74694b31d523ac2762c2cb036a3adc25084a5012a39cc73dce8d1cf600e2761c01911613afe09c854322ce070a75bc5ab099a12842528eb69c27384c2a14eb98032258275bc09508c6006c030833d1d193ace10c81c29d63253433889569d5f306c756c671183d3aa609c892c98bf19c462f4ea78ce228e2496c2190c1e24b40e14ea5827208646a84ea3827208647ba4e9b823e058a74ac1f7048d261e706859b0b561284252809505b206d41e383c505961c0c35e8721130e3a34749c0391a83350473dc10f04f60be26a0c4cd1a77018419ec33d05f1261e35e801b00de01c40398163075a15d44c384b11ce63a4c73d807300e201b40318d3b1a8204e400c8e949a83358c6ac8d5b1aa6357468c81f300920c2c26f80e923cd34ee038806f1a8234e469d8d3d02720e0c4564987930e133274ac07100de01b443088ad1a56348c1c18d1a9d27265c4638a0d135e04e42e28d629c1b16ac25084a5097212d405680a71c1a02544ff8e8c9d2332743388ca09d1b0b240d980e49c1b38347464e839d061c0a747cb730ce22dd2746c095036a0b2c01c8e8b932e39ee338898e9c1b0bac1768e7b036a3832742d1950a7d38360b18e0d1d093a26439878e9c1b0f1404a872d0e4a3832743c13904323df47bf8f5d1ee63ddc26a806706024a42706c2d9059206cc07282471c1a19c47434e0d80e601b4031894d117a27dc4f7813904324d847bb8e0d1ef618247b981f307b603cc90d4e8792ae279c463813904323dbc3228f789d0b1c0c1e28e838d7a1c8473fd2930d5939f600c897b0ce225c273dc1b51cf52d2e36c86df169539ee04a8e73059600e273ccba30ce22eb273bcb591ceb19c45ab4e73921619c44894e6f81ea51b2736c4dd28c139a610393009ccf09f495d4e6583d6475a177c0eb05dd398e07a947a9103135c4404dfb8dba37ea68ec08f1a39387e0238e1e9cc307b4a2e4e5f8b5650d272ec6d32881396e077809a9caf07f49f24e5582324eaa729c51f271d394607792e890eb03e443a486d81ee21b2435c4d910d5219e184886690c701ac4314861807a218271ac5ad1c6938862d48e20937313444dc48b9840622e2727c2030c411876080861c9c2b011470a4e318b7238c2725c72d140939262d8941c9c8f0c8414c4e4587b245fa721c20924b539062d693568c3707f430d485f80ce217a428c0e910a138fe1ad83c89c7b0544a1d4e3b84064c1271cc64f0e6538d60d785a09c6706bc717c59f0d9e0f3a715c4f7063a0392714c4f30ac64a6a713d15906e126c604689b121f2270a712c6c90791388e11e943c9c4306bc4ed4e1b86c20e9270bc07b000600449e34e118dda4b7a707c6cf075138261ad83ca8e674c2c3994e0789ee082438d85fc9c0b0944a274e038e4e1c826ffc05d02c537ee28c855c9bef1bc423f42e9879e0ba489f4df596ce314409c8a6c9a13342454e8cc7194e33cc5cf8df1827248c268ec06d01fa44a24efc24b06160a2a4edc5290b3d105e36c841693a710ec88b49c58e5a1ab24dcc4310929268612f914c917313bc2cc85fc913f18f42538668913716cc4fe4885807e4ed23a4c2cf05e11c5611a8729084d189692081a48c3b0bac2abc05b01610a1631594be827b193ca37401980de01b4142813d0032155c30e81971c451876243889b0912187495f848900de189230ec06f0c3a18960cb8fc88c3b01bc0cb84bd1f89155e312806f050a04f400c861d00e21d2401f84870912226c38a8557257e3f4477882b91c2a3a347ec4557913601bc03880630dfe16aca578557097a12cc7e68eed1f7e3fac15c808709b222147ea45578b6a52b42ab47158e2a130c26085568e2b121c44d92bf090e226c078848900de037406c807100c6155c7e884b905721c0c7fa8fd9011a136421a82ff24121d2c3f1883f092a07940f385811fca3fdc38a85fc8e931874142806f00da227c6f881c1008a346c1068625025e38543ab8781124a22e471789a10dfe16aca578748934301b40378d1b257d24962dc81dc913f01b4142806f00e2389468d8625027a006449285571c5e130c2698e7f0572276c71382ff0e06227c07c820d00c61c9493389df138a251e0f28882924b01b40378d1b1fe51d26710811703c20682312c285003218943a484870f5e226e03789871ad9215e17f91de8e931894037806d050a346c3d7462580320a147dc855780de383c24384891fd9151e2da854a88d31b0435e85748843146c29e44178e921c22177c04511350a1620b94cf0c3a006409e82ef0842105c1428469012e) (q (ReplayFast.packedGroup 6 0x2d645cc8ba10a3608643e18f73099a1bfc3569293080a4fd27b9c4fb0c1e2da441c845527193c9628982b5022118b64c384af00463a1c01a8163087a11240158f3b059244ec04a849105f2025c25a80a70976039479e862d041a50dc0fc83cb28e63d741a786c90aea1f0c4ca86711c4e3ec464e4e278ce23ebc64a93eb1e4926567c28fb514662a6466d8cff132a330a519ce271ef91f0e7bc8f7b14662d4c9f58b508c5b12444c3913b1e7612bc0158449089610f401a802302c63a1c17c84b50976025416480a701ca3cf40ef82c11f160f4c1e0840507fe4bb45188fa50c5a19c47b98c9d19f22a545f5813922de1f0c4248f1119e53dce7b98c95195a2f4c2e08e45220e464453d4f73a1f63dca316c62d06a219c45dd4fa59f0a3e946508a9919ea336c67f8d0117da04e428d86d906a245bc3de87410c5633ea7d2cfa519662f5464b8a7d22f217043ec8fc1a20e39127d2c9d71f4a3efe5478aa91f7229327d2d0fb1ee128c67d28e751e7e3ea451a8a3f148228b45188fb98a3644048b094309f5308643388b8b174a4a4c5cf85c10cf2418a7d2cb8f147a2d645cc8ba1175e170410c902f0c8a415a7c5c3cb28e63d74105834f02ca3e947d4862d0ce23e2c4e0cc9d19ae33e454a89c119ed3e2e7518a7b192a32b47c58bd29d4705940c58ea28c5b3e3c7578fab14b2298c5328a5d0a361b64316915f28613eae09c8671177641846224fa99f0a3ea46508a9919b633fc68089c1827227027d4cfa919662f5464b8f8b14f93ea60b289d703163ea27c2cc1f189a298461e8c43186e04e42e08f850c8a3eaa7d2cfb71cea19c47d24fb7971e28f45ac8b99168e3e2c5d74f3d8e56386438194371e793ed66598bd507b23afa7d8ccd7152a33dc65f89958a3626527d7c6711c4e2a2c9f58a829c4f04e471381c89efb2a3c9f58a869ef728dc7c48b5494673e2451a93eb14653de65c78b9927d62e0a7b9cd631d4a1b5c7b88a8b154229242e091b29ee304e410c8f7f1ef63de47b98f711efa1354035848505fe3eb607d919e9d4b1b442ba8ea5141a146c5454fa1843217048254ea39d462a845518fa114913ea67518aa91f4229327d2cba517462d147d0c3d928013a1e19f8e868fbb1f7420c4e87930e3a1c7004f9f8a3226527cdc6d926f13e6628d813923113e5e36c8fde9f2b1af495f4f918ce2306a7c7c67118753e368b188369823298461e8c43189a307c61b8c110272170422a8faa9f070acc0cd4e019ed612bc01a81b703fe10f4225844922763e0c2598e01257d3e2e2e0821907b241427c4c67117162e547ba8b7e9f070f1c26686ff0e021ab436892931eef1bb42bf4f7584324faa7b5c50f26253a1e4c384af006a06dc0fb81ff03be0f141e3819d0046058c22584491e76124416c8097096a12ec7aa8f5d1c323a1c74186fd0da21b5c7afc6711ebe3dbc6568c9d14f63dac64a4f6f9ede4cf4545936d15413dbe3c7878b10e6458c99086f919c93d7e61d8a5d188e306c7af8c349d0f3d7474186fd0da23d8c7438c9714fa32846598f6ba652209c9ba4e879ec61b5c7438f69951e4db45544e87a67a3a1c3c5933519b53d8e5308c3d189a307c61b8f5fa6ea209c99e4f5d8e4a3d6e3908f598d7a1c0a7aace830e4a1cac7a8cf551d1e19c45c58b57174a28e47a88b949eab2dd45c78a3d16b22e645d78f518a3608642e094429e7f19c45ca4f3b8592025439683431e5212bc0158035087a3cec79f82f91e9e12cc4e28f5107e24a4a7a8c72d06860acc2124f4fa6c61334361851325aa0f2a79fc3431e52025405384bb01ca4d8c1f78f3d8d860f2a79dc3c5036e07dc2144f298a1613c44e249878306261a793c31b288a4eda6a9c5191dd9063602e82f88307025425284a1015e16ac16481af05964e1c0ec859f0246060c36086c70d9e44546a9936307961c94a1b81fb00e2102c0c683a8930f261c4634f258ce23232791c67922153c7623786509e2318cc33c865e9e1f2a544ca8cf69e1b343c4ca8aa29e1733345418ccb02721b648db4f07a3261bd436e8b869e0704e48ce4f0188aa450a778c513276d3bbe19d82f89a9f2aac09c8eee932b04e477648c78b56167c29b86cf0d82145c4ca83cb0e06353c39588c69ddf334c68a8eed8dba46da463c2cb0592231a762c061099937c65308c2d1be2313275fcca114fa307c6588c9122f21b743eed3250fb9207e09c853f103e1f843e3917922de2ef270bcc4b1552334410c8139082651248ce48c78e5a1c942508095094a16ac6a983d3118e4f2c1ff8e930ce228346468cab195a327470b8bd2941b358c5068a9517d626bc67b4a0d9d5228345418e171491283609c92310a7e28345ee4ea9954237c46654d63988e343c67c8bf91ac62a8a749ce93194232cc6588c911c2e2f52749c9d71d262a6467f89af17d93a4e4ff8e93150e385c5264e93827248c429f8bdf141b207c3e3916e93ff2aa46f88cd093af34546008aab135f0d4409c9224918f0f4c00c88c70ce2260c4c7867113fe26946f894b2918f275c5068997118e37c44d7488b91161c2a745cb99147a2d645d68b471ac708649e44d4f8b56167c36087030d9e0f2c16582c90a6e265425084a5012a1cb439587251aa6353c04a84a50b56354c1e984a10ce2358c00d80e507fe2e545d28ba316fe2d1470bd2272682) (ReplayFast.packedGroup 6 0x25f249cc0191271408e1ec93c892f700644bd4f578b6a3d5a810c12f1d6506360da82cb0a5216d47468039014e1184266854b021e063280fc82926f9407628d9017815e404a7f7d38d0fb53f968d58baa9e9f1ae42c6499780563f924c3c531007118b64c3862d1d1e0b2405785b905823f147f789971e9e3e5c42490090db240643388c1b2036405c64e501b8db202bc2dc84910b821be44388879105220f49ba8609033a08340ec50198db202bc24885b91fd7146c7f55009a01219c46565009815e146c2dc8671202633e428782371c3121267ff88490ce232aa424c491109240063388d069fff19c46874f9785923d3c7f78eaf1f2e3ffc3388c949fff1b647d780af0ce230d466b8fff0df209ac438887b1de20be43df87e10d720c9c1b8900908313d3e7f783431e9e3ca401584ae9f2f19c46734eaf8ce233924cbc9870c5a0b247f785b9015e3f147478491200240446598cb1132e3d3c36c85b91d5e3e5c65090178a1e3864395820d0d5a0c9c3ee4f978b823e5c9ba9431033a1ae40ed81d9025e08341b891870f89404605785b90922146c8088f6b0a1e127c718844f0a7a118c40a805f22c6076c0ce9320a023146c2dc80af0922404480b86d91fd5405e0578d0120273bc437d50118a36124467f8d150b8250c44158829103220e4304853f201308340979394a0030b247f785b9015e3f147478c9719de33b436c8ff91ffe3ebc66d4fff8df221c477887bf0d720dba7fcc26b1fef0cfc17c4ff58dca0f643854ff1845203927f7c0af0b72025427884af005610f471885130d3e039438181a70d8607640fd83ca9f8b3d746a78f79078a3f147f6c23303b13fae37c8871102e20a429f9321025e06740ed46af8d5e1bd27f2c0dd095d3bc62dc887110f2205c41e93509d7f04340ec4e8f858212447478fab1d7e19c47788ba510922e7a75fcfab17423bc47f284911d7e3ebe287872b1ef93afe5d785b917323afc7a88faf089e20a40978839269d3d3e05785b9012a0d0c7068f290962144c7a781a701c93f96057849109e23dac75f845516d13bc673980951fca16e43928d4f1ef23bc47f4c7650d593f9673985b909e212bc21e8e311de33d747bc8ef09f573eac5c74fe18c661b6ca5f4fb586a249ac8b7488b87a60f64a398bfe90a70f6c8f348498dc219e4788885310920f4c44548538a3618cc3708f11109e214c425882d069e3ed49904fd98a361be4438887b102e20a43f0853f264206ec2094fd7874e3f560ff8125036d3f461ec8b469d0b1be443887bf102e3a127e7d40d0a7d3f3687c916523393f265548a61151e0f4c2008a4d06a21b7c88094011c2e21c42a688291caa4c827bfd22b0df5207e7bf851b103d3f1e3e0916e9eff04e4676906117cd385e70b86f910e221ec41487e122f23dfa7e2c4af00564eda7dac19d07953ec610c81c89f5f4dc47a84f999f323d427d5c67117153ea63388ba49f2b19e4a154f7f951e43e4543462d930e18b428584f113fe1bfc7bec33f0d593dee3388c469ed323ac4384f518a3650c2531cb8b174a2e8c5cf85c114c53c9628d8f9728613a1e09c8e869e4714f42ac84850c0d3c4e01c83691e1f14cc36849ff89e2127c28580e101a2037419f89fe9d7f2e3c5cc8baf1d53146ca1891650a7939de2e091a89cb319c45b34d4fa5ea1c947ac49ff9e760b2c89d809509221ab437e87250e56091c78984cd015a27fc01c4d0987a6220a531c679082d28ee5c78a3d16b22e645d78b690b820864481c9031cb127fe1b4809705960b243208f5107960f4c205817f147627fc3388f0f1a1204bc7548cab1e4632b252fca6314ca3c8c52f49ff9d7e353c4ff8cdb19fe3c946614a3b9d1e39dc51d8f6882ff14cc0bf938294773e2451f8a411e4628ea7b4cb8f147a2e645d08baf16d2170410c845520ad3d460ce91030da21b5c7a88f5f1ed232846598cb11f36325a7b4cf69267a1e3c3c5887322c64c84676919319dd3aa67868ea919ee335c65f8f258b9e220a754cea92462220c2e08cb69e1b339c666851b1e19353e677851b1a9d37c66f88c3c9e1f3c3c6558c9d192a3e946564f0f82ea04b428b85331e163c3478785c511063aa24ffc9ff1106170493c4f1389720be4753c06108c518b619f862c9d473df467f4e87843245bc9cc84188c5b261c2578e87087a112c224802b2276025431682ed13823a8c752cf6b0afd3a8e7098513099a1bfc38086ad25261bb436883c10e41384e16480e5286e07e4a6583ca93830bb47b584af004609ac01a8163087a00ac79d82c9012a3c940728f7b099a3de47538e131f5219c44e08671095e00d401181631d4629ec64a8cad043217047899001037e3dfa751c671012a0b24257802b01ca112c224913b1d460f4c1e083ff25da3e547524ea3879651cc105834f1d453ea67c78eaf1f520f4c1ff8fab14b2298c7d28a649f5351cc7d58f738ce22972709cf7918223dcc6508a9919ea31cc09c84551c253dce7bc8f7307a60ffc7c28cb319623e9464b4f8593ae3e145478aa91f4b17044414f85843204e487e8f7f1efb17046764f7387961b0c95f4ea7812a0b24257802b01ca3dec7b5843d1e7612447538f729ef71bfc25986ad2526101439086c907953a9e79d8095059212bc01580e51ed63de473a8f3f1f523a9a7bcc4051eb93dce5ba8b8f147a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d8c51982191f7d28c625b819f1ef2060c485849114760f4c1ff8a311d1528ee7bc890b09220f241e683611ef63edc518cf3f0ce22e2c5d18ba51f722d120cfc183096e242c89d849114620f341e783d3069e1b0c1b083690e06269438987250816033c0718335063e091c25782f105ea10f41358dff012e0acc15a819f1d2228ec3388cad194e3e546284a3b992e29f460f8cb318aa170410c90491d3d067e51d819f14be19c466b8cf719e6146c7f04a5f99b6275c67f8cf519f6146c36c8284833f298c3388d6314be30447b78f7f01122a84672819f1ee1304636c86e11a0d297e52f8f991869298e7c28c10947728ec79f867114c528c60c184b7121644ec0db803506d212bc1e480e31a9e102c0bf857e93ff27fc3388c9c93ff3e443388c9514f63dd464649958ce233da485c72d06860bd479484bb0e0612bc3618035079e18b61e4859b840206da25bc095030612842d58e2f036612dc316890b132a006c06d8e9b0b360f24205911d00de01b41db819a8b3716ac717807300de166c4e0c6c91bf9269625a92e305e9265604a8183094216ac71781b3036a129440f498f86a248aa485c50f0e56386438186c30d7a0f24463806f00e2036c20581970751231e3b282c106461ab2450c7650072212605682f4903f1d9417882f5015a09cc01c462d8b5612849b183430d860bd41e484b507da1a5c70644b78b5612840c180951ef21c947ae84030e061b0435e82c100de01cc2ba897b0ce2242c4c788bd13de3e7c4d242c18eca4e840724183830612dc05785b90c5a0b047478fc511423e5c42490092032207a450c9c3202226620c1c183096d207e3388990896f12dc28788a1096e207c4cb85b113fe3cf40539312914312dc40f89970b620b2470c89ff03ee511a40fcd3b118d1f0e09c9372896f228425b87c309ca12bc22484b5132e44ec04a8513067e0be44e08e131d491f0e45084b709ca12bc01a81b7096a380225bce53114244ec31684b713fe1f0c25780a7241d12de0598011017a022404384bb096e3bec77e8eff1df21214281880d2402485423a85551dce02cc0018089010e062403c8df28f87394c6a088a1132e0b243168089010e025424889ff067e12bc0728449089610f47bc84cd05da39fc37e87c307a60f040fd83ff0da228c436b8f5f13b2232440f89988f8712bc01a802302c6265c04a82c901ca3de421e84911f160f2c1a79473095e00d40118163087a11244cb913b010e0254248820d1c261f0c4ca86711c4e2742729c8a11ca61bfc7418035095e3a362788f7c9d07394c25d88a1036e380619f80e11c01394e4508d41078a0f1c3168089010e12444ff8f5d095e1124225843d099a0bac7aa8e830dfa1b4436b8f5f13b2270c50788c91f3226626a0c8a11e7522960668e529143231c0da85ab09421294165862d012a228401c8e8d015a3502450c8a10ce2229281fc6ed0da13fe6438882921f139f673e88370b6a265c82982cb015e32e404a90ff1f43054c2a54f699ed21be265cc095087a152401c81ab03b5222e8d286fa906f16d436987030e560b2c04a8e7d132e414c87f85b51cfa0b2465c8f3b0da61c0c3929053106e15e44cb888b006a0da425783cb01c2102c7c4c1472529222e248867111160b2c16485b50da6025401c844b087a127c2a5812f031e06140c8819320aa082c1ff83c10da21b5c7c486f910e21efc414837106a22f945f590f917b93e267ff8cf7154233947d08c44911728e47c48b56906f39f482985b50da61c0c3928f3b19720b2c4cb8095092240fc41b888b031e061c2a5843d00720da4096488b8b6a0b241658f3b0da61c0c39290530af2265c04a849111163fe482b84af007203841b48147079604b40ba840aa0af0b242da86d3012a1244225843d093e152c09781850322415410583ff07a60f0436886d70df221c443d87bf10521f841b8835117da43e48bc8a86a0ab03943b280a70a260442829c5b5004611840569051895e142c266504181c2102a7fccc4d187a1b6437a8871105215e47fc488b986e33bc36c86f710f61f8482083d307b251cc5f348379552312c6768d1519fe086444585c10c1220e441b8829220e50c4827c6b10e19410661b8cdb22f22a3a81fcb59175e2eb45cc8a3d171e1b6481ac5c1043240b69b7860899730b2c73e8997012a40d487f8cb89ff330dc87c8c2c997340b473e83c5078e16d4369870305961cac65c8f7b83ee091c729c1b701a200d42574cb98b6a1b4c381872b1eba32e42488671033a15e47bd8cd719ee32fc7298cf89ef73dec5418a8b15462a8436e93789ef73fe47bd82191f361b6437c887110f220a441e937520731824817c5c5196d3e6e66693eb19cd3dee7bd8f9b18693fe66728d0f188a4dd42e08fdf84324fa265cc5b50da61c0c3958f5d206a06744cb8095092232e42a5812f023e00e42bc844b0da21b5c6619039207e3acc10c878f264a410265cc19d092212e42bc8cb9198733fc6618cdb1a02394e36e8fdf1ca532e681c903f0432410465c93eb1f36334a65cccef19723fe42e2902f0566412a820cced1a2a4dd42e093e8a07f2a3c5558f9b155140e66258c371f36313281ac01f004640c60db80e1095d40b673e8f3a9cb339645b4502b8b6a11849ae4e7d8a5216d42cf84a1094a025473e818ca05300644c150278032) (q (ReplayFast.packedGroup 6 0x1a4416b84b707a63de470b8cdb1fb22a626f9c725092213c497a8d41253a1b5c1938df29a9f275c48590571f161c947b98eff132e12446a784af114a00dc21e869105ae423c2bf86ed0e42389409c8fc915313de636d86dd199d37ce1e98e171be62a627aec997012a12446718d0b1a0a389c36d8a9f0b723fac7ae8f791a9e029420180e4a0af275c7b9906e9f17275c7c5850f12161c942d88f731e4f386479385b11a9d3e667138a5c9f173e2c4eb890b1ee63e647bb92f49f33265c2578037087a229434882d7211e19c482b8f98a11f1c9488985b9096e1b0c7bc93cb0a263fe2452c4af006e1c944cb8095253a1c7420184050d921af416b80e5222622941e7506f8e4a0fc439184b709e21a4483384ae9ff316e48d64f8b92163be47b9c9d7132e025483790991ef2353c3b24f639ff21bd2485cf8b1ec6423c39589d70a1e42b485b872b0a1e42d47c2851b0e563dcc395850f0b6238641068f271a820c9c8c9887110f6205c3f0853d083208dc48550b793ae3e2c7b1908f0e56143c85690b70a1e1cac85d90a5155142ee24886d90b62067c0578feaa16f1cac85ad0a5151d42b655590a5846e50f2847cf6313ae425c24890a5211e42a472986751e4a2cea854c675163942966718d0d1a163c9467a507d88aa14f2837c5b9033d3dce2878e2320dd3d8e4eb907d0a1e3e2c85490ad0e5616c470c8f2701c635048528f731ec542c63388aa09ee70c9c106919310f61f8420c823720de3dca852d0b1047a42947ff50b18ce22a8a856d0a91df13c9e4cb8095095e4c4c01180ff28be515405886c3079e0f2c1158f26a15341f439589d70a1e3df42789313015e067a0c1c183033e02bc71882f7214f10f475350a5a14a146c04a84910ce62ce45738a2b0c661b6c71286f9025e21c4414886526420db40ce915b03ae0f4c10690fca14b19cc59050a18cf21b84384509f86a252fa83ed09713ae124483e909f1ec63c943388f0ca13f19c484dc673163542660cf8183285d425e0cf818320ff0cfca175067806e0b5a7c5d06720fe3e2c77f50958432384a849cd0d211f19d459e507f8372067a837c72d012a16c4287906f26c6386407180e11e521b0c20f915b079206dc01982d6a0cf419c0dc819f1ec541f633890758ce62cca0bfc17f20e141ce07f80b0a0cf389c833507186c20f3c51981b6a0df12bc01185b11ed64d4c05848c7836e231a833c1b9033e3be2463c8c70799418ea0785429eab17143844e8388de3d524ebce8313ae3f4282fc1b3080a167c36387209eab3d5437c4fbf906a21ba7aac877108a1942741c5ab1d061c947ca89d71eaa3f1c2d587251f7d41763158fb58dd23ed27e2c6711f89416e1a886e90e8141663928f590e39415e7138f5ea03319d455d4f1d8c6619e478e501187a64682804cc1b0cea2b5a741c9d71d063f467e890090cea32a2804c6731fa32c04791c6711609209641e8825103a1b8c28c85c51e453f3e28c8fcf22dd3e5e7cb8fb78ce23f427cbcf99153d3a0e74189d71f0a3a0c4eb8f629d073d542d584a113ae3e5c7db8e830e563e547e3ca270cea2a7a741c5ab1f8e3a0c7e84fed84e2263e4c791009fa319d45134fc79a1a2a7c67a86d9035e390437c859f199221bc36785c5220e0f2c1e991a89f8b19cc56f4fb79f2e3d544eb8fb69f7f3e547dcc6711f313ede25086710b563e64741c1af1c66167c36783cb06360b5c0148f91286e3a0c0eb4f998ce6288a7cbc9d71dfe275c77c4f95835e3a327c8c0a51fd93d564eb8f0b1eaa3e2e7138f859a163dee33a8b3a9eeb268479d4f71869227127aac9d71eaa3d8a7b7c50f0c4d3d8e3388f5f8ce62cc27aac9d71e7b389c7854f3b8766386a786c67316453c2e77c8eff957619d45d04efd841a106277dc34b25013be63388ee78ce62ae2752c4fb0cee1ab2749c35106dd38ce2d68e329d1f1124a284e8d8b3e3a2e36087029d0b19c43398b009d0704bc7124e7f99ea394e33a8b269c5f1f1c3f08219082a10641a783270c820dba713c1391c4b50447424e1387b23f1a20ac7930fc208641e783c9033a0f4c9948415012e0c9c17a4e01867e190613582f08897112c3204df3827237cc2088bed1f461f6a6f9c1392822358a6f8c72b0b4e1c0a6b1c2190fb9350627284f10d5934ee29b81b50b3d330e364913c94c71004377872094bf46542a04a318b8a462a4ffcfd1175d275e2d581831c66067a485ca5d08aa294a0cfc183033e12eca0348c7836e4b6225bce250e41067e0c184b7132e02540cf850f0e5638643818a5f0d860f2474688c6833f060c25b890b227612440cf80e11ef212bc2248a3313ae28c44ff8a6304020814a6583ce94c70f241e686c903fe15d251dcbcf07b2326a518cc971962328460f8cb317aa28362e083d91105275e0c1819f096e0384257843d14761124485913b092228c450689d694bf07dc0fd83cc947712d4a034a0d9ef228cc266809714760f4c1008205079e1b242ba8671141a146c28c8cb694770f241e686c9033a07fc2ba86711ede3c3435886e31e15275e0c18a33096e275a519c36107fe0f224ebc0e1095e11247bc890b227612444eb83d3040208141e786c90aea37c474986b10a36385c66d49d79ef2242c4eb80e1095e10f4224913b09220f241e6834f0d861b240ce81ff134a15d42668cc3012e) (ReplayFast.packedGroup 6 0x60c0c690530b6a265c4f780af20a6265c04a90ff059609cc17b429782fe060c0c68296887317048c64297a1263e146f884911cfe1b6414b867515c62c742e086f910de21cc8838f271c8a0d8456742978db2338c62182970b820d8437c8bf51f8221ba14bc6d91eba338a138c54b04323f248118b46838f265c04a859b059643fa0c6c1830afa060c2d486d3294605fc0c18df10a5216a4710859f12f612842528d3b012a19040e38461097200e40c68eff0492113c2d485290b3e067424882711f0a353c7e386d904321be4438887b0f1a1f84994841905ca239c429418d83661d940c682f484e3313468a8d0d1556283c5058c8704321bec438887710f221ec3c6883d0fc23acc99486090c1e45e420c8131026a03bc0f984d506021d8c2bc873519a618bc29084670871071e0c1817f1c4216a469d85290b3e025425284a11f4219046f8897b0a96133402b80390af206440c78193030a11ec0e38baf16b228f45b48b830432171448141c78a5216a42a584cd025e37c40ce8cfb1be206cc0ce85290da6071c3b2818d20aa0bc414b86f304b9071e04b8271103e071c3c7887323263dea67dcc4d1556321c10c892d292a3932320c5290b5225ec25084a5012a340467f8cf50db21bdc43887bf19f6152c097864099f71b6437b8871108612842528095089e12e467d862b0c8e19d41358e79164d19065cc81b31d120dcc3b2818d0c813e860bf81830a5216a42cf897b094206cc04a851301ca3e843489058a03719d45714271953e289c1388aa89f43060c29485a90962152c0bf859f12f6025425081b30a2603942528d3b0da615e40ab81910326061401c82d1134a0a5c379928b2372341619b82be852f0a5c1fe83a2903f310c6858a9f103e3412744ccff173233d41388b269cf3063417b4e738b8240ba160c3d9244d05fe0c1857d02fe39e40c18f57058120de39292da8583060c1608997012a3a2473990531f4220dc87f4fa19d1239cc05781830582414c2da899713df3e844f78e309f43060c2da84b11f4139ce3388e729fd72fa461c83d919e13f662e08e449d1319c4160817f030639cc73e859b132a37c42da854b025e3f246878cf7188a2a8484a8bf6998b173c2e08cc49ce73d7c0bfc1830da616d4a5181831be20b040bf8033006e12bc07180e11d120b2c83f88c6997326841e4417f83060b042da8997012a3a2482990ff02fe02bc65c8fa082ff060c1608e8902fe15f473e86710b6a02544cb905321fe37c45d28a39132a2d5c5ca854b043239cc7e4c36120e2047c1e74fa98b6a02ac23084cc9f370f3c1e5831b05ad3a2677c817f830605fc6f8c6d313ef16d49b142718db209c47b4417f8ce205fa4f7ccb9106f0b2c83f459b8d9e14b441b859b079d05fe0c1857d0b6a1b4ca51818302fe27bc52e8df11f8927be160817f030627bc4fb8df19cfa41fa4fbc2c102fe27bc0c185b5132e124483a8df108c212e465c836713ee3c326f8c5b509223c347d086cf13ef464c4398f27213527be2488a9515462a2c2e0919310de21cc8838f271c8a0d8452448a986c239720bfc67102fd20de367852b0a5a40c41e8417f858206e489d81830da612442da88a90e061cac3928837134a05fc4ca89ef232621c443d8829129a38bc28b9431186927be36c8cd7234620a44a685170a4e161c4e7c5cf197d265625c9406929b1efc3c685b5099a152c04b812f06e2071c1a7819d079d23d636683c882ff06e467c8c47043238bc7cd887b220205fc5fc48a9830616d436994a3030615f483a86d90ce63f1458d903516450b060c186d30b524d8c160481f9d663a248d542c18ce20b0440f8f5e914318cc741481f8582060c40f88a1030638847dc48a19f8a14a42d4859f033a1b4c338867311ba528c59988530afa2c8a429c2190db21be4438887910f61e3441e87e11d664ca4304860f22f204d426a85cb01de214a40fcef905830b0425084a5030616a43698df10a52167c0d9819d1a76388473e881f0ce2311240fc99521620254338821913de1d9445082f506ce025c1e4932907a61e448c142c1894212940c185a90a52167c0d98d3b1c4239f416088a90ce2207a45ec36107fa0f2240fc095129a207a454c5a90da612842528df10a52167c0d98d3b1c42025447a88a90ce2025445e881e91eb19c404a89cf103d22a62d486d30e061c94294859f036634ec717887b0ce2464c4fb881e858312842528095058223d440f42c18942129404a82c11152207a160c6d31be23cfc25085a90da61c0c392809504323ea416086711ce7408c5a242c186c20f241fe8e7305813e2e2bc8cca9ef30864a164f738b5214a4030805d0a953d769928f278b8220ac4449375114b46a40ce9358830722940c18ca9212e19d45824e858a3e2bea0c1c183114a3dcc74247438e861bda0c1c6710305385e33b819f864e1ab20c1c19f0a1e229433981831601067e338819e9be745248c949d786c20f420cfc9d7114a32546568cab193a19cc580901b033d242e1938efc914b242c39289d71ee6229428785b11e4d22964858f731f16415c4528d4fa43e2b8a452c9d712163e2c7b98eff1eba3dec4eb890b20ae3e2c3928a631ee63bfc89d8d4f0e0216e445286ed0e424bd41e984af0892514c2ba834f02ca3894a008139149922963928a63092237cc25788a5006e))) (q (ReplayFast.packedGroup 6 0x152a589d0b51eba19c45899030a36b08d47444b139626170436c86f9114a146c2bc8f229627170436c8675162646ce28f91ad914a1be28d2c51b114b21c44378829220e22942c451a181f2467a8a7c671203142d685a914f04ce465a8c8c5b726c5462e1d991678e5a488285ad14f216a465c7c8c1af1c8216b41e58f9b0bda17a41fe80291f224f2a8a7d031232e3d740d783cb07a619d43388b13218f171444150b5a0621c1485a903f232d42d685a90b1232d42d68188705218e283c8cb503f835e42d47204a0f835e16b44888a0f03061682818d03f0da6457c8494267a06206bc89f8f9b079e268413350b1835e42c285ac5ed122142c61e586d30a523884876871921dd414e13a827d007116fe36c81af079644fc1e9837b025e1be4438886f102e441c29f85bf235140fe11c90929ebb2cec8d6484b86a21b944254267835e0f3c13383cb07de39042f4914f20a53a261df91c89c2316b40d782390d9e0d8487693690b464a842f690b5166b036c87549e78de242c2320c72d222516fe2dd851726d108e659a8e5323662cd42df8f5d035e069c3208e1113ce08e45978b1b159a2ae4596851b0c66427a4f3d1910b7d08e67ae81a701220fc4394867322be279c35e871f0d1e08e2708c3f10daa0d6c71f8e1104b2099c1bd812f1d12207443c86fa9d1314fc8ce85170a3640fc65b4641966a46d22dfd1b3166a46d42df8b2f0c822ae486e8b1b0a36462c5668e8922cd462e84f8633165919068d0835b159a440443888170c822c6c28d853f025e0ef41bb464186b606bc838913f234a2c3a2dfd1b3166a46d48b091b70c8219cc5d089e513d2338c2198bf51d12462a219c51b1c4a04cc09d86df22020d4484f887110f61efc40b88290fc216e4749842105c609b4219841908223bf439b821b04260f540ce92030b7e4602320c1af0b5a41c44458673174233245fa86dd22020d4443886411df946de3398c42a36b2c043398ca8a343100437791a0a3672cd48d6cb310ce6342a8d2c37b232b04bc8ce5187a40a140259ad18720e23c8c8b08b3b0cea46948ca851b0ce22cd4744862b213e2b3a7bfcacf06a2427c3218f7ea34b19c455d51a38fc61d5a59dc6750ce22cea8d0c3af1971427e36f909ea32f19d48cac671163946461f886ef076a32e28c5c88b035e459a8c3cf2322c219d433890dd15762cec58991670dba146456786f906a221c43df88650c863a4a8c1c4010dde0edc65c51678e4a1004377888b14c61c7c0d391658d1e17e286ec72522261b0c86e4f238cea3c8a86ec1af0b5a4374818913f079e0f2c7cd89a1080a099c7c89052a2c31b548afc72522253c36a06854084731a448aa823901c90a5e28f82970b11394e7868cf49c3719c47294cb986c232e470d51598dc6147c2e7922f0e1945360558924a1d716b40d784a521d63e12849c671212545260ce81d6a27b4ddc386512986d23e6a88ac62b10c943f69c98608a1e717048e150f19c8a45cc7494e2f8b8238ba877d3ed1f3543b62d681af26d2168c5079056a1d7053c05581daa1cb115421050e393de219286ec5ef0942168214bc2970ab5435e27785f8a1a716f43044fef8a323fba867c4450905432e06885fea1931b749934e1187e238fc16b80e3063a1ca470885f90e45431e1de8a00a18714c436850c1833a41d285fc19d1c1142ee2e086d9264a20ac4449075235206741e98e08a16f016c0ed4911879e24441e54c5d8dc231727aec3f11eb942d6205915a9dfb1be48d3887b025e1f8477e81d6920706744814e8982fa3a22858c3b7235d1f9e39887e708b942b62dd8720a1371bb473f4715877e1c5284cc6df236a108284bc1a10f0e1cea847d1490df141d628d93fea0e317ac720438986a21b7c1c4506f83b6063c0ec4a0f81a6283a82cc4e90942131282bc4ef0bfd00960488025203d41567c283c8a0a700a413482d101c9414628984c8a06b02940725031812200bc7cd4bfd8db21b7c36d8bfca05f181c7c6858a970f40bc5c985bd170d40be2e285c116f53f968c98fe4a03f0f2c1e680931f093f1e048809307993f06293903e9f4303442fc4f8586ce0da401c4f7b8122023c0ed4bb58df21b7c36e8bb49ebb0f341e580930d923d72661ccc31cfd3dd61f884269ed341442654f5d8e520fc48ad83cd1e770c7438f4e8986c210043778cb9075939fe39483f10e4139f62de901f21f139e62bc8cba847308e421449ef8a2e1ae44f74e2f8b8a3092700c3eb1e75353e2e78ebc99f713d42414a0f81be08248ad4a0b8b8a105a4f7d1970a952696135920c932f06742c6499587d64e5c3788f74929b04bc481c20d03ad222e1b084010795214e1b084010791207e3ed84188c831efc2cdc2e31d250a5e411882a84e31b6436f8c00838f222c1b9418d830615f40c6817f03061b4c2da8df1052e2eb45ac8b99174219d455d90530e0639f43928baf0b3628f40e3899504e1166e0bf907f15750a5e0c185b50da6528c0bf8183031a37c42da829720a6166c0e38641155233fc6258d15043239f44ca854b025e3f247098bfe8c83060c0c6829720a6166c0e38df102fe16d43208e7d132a152c7e4881f189a2aac6008e2f2445207e2da854b025e1b647008f688c83060c0c6829720a6166c0e3817f0b6a1b4c54c8d010db239f44d28995129a468a2cdc297015e) (q (ReplayFast.packedGroup 6 0x4f1a8c7c0892961014e029918e903f0b94173881ea6031c9c2d39300a63b09e417c531b8bce189a98cc57d17a94c2e347934ca60b0c5c9e943fb87f60fe40725303848a10a2980c5df0c4d4ba62e0917ea5bf023c04a84caa5bb024404a85a2a5b30e9c14e83ac9e1f453c78752d58d8e1b2409640258122024c06980d525b200920bbcf850072050c0d5853302ed4b2e0ca81dca58f1e0c3a652c5847a4c3286ecf8521b947262db81531ef543762db90ff239200e2662ccc521ba3372961c36121854aee2859432a56f00e40d5901ea56b14c4226417782ee04b294ec36120cd430e37890c2a503460c356522f8d1a48bc35652798d1a19aa93ac4fb21e949b62108adaa4d711f42fe8574a147024404983cea0d3428ca129068a44b0254912526982a208cc0ee52658bfa22e492dc209079549460d5814903b5493e27485fe9dcf06b47735243a5461682920c12f038d48be18883170cd5396e0248e5aa4570d6c1bb5225887a00e2910c5bb11051f5634287d70fa9487e08a816c8f831f041b74f7f8e1a45fc7bf494d819a253282bd0570b45483e1918696a41313cc23e49ad8dca26b28fdc5552961475e1ac943ea39712942625049a09239320d4c1a90b3d47260a591b3835604b40c381d687171b641c591928417069c1ff822902f2082a8d7c03f00f146b62af856504b93c3e3788f0ea323052401c435f88422c621aec35d06be00e28a7c363229d460e06780d10d2d456e5958b210b7a2c5a8a7c365007143b603494c6a097422c74f90bd1fc6216c82550dd8b8a32ea85dc30d01ea4732858c6f10a660d9436850978a3e173c8cd50938b76105a833c6f1235d414e05794209fe305441be4f91a70a15fa7bfc6e117f530fe61c85c1187d3d7e09081230da13cee1198ff09e4b16e42654efd8b5a1672776c6b10b0d3b9e29b859e9d0b147c2c64e5387da4b52710d1272626127c895454186da1502708c1af0b4517862f086d30c61343613582be96770a4c1d44b35819e419a58ec43b08fd2c4e286851527952b8e2d99380914b08f474445e18bc21b0c318c89b047117863188b3b0ce23c8c2f082390e56143c84986d90cea2c7428d86f9114a08dc2dd943c8c632cec86e8ae323062c4c33886310a3619d47bf8aba8c6318c45c74b13a3062cec571867116ea2c147f68bd495c708e439585b325f9283e829837493d70f6420849e5a40a14122f0c2390e5606bc2f080291f3517862d981af1f2a0f2c1e791510bba17849db49958dc6173c28f922f0e112536068860091c710140d383ca91bf100c348871e8cb71794391462f8b7616fe39385b326aa1c72288c51b1d09116633a8b1e8867100c79d83c884cf144428480e48473116472984590cb6342c11c86d30b6e099c671843306c22fd436f86f922be4d8c4378d0d1c22310a219c4590cb608e42198579199110ce22c865b0472099c6718d0b0dba16f428f8433235a3432219ce1b0471099e2db84590cb6342c29481af0b4642c40af8ba10c5e475c710423988b2196c68582391952343436c88e304ce2fd41b0843319c6146c8e5443386c23e42133c4590cb6342c11c8d0d19522cbc4f289e90866238c22c865b1a1608e468686d919522cbc4f581af0b5a39042dd85bf1742263c1a882e30df23bf446f8267188516fe1ad85be91c7116432d8d0b0472343436c8ca9199214642e288e306c225348d68ce2929b238c1b0865b08b232a466485190472343468581af0b5a0f2c1e99389129a3bb2471c4590cb6342c11c8d0d19522cbc4f289e917ea238c219cce321762e8421991b51885238e32d8459047234346548d0b0b5a43b436086cf0b7e4d8c50748df8d9e16b40d785a310de441c38683d3166a456a32dc8df0cb61b0c320465b8cb61b4c8c888de8cb7237c84b899511be425c13382391626116432d8459162608e446f909704ce46ca46fcb1308b23d7c8a7835b06c22b8c46f85790cb719cc77c8b01159a2ccc58d851b0cb5237e1b0835b0d9e3b9c2db867311be238c815815320623e12773cee70ce62c045668b33161e2c6c28c865b9e4a196c84f514fa29e15e48a78f5f162611648e4867316022ccc58d851b0db2472e2e091aca36719cc5808b3321762c6a8a7cf5f1626116484b8e210ce62ccc5878b1b21e61b648d950979ebe2c4c22c90970ce62c045998b0f1636146436c90f32359425e22c8f5f035e16b41e583d30ce62c045998b0f246225349c44f5f8472386e369915e962711647af4ae38d9e472c876445988b2386a318cbe71fda2c7222ccb130ce211648a78b3b0c5e16dc1b086c30c624d8c13886f9212619d44378b1d15c62b3c708d1071fb118c658986c322bd18be2db8361069e1b3c0d785a3216204bc8d386dd0dbe09c48388bde88b32c4c1b08f5d0ce208e413881b9229e384433a8b1d167a23a44738b05159e146c2e0909f0df218bc318887110de205c4149107084214fc83a91a908b204cc84b4e119626384436191978b5a4d8a708d14f16260d847ae8671047209c41a78e110df221c43df88171e460dbc8cb86450841425e0f59096a29f2c4c1ad914ea3bb08348a351cb8af23842858c5b70a9612e40ed4e219c4242c42f591caa3af099c85851cb8da614a40d790b121de1bc481f4b139626386a8e4cf91207d470e2e78b0ca16b173c452503188be) (ReplayFast.packedGroup 6 0x19407982fd018d0eae2078301075544e601b802f0052008482a4e019c0249227c4c52906c206d47c44ebd8b823af27f3d1430a324572781c2cf079a0f2436681291c9e19ba75dcfe71d763c0a856c2e101da44e2850c7b9065d424608f81230b3d412e2db854aa0530ebc9784ffd8a1e4be27f3c1c11e0538e62708e389fc703a403c4fdd83ca03e43b54fa389ce12027bad48728593c0e78481bb1ded3aee0df8ffc9d57010403c446d80d611b441f4e99823205b2738c11903453806926832c9a1b10d426c847694d7022c0448ef494d329d453585c114d12a6e008801723c528de339868293ef138c26b8606871b019c034838c93b70cec17849bf8ef21cdc290921e932712a498a495d8b4e177c2cf4957995a15f467c495389a2140a4a1c061050124de1ae8039028a0dda33cc6db0cf21c22495d3f90e1924866a0868b0cd1230e54a8a5b15361b6439683490cea28844908a37118609ac159920d084a0d441f58a46918719d451083490e92230a491c6771c1924861dc8279225d247e33a8a2092370d2439683bf0849230e3388a9891670d0c3968428915b018491247458e8a464a44ec2d3059208e2449c1f7012204348f6489181f6140a3d4c065237d1dce084806d04124a323b6c09306320392398c4d9086a11d2379c11703c2068a326c1251c9d18360f892bc8a9f1a2433545238b52276a239c3271a19095636992fa84270f4c8564167a28e441206ec7250e41018e758854f204e059c03180dd076e006448e40dd82ce409c2a7806312da4414437910720520b041df893880c725b4882886f220e006406e80d90bfe018c239898280c7018c4b680dd01b217fc03882131c0224da109d10510de441c039807100de171491390e121160f4c9be83a31255018e4b6910510de1b7406e80d90bfe01cc038806f00c6148c3068921112624dc48d841711063f8c870908b04260c3c27083dd0aa64df412a87a88c1b25b4882886f220e21c43df86dd00e201bc036835108e6257474991a704d604bc0cd820d0e621f72239c0710b8a11cc913452380e201bca454473a6f2422a238cfa3110d07d636486c7035e4cb49b44167a04e059c49c81f512da006423884730a4616f42a7452388e24dc2239d36f0a4511c64b681f508e2086400c8473116111c623881f48a471bb44c144718dae25b437c887b0fc2106443c883d0c1e03ec0318413060207cc26a86c70b7621c43c684710032467a239c6c70b764da2238d32b112107d64b681670dae1b1406e80d90df221c44378829220e19342a681f50dde17fc238895312ba428420b89570cee19a424890f90952250a238c37f0dae1be443d87e100e201bc036847108261044106832720960e5c8488eab10b63f9a238c07100de0f4c1db83a283eb25b436b86f910f220f4379918d0c9a153443788210f9221c43df80191d6224744bb889706a23a4c8d3847303ea084c75d8470842721ec3f08879107a086c30680fb083107d6109816907ae45f40fa4473822a148c2ad447180960064039807100da018c09f876d0ee61d4403c84710ab239c429093e288e311cc238947e91330a243294731864e0afa379c167127119360b389390c9a153c37686d70df221bc8838019123a39144c1464d80321bc44b34635835e0f2a2a8c4910cd1059e4fb81671e061bca21bc4fb1ee1059e0b390270dae25b437c8879107a182410683bf1ee9059e758896d204e27dc21b864d0a9e1b5c37c88710f7e16f42dd8167137e1bbc49586c711324da42d488c3132614fe09c916e82cf1b5c37786f910e215442aa85bd0e5216ec35e853f0e6200644b587bf0dde1b5c3639369113216a448f88b306a2059c8b781350c6922663948f588e6322749b988988a7f205c363919d0a7e04e44568731113a22469b48890915b1af449188ad0b5a1c0a398c13b0dae0d4431ac01900e601b403183bf26b23a64143807d10ca1d2c31a87308a7f047408a853e8c9b25b44fb864c9e0701c40379354886f27dc21b896d0c9b00649bb443793ee10dc2a7c01912cd10de3778eb112da409c36b85bd0b86153c49589bf06a24414a00886f0f920e3421b85192702264a21bc30b104200642ae82550e8210dc8fc454f92da16f481385bb1d621b5c2a786f910de1f24410855d1e060d441c6864d213d3c0e36b86ef0df221c440b89230e521bbc35e86c726d222b438185a91e06247a2a7c07300de153c1df8fdca7031ca435e9372a6fb193c20b537980de0e0c7f1521781e2087490b8078a6ef259c2e28982a6e716a4381511586760afa490c9210b8a24da4fbc9f722294dbe2e0896a93ef1af44fb536da28e46aa88ad027222a3ac28cbc5c1234944563788019123a1b5c37c88710f7e00641a8936d26de465c9b889610a3644544b85371803225aa8cbc6bd232d4dbe00c949722dd4db600c8976a6bb1bb4039806f0a5e4d724b6c01912d94d762f58574a6b301cc03890850aaa422a9abc07100de1b3436283a8a6ab0fac75b53538e4a51929a8d337059e23d2731c4d31cc53dd63948f7491bf1c9446f4f25815e3c92708c5ad1c21388e3978e229a3b082468e4e1f81da387a773c5ad1dcd4d3e39293548ed302343b451e580ce47928bec1e122f94c3e0f2930ea69b019ca5c534183c6487a99ac48b008601e2993ce63091244c442e8015000a)))) (q (q (ReplayFast.packedGroup 6 0x3b3a1ccd4a71d9e0e64a3c51db83f207dc8ed4399a8b237bc020837f01e601dc3a5877529e23b5c1cc8ec9243253b2a78c2050402476e8ed8ec8a96b52d476c54df841207f4a6f54e589c2138c26e8edd1dc6165476f429b853607eca728ecca9df51646f7429ba8b20a6c04494ed9d9607dca6fd4eb1d990a6e6f78ed9061e53ac76681f703fa3b2c77184e329da0104767829b29be03cc76a54ed83fa3b8c271830f00ce077c8ef80f328f15396a2c82091dc6138c1008ecb0112077c0708def01e253941819478a3b7476c76554eb9bde03c476c94e71daa21b43dc94a7242a53a69248ecea9cf0a8476b54df8112077ca6f9244a9cb47ec76e8089231e49142a6804329c74a6c76d51e3a3c63d8641f80071ec1098607a87a88053097c76982571d9e153401b802f005233ec76e85551dc613dc968871b0412098472b94cf022153861028180a9bf0104a6a54dd86020c3c76a8ee5021e13ac93b54db82d6078c0cb8ecca9b30edc76b54d782164a5aa47c4d10862125aa3cc2a31da951661528ed6a4e73b5415c8ed6852307bc033838324e6480c90887a500260a42939c00d001e523a89bc0fb05f60c7c18d8ed11da652c47679467226e52da867c2fb06260c547688ed904a20e0c755c2910ef651622b6c5631dc50e8617e94b6873b180c1124261820e37bc020810b1d9a043c77080e7019e078ca6b8ed104c21344269856d1dbe3b7414c847b06fe1534a3c807684c3039c0838def021e3b840858ecd29ae3b440f18041011603440678d391d563b74130829906fe01dc43f874b060e1dd476c816f073a0e842a690ce9d57042c76681071bde078c0458065021e3b8407380d1019a122499385551d561534771874b0eaa485441f881329a20c2476c8ee50e3649cc2ff426181ce041c6f7810f1dc2042c76694d71da20984131803701a234e42b784828adb34e426884d309aa3b7c76e8ee30ada11eaa6bc08b03c60c148e6887f1e860dfc26a84d71dae3b647718ee50837106c72142c385fa0b6c16154c58a9a1554a62525789aa495a9f5c2090e3619949f58600a9ab3b5c14e8ece85630ac476747f58fe61fd489891c502da004c14654d383ca0c0441f54d181160c1c90154cf89d61c6c30985fea22f110c88b53a5a4764e92a65c1891d915296a5d8ed501f6010403c874b0fda529477284f709e23b8c76f87310aaa53260c38ec8a98f04141c78def29760104a6054c583023b223b9c4df0ee63b8aa61d4870c9e1fd48e29470a98303d403c54bf856e3b5aa5ec0fb0a0d52ee24494b9832a37baa5bc2db065d11262778448a96b0e4c76b54b388f63b72a4bc08b296d165e0308d3903be079c0f281e303c23b8c76c8ec91d9613a4309856700de024409285ff0bf24e7438c8597073e0974a4b54b1a3ea52be07d830d091238e23b9c4d909a63b7c77080950ee552b62588edaa957022c0448ed3078a3b2a8facdef05630ac476b464d8e9601fa0f5c71b1cad030669c80c11db207ac0f78ecb1d92193411d91130e2222e2060c4ef016a030438d920f0cae199428191f51da552a6a4f8ec8a94b3b5418180fb091238e476894a5294f0a7476b54a59daa122426980fb1d9e010403c875510262242a50c2a71dad527e0c58ed6a87f1c6ca1f920ea92f48ec01c548b857a3b5aa43c64f085e138423c547f814607723b3c72501ca4c2c3b392f4a8f71bbc39284010e3e1a2465c4f679d763d9a2b7c5690ac21b422b6c56d0ade46e2a37d10117f151b63158654a8c713548f341a98b5a06a2a30c72523f1517e2dc84c4a51303d494489529337232c4cd8139122951760c58d28a8b7138c41f53fd81d24ff2a28c05702c5513e02f8162a7f34fe417b417382e604b2a24d2050a054c1602d9304a88f1d849a69445802a11d2a21c3cf04020f22a20c2cf05e950fe3668663079d50f619f943584d61d228c4c51b2312161a936c67508aa49b2a19c5fd24860392a15c67515a931763718c5ca84b45eca09540f806e118aa03c57d048d4ffea0190a304721b349ed53f9803a00bc9fc4f759eea39129fcc33f05014fd604a808f09914fc636593daa487035c06980950122490a96bc09301224b5a9f6c7bf1d254fae2ff85a70b454f9604980910802275a9efc80109294f6e04a80930cdd4f5e0de821e85e70cfc1795391812602449c8527f90c649fc7304ff184f23fc29e3c2eb062a0f3c10080e4a7774ee41659054a77300e40da901e8bbb12842ee859c86ab0d540988370a76b0bac02853b1864619aa91cd23910a14eb62448d96a757128c33453a9822a07c40b653a7908652ac35b8646a7331664891539781ea03cc6dc42538496094c1b753938c8e1adc1b75283a5061cc29c7c34918314e3618682ff1b794e263ac8e14a70b029c17c5381856634a29bed28300f94de6315905aa6ef1d6404d53738daa2e8c09c8aa0a6e303d499a536f84863a2293cc6bf24f14d6609c8a72a6ab06342ce532d8be64bd2950c7010d7e1b4c049801d0062023c04a92a10cde118c7b453058da6494a97dc6d30daa32bc09c8ba8998707f40fb8cc2a5e3028c17c45958ac611ea224c4490b2a12ba95ec3f108494a369f782d6a4b703cc9244f0f9e1e00e2926c4f7260938d62548e34a3f31bb42fa8720a3db080c92d51bf8b5616728bec35306e1088e3028222a2bb) (q (ReplayFast.packedGroup 6 0x5284768949f1d9207a404493eb1dba02fc0898027005a00a418b857307ce03940878ee109a63b5c8fd91e51dc60dfc1c1841b1db10f9e1558ee5293e3b240f4808927d63b7403380bf099e13c427b84eb0ed63b7c7718ee10fee0f9a158c2ab1dca527c76481e901124fac76e8067017e3b5419688670ed61fdc15884f109ee13ac76f8ee31dc20f9e21a8555060a11d2158c19d006a007c013802d0ee64fac76e949f1d9234e4014819d25aa0aac7728ed505620f9ca508ed107063b6424e8ee30aaa00b401380e5065a07a405f808900ce219c3b588330ec61e0c089803509321c142ec85810b063b7c33284ae8933460c3328498893b00b401380e5006a007c0199469287e3e14789849d079d219ea4f8ec929423b441f383831db23b5415882ab1dca06749f58edd006a007c013802d0052133c26f84d901ca3b8c76f94690cca1dce7c283ce87cf3b5415894a11da24fac76e949f1d92009c016802907ce3b6443384cf09a61dcc072838f1bde216c76648679daa0f9c76c832d05563b94a4f8ec903d202249f58edd017e044c013802d005248442a685551dc613dc968871b299e395ca45811087cf0ac419694a11da252fc9f58edd293e3b24013802d0052133c26980e51dc204241c78def1eca3b32158c32d05563b94a508ed1293e3b240f493eb1dba02fc08980350052038c191831d1db23b4c1c18e61297e069426f84d909a616047718edf1dc212bc34a861324390aaea508ed1293e3b240f493eb1dba02fc32784e105560ac476a832d29be0e0ca5e8ed885630aac07193eb1dba5284768864f293e3b240f4811300520c4418a8ed31db20944867838307ce153443394df1dc61e8c10287831dc222540d242aba7d63b74a508ed10c9e527c7648113004e00b401482ab01ce08140728ee109d21394771927f1dbd0aae9f58edd09c25284768949f1d9207a40448067017e48b48e282ab1daa0ac409e8f611bdd0aaea4f8ec929423b4476b93eb1dba13840f480bf0112019c91691c50c9e0aaca388ecea9bf4fac76e84e1293e3b240f480bf01125284768864f23c1537627486130bf1532e38d894ca97f527c764808903d2044c05f91e4a97b0c5418d8ed51da60cb4a4b5277a93e3b24013802d005249da9f5c03527d611f2969d1310ea201f293bd2d3021e3b6493b83831da152e61028502a96b0f1476953eba93e3b2405f8113099e13cc27684e71dc63b7c77081f1011a08143b080350a9a11fa9a6c079000e0a2a90cc4f309da3b8c2c18ede9cc31e143d282510f130e0c14542b1865a193c48b82b08a673b2c0f085328cc752ec71c8dee8ae7009c016802901ce081407284eb1dc114ce0c38ecc817f0bec01980bf053202fca738ed5060252d224cce611dbd0c1624485cc817f0bec013802d006600a476882ff060a3b5476980bf09321d9416b44999da20c14769830b1db20f1401a802d004e007c7c280bf061a3b9401980291a72198c24c8ee3093a14cc78985730259127638d93eb0a6e180224cced1060a3b4c1868ee50cca3b7c32b830b1db20f1476580c50226160c7308789100e1262174c54d25363b7205fced1061a3b942788edf09ea3b7421a84f71dc6009c1828ed305fe3b541858ed9018a02fc05d8113006a007c0168f85078a3b2c2c18e610f0a1e24403849d0cae0ba4767824b0e6e010490c5257a4aa52f2755c1e724ad1f463a5924887cf0c342aa864f1d550a763828ecd03c60dfc07380c91daa00a403a81111dae0e4c76c94dd081e0f9c3e89215053a53a2434c7ab23b21fdc3a58477001201f2263d34d08e90e668e28e04854b204c43a420581ea03e4152402980523b741cc80e108fa239421d84c680530e6477088691d9207e476680f903fe3b2c04481df00523b4403482051db20c2c1038ee3297237bc2449256a97321a4a65545b890a4b3a434c3991dc2134c0148ed103be21a476680f928b61554771820904063b6476593b306160e0c04491e4a8b70e6477088691d9a134c07c93270b9921a61cc8ee109a600a4768819503ee07f40fd8def1d963b8c76c80f50aaa21a290cd4bf1bdd0e661cc85cda91637ba1ccc0291da201a40ef85cd1db207ec102820104123b347648ecb27663b8c078808924323b748ed83992262217476b854d0572274c76a8edb05fe516602191de8733173476c82091dc608040fd8ecd01e2486476e91db1d9602240148ed100d2077c3a892491d9e0e6406351db89c6136c77291db1dbd0e660148ed105fe0e6290cc5cd1db20804765808903f63b3407882091dc6081476493b300523b440ef84df0aaa050487691311daa1d4492494588b9b173493951db888651aa2e6c5cd1d9207e476680f103fe3b2c04482071dc600a4768830b00d2077c34d886d1dca516c3da45cd80523b441c1830b2432476c76680f11eca47342e65459855e3b3a90cc77d238a00a4768838303be3d0c4ef80f30b9b3b3c1ccc2af1da900a6a3c8029065b03dc07982a5a9723b32014ced7054a00a476c83011bde48643a987bb29be3b8c90a806507320a7476794590f021dd4a758ecd0b9a0cb4723c2db053743ec7694029a8b21dd41cc81df040a080476493b3053605b477280291c8d17360ef81f903ee07ec8ed8ec91d964ecc76c83d502da02240d285cd240551663a594ef24330a8c14f8ed524b6) (ReplayFast.packedGroup 6 0x3b8c2748e570e0a1a1a155c64f05550ac626c8edf02e23b84a458def0562121ca5642b182e23b8493994a11da20bfca458def065a38e4155c69b1dc9073e93994a11da20bfca458def065a01940e78ee50c9e13842c991e2839f05c434d8ee082e3119493994a11da20bfca458def065a00a4a5781710912134c77282ab1da6024c18e80e500de3b240e7889705610aaea508ed1291637bc93994af1dca11940b882ab1db20c8c15b81cf1d924bb40488532839f01ec0148d3903d207c40f18ecb1dc63b3434c8703039e0c162c881b6856f5284768808b09a6522c6f7848924e60bfc19682b180ca0ac2155d4a11da2022c269948b1bde122493982ff065a019415582b1907e1932155c1ef29510a7624494c08523122c94442058606480a0b8cedd1da2081476781711dca52bc2e6420585fe01ac10284cf00f600a4a588ee509e213dc76f8ee3011a10d418281eb245a20fc90191c50e96480423a94c506fe4d348fa41eb83ce07c4a648ecc82e30bfc19384f11dbe13dc7718305011a0814267948b1bde0104a5287a902d3079c76640c5887651aa060cecd032e3b5a05fc1e727b902de7668def016e030c06280bf00e203047688ed51dae05a476c841b06fe47420b4c0b7018601c4095cf431da102fe0958029017e0c5c947412b80f600bc00e8031012a3b7c26c912d1db9030605b80c300f600a403880731da23b7442d8f6509b200641bf8ed91dbe01fc721871b0ea21034060879d27663b2c112860302d102fe7668def1daa02fc267802901ca04ac768817105220a74991837f0186133c01485ff0bfa07ac2a6858127663b2c312816e85233b642078def016e0314a538ecf1c8e38020f5c4cf00520a442ff41719d9a37bc2678029017e1c6c0b885ff03d60a4645c8edf09b2158c76e41eb80524ecc0b48eca82e300a4991412b817e00a442d8f651dae0dfc76c8e43083a04ac9d98ecb264605a638d80c3099e17fc703854d0b02189442e412b805234e49918e070b221c0a060c8b9258a393a05fc32106463b447b28ed880f734e401a93eb1dba0aac7658129025601ec26784e109be13642698ee51dc63b7c7708599095e198436887170c2622e203dc2ab1d96527c76480bf0226009c0168029056e3b8c0b4817103d63b9424e84f701ca01ec770838f25323b343ff8ed480f705c415b8ee303d63b9424e857302d2527c76480bf022601ec76681e30ec101ee0b882b71dc615cc9f58edd032a52ec6f7807b0fee1d5403f407ba7d63b74a5d802d004e07ac77282b71dc606546f7949f1d9202fc033816902e215cc24e807b005213dc072873108ea3b7c00b80c083d705c415b8ee3004e0aac76581eb1daa4a6477093eb1dba0c4c768864f0ae605a4a4f8ec9017e0ac40f18ecd032a198a0f5d3eb1dba0c4c768864f056e3b8c0b8857302d2527c76480bf004e00b415881e31d9a06549888def295e3b820b8c16906263b449f58edd293e3b2405f817103d63b9432782911db20c5418d8ed51da644dca338ee10f561fdc9f094870bb105c6071816906263b4415b8ee327d63b74a4f8ec9022602d4102832d1dc23b5493b8317062205c47728ed30efa193c1cc41eb82d20c4c768949f1d9202fc0898323063a3b6476981ef07064a120b4c3131da20adc77193eb1dba00a42a68169040a0cb42b98ee11daa038c3099277062e0c442fc8ee51da6193c7028f810fe905a69f58edd293e3b242a683131da20adc77182ab1d96044c013802d0632078c0f781691d9a3b640ca861703d637bc3068ee51dbe193c21a839d26223b8442a87f32262536c76b439d8c2e033c0718e5722460fe40d68e9486330e7424e83191dc90e76a4f8ec9073a3b649f58edd00ce02fc901921507ce0c4c76882ab1d9602fca4b94b487cf11bc03f85cc873b4fac76e949f1d920c4c7688067017e0e0c1ce8ee5093a480c90a87a507ce11bc4ef934d23ea3b3a1f3c0bf06264784768439d86263b449f58edd017e193c8f08319a7d63b741898ed10c9e164a189c2b71dc61dcc18c8ed306423b9404580bf06263b54196949f1d92019c18f8ed903de1dac40387f5107e1e5c071811300520f9c766840f0ec207bc2a6839d0bf11fd61558ecb27d63b742c0859910d63b7a1f3c77306323b4c04580bf06263b54196949f1d92019c18f8ed903de1dac40383211dca038c15b8ee305563b2c9f58edd07ce153430b860d22463b7c2c0886a87cf1dcc1898ed5065a527c764831f1db207bc18c8ed301160f9a3b9c03329b20a620f5c4f703d5183627793988bb352b476f4573804e00b401480e7040a03942748ee087cf02fc1f342b7856e1266a508ed0856f126476685d91daa4fac76e85731dca193ca4f8ec9017e3b5c30680f1056d18360f88555056112662b98ee50bb23b549f58edd293e3b240898499062a3b641c1925d254a183224cd3eb1dba15cc772864f293e3b240f8855505563b2c05f80270932081477088931dbe1fd443145738bb23b54a4f8ec903e24fac76e8555017e044c18b85730ec212761558ecb006a127215bc2b71bdd0f8e95283e28bb30cb424cd49f1d9207c49f58edd0aaa0aac76580bf006a0ac43278ee509321276045808d1da63b7c2788665036a12ba24cd49f1d9202fc0f893eb1dba15541f3c1130ec10ac698f8a9b08f10aae15882ab1dca))) (q (ReplayFast.packedGroup 6 0x340a20ec4a925c9106e31f828e87f3012407581bd2782068a179c2cf05e50f9e39589d4865b056c19643e584f63fda1f1c6890e3d0e9674991731fe90e7634692cc86f70d741bd439b88c2151a1ccc6ff09990de61ac83b102aa0de21c8ccb70cea2c2a1c7c3590762419a13cc27920510cb613f800c8643025427793d0863304e48c443138406435a188c6c70d9e0e9a174c5ab25f90b1e28f90b4858702bc7fb42b782a6412a158c67516550aae10485fe85370b3c3374291807218fc16a828f895219ba146c03921fe117c825425f8dfe13142658257820602c2128c5b70156118426542058d9a1b141d241cf89aa07cc41f417186464f52095c0f70409030637f81dc816f03e4977407b80b64892004c08f001100a62f69368801302ac95b400589323b5c00282ff05723b52002c009000a01ec76e8029016e0e3a014c00529160304004811100523b7c03d828e8053527c764948b09ba136c01440c1800a00240878ee100f63b7405bc4d527363b8a03dd49f1d920024a4584d309c2137c770838f00533b9405b8ee2801b0d6c1bd4005800a05c43a587ad293e3b240f48ecb001a030476894ab00523b541e28ed329aa09341614005801a030476894ab293e3b2400480e7291637bc03291df000a01048f28ecf06fe01ea060c00901ce030476a81cf081a1d3c00480e7291637bc03b8171000604aa0e7c0c11daa0034a4f8ec90012522c6f794ab025607a40f881e31d963b8c766838f02e21d2c3aa91d91026073c76e94af1dca390c1bf91c12969073e004949f1d92078c766838f29720024a4f8ec903c63b341c781f11dc6522c6f7848b1c523b6a0b8c009293e3b240f18ecd071e07c477180e7291637bc99a807f1db652ec7148edc8257030476a949f1d92002407380d1291637bc032883f2406477c876874b0f4a001c2a6807f051a11bc2408edc81830034a558029a93e3b24004810b1d9a078c0878ee101ce0344a458def00ca20fc8ef874b000a010c03f87611db61224174400da93e3b2400480e7291637bc76c81ef025651e400480e7291637bca4f8ec91db207bc0958029291637bc00680411d9e01ee12b8009019e0a62006d49f1d923b640f7948b1bde019400480e723be3b64a4f8ec90006003c0068ecf00f61d2c8ec8789294e3b4203dc00901ce522c03b8dee801b023476f800d293e3b2476c800900f63b340608ed10706277c3d391d922621d2ca2694c70a9a52ca060c02901160a6a03dd48b1bde0224765808d1dbe0034001949f1d9207bc00480e700f6103c91e924903721d2c3a88e4f0f9e1dd43ce8ee310ba08942e283e48053527c7648ed903de002407380cb291637bc03d837f00523b44060808b011a00347698edf04be05c476d88ad039e3b3a0f5c6170c19073e0b591cf249105c6060800d00060dfca4f8ec903de0024073948b1bde05c476a810f1dc2122c9f9807882e30304006837f293e3b240f7800902e20e3c76683e302d505c61bf949f1d925234a458def0e964dc2060c37f293e3b240f7800901ce522c6f78065107e1d2c0b880c126e23b6a0b8c00901ce522c6f780651dc20e3c0878ecd261e3b52060d49f1d9207bca458def00ca0024073883f0e96034406580c900f634e427d94e702223b5c1c8839b01823b3ca6385fb1db9030612b93a48053527c7648ed903de0024073948b1e8637ba009c6050bad00260048edd002600a427981eb1dc500a60048edd24e65284768801301823b240f78ed9005201cc9db8ed305fe0cb40b887530f7652dc76b82b31d9d030606082ab1dc2002476e927329423b4417f948b1bde01ec014818106fe05c43a591d90516001c23d929b1dbe0a4476d417181820aac77080091dba522c6f7937129c5030600980091dba030476481f10ad90306004856b1db9004e1558ee102e2002476e927329423b4417f948b1bde0cb40098edb0086122c3d4808d039d004e0b880091dba49cca508ed105fe522c6f7832d00ca10ec009920300123b740468edf09da17ea009c0091dba11f43d280091dba11fca458def00ca49cc196817129423b4417f80091dba13b476f808d0ec61e0c2798ee327ba1ed4198840d01c60944769802901823b64158870508160dfc1e2828b1d96004c90c81a4856349cca508ed105fe0cb4a458def00ca05c40048edd09da3b7c046876b0fae13d477291f705b2038c1288ed31a721a1432b85610ad24a32060d27329423b4417f832d291637bc03280091dba13b476f84f31dc64f743da886d018109461558ee102e2002476e927329423b4417f948b1bde0cb4032808b04a24f9c90187b3242a4dc476d843b11ca51ac76f82c71dc90aae34d80091dba522c6f79273065a446476d804320ee002476e84e708fa10b41558edf1dca00a403982b705624edc769865d02e2125a15bd27329423b4417f832d05563b7c046948b1bde01940b880091dba4464a2c8eda85633b640f781f31d9215c477142ab80120a3e4728edc82e3002476e817123b63b8a0e7c8e51dbd05c6a728ee500123b740b4c563279d0026158807b0052073c004837f02e23b240c08567030e05a47714171839e078c0604009a9423b440b88ee10556522c6f7927305fe0a3c8ec874b0f561f5c3fb81cf065a1a6c7728733090e3b6c8e680771d9e00242cb84791d9a15340c38ec903e2) (q (ReplayFast.packedGroup 6 0x29ca20509d8a2a1ab283bc561258e01da387c61501a203342b2870f0bfd0b3631f82cd0cd538ae0498e2a96fb2e742e78b7c939f273c67c505f8da64b6a82cc3f10791413e88091091fe907560a181d4a07f4fc496e503189ae3eb280dcf8512214066365866880ef00fc0788076a017022c17e92029e63022c0438f30a00b3b5c8f487309ff7132408085578992155c2624ff7815e3da235dc51f0b7a1aea1b2c36525293fc631f82689fc704e4a094fdf8dc217043864fd7a81a504a7dec17d076e4dfa7d9ce1f23e21cfa7cac721107a3e527cec7211f2b16ec8c64f8f9fbe460272ed14f007218fc72e4f8d842e47527bfd04f0b113dbe209923323253d96338818288e31c3409c84709c6f09cc13d803890b7402c7fd90051f7a216c71b4f619556389c6594f558ce231527a1cb95147208645ab430b9f1e30f2183c30b060e41e2789ccad1e0f389c5514eff824e5382772c57908fd156628f85cf0ab13b8e3388bdc9d5f3abc6764be18dbe1b645f04ee18ce2335a0abccc519e1051e0a3815700712dd60f08b749dbf078c0b74edd8dc63d5276dc6db28d93b66045915c9123135c4484ed789b2520a76ac4d328b50f8e39283e29d3316d48184e83a82a4ffa2eec5a70bb91db61de8ff08de700f47f1456183761bca018c0710ed90076018801c8397072c2b04e4b8dda4cb2535c08714d5014e03680529c1f16cc9a74def89de49925d7d1a91efd2eb604a90ea97431b7474142858db60a12012d071207d007600e8024973316ac8e54b8f8daa475a5c1c5ab20b117c62f8905e82ff195c0bf49d388f6274c26443138b320c4a5bac0eb27ad2da60f48e988c9b01a45ac864d0512477a5acc7f70eaa01da5a3c06703de48b2585c201276d0c16101811f03a60c124ffc5992255244e18e8665266121063638e0e8d5f527486f418383062e644ff8b830d5e2ebc2e288408d5f060c5cc891316b22eb435789ff17061b7481685bb0dea21e441e872521a62e3c531818d168e4f241e98721147b1b1c8df49ff975a27fc1e986af12262c2a4ffc9ff175e1bb439286af175a060c5cc8e4b0e4127fe0c18b990e0a27fc42085c1171e14bc0c691be90832eb435781831732451c8c946af96d2060c5cc8def16ea2e844898b59043228f45d68eff08aa08349ca80af025e0cfc2a182f910362074135884110f21abc3234def92262d640c18b99043228f470d857917062da40c18b99175e17144898b59043237bc51e4ed38c0e161c27d849128bd3b460ba819a9d9b14647784d038b52340a5d3c5c123092aee2e282c126764632424c3c710923e12489cba103062e645d68913170624545d785c51d9a406248ac3f11235244e80c8abb0dda4cb448989151da217d48aa872d174e083421483fb0e36144c7064ed1a1362aea5d3cbad15761bb40c18b99174e46ac43c883d0c1216ec73f4e4b8b7618245d3883b10e646aa55dc3bf15760834725901895770efc5d68baf0db2060c5cc8913122a1bd45d3867510f24db455d883d0b82246c725860f171e08fc27d944b02e23832767c5ad1f293b365d7818317321b6476683d31166477437a4ecd91062eba2f7c5ef25e93b2e2e091f2884f11bc21349ff8b76060c4ff854d17322ebc5b48ecb147a3b3441e8825231a2dd46f88b589d9b21e47838bac9d972da46f7c18317322eb48828879107a2ebc5d0882516ea054c0c18b990c12083433a8dee9d9308647ba4df3876e0f4c3d549ff97062eb45d3818317322ebc8d58417110621e433b83d3107a37cc21b8b59231a27fc51e86f106c208e40be92d9058539861a788649caf0b2c1e74e47874e3f541e54e398b624aba702c6ef11160d842008fd69c03146ca098589025e45226f7d39515752c2e9a38b58848709040b84183975a090c0c145e393be1cac117824126162c2c38e4243975a090c39585e3174e2d648d5887b0fc2277c106841307a61c84585c6bd1369060e0c18b0a8487178c12189de9a731b4c1f34183975e178c2d8850f0afa2dd40c184c5089e1d12681c18d267d2c2e2bd8b8293bf1cac2d88f6e8bc7184c39585e30d5a0cfc77f45e3975a16ec33b8b0b175a16ec2ef85e3171e2e0c5d3851f13be21bc410919b16d12c2e20b8bae953718ac3284a65814e38824efd193175e178c8828b82930f1cb49974299853243ec1e4494780c2503c140489588c6016c893486b810e01940748f9c90cf19c480d486383ce251a42bcc230272299242ac05f21390c7e16a826885330c7c14c48358402102a3fac67115e91f3e0dd94128f670fac3d5c36126d510961f884251cfd0d1e11f83468f4f1ca495e45eb8bd61e962d594388f1314bc9bd4541902e1504432478389a6140a3bec28f0d96264a3b9c88f0e191d3e955866e868f0d1c215473389a64c9a38bc1e3043d172627e85c91be51a1e1fd946126151a1636d920c884f1b9c41088351f6510963948427084a493438f4663812e0b74834465d80b64b221ddc3bb2455193626f855508f1173624385cc8c4b136c9e1460d853a134ca4945d983b2015c0eb45d780ba01640ed45cda6121cc22cbc06510ad164606480d3048d15ce14990668247048c4c34571a526483c1e4456d823e06da2b0c11f03ee06da299c68909eb1bb4392871e899f170487e449d8c123e342c344998b824fa42c44465998a) (ReplayFast.packedGroup 6 0x2bbc5008c7292db1c94a3b8a19140229c24aed17b21a522c6121857e8c5f1c94377840114c643148b2871e848718bc4ae8e0104862dac458857b18c214644b685df0bca2994259496d8e4a298c641905d1799090e317895d1c0215ec12186750ce225b44be898292db2ac47cf8aea848716c43928f590032506439292f712da277c38e82431c0525b62ef8a6512d90abe15786ac92bb18bc9fd801912ba26d44bd86c30d7a1afc2f088e311be4bdc1f1854f01ca0f148a8495d803216cc39285df03ea17c42df462f8c5e38042bd895c9c031b544da462f803231f44ba85b3046e15ec62d8ec316ce3894882812f10e252140eb889b102e20a463381a70d7a18bc7004ec38e4a4bf24f0c35b077a278275cc36108023ef275bc8f9266d354e869883b0dba4c924aecc7d18b637d46a946618d12177c1fb8661253e1b1c2a783c512b93ac600c80af272a38c4792889303b539ee0578ef09c5b44045e34a658032506428787250bce1d94356868914ca4c2a4b6c6751431248663e84b38cea2bda1fdc01928060d0c3448921138a44d4289850b09660fec4b68668941f248450787029a8325f47aa4b8f8842113c7694a0f8032392c37687250d1214cc38e833f04121ab428984b3276e4b92490c019280a1a2439286bd0d7e0cfc1f1871d0a9e248435682090636497a4cbc0af1e4a076c248899694031c9436a8689067e1ab47f9931c9383448c3fac6750fe9260e0c18a711c4e32124bec50f0e4a1a247be497b8a1e1c940579053067e35049fb931285ef02bc17b497780321c9497b93231fd125c63388c8492db1b141f1496b88c20a424b3c019132606cc9bd84a90b563ff48a585131cf60e74169866c92c300644c981b526f612a41e2874f0cda4b4428980a11ea523d616788f5053524e627b92a28cc3169c2ef86cb0d8a167433083f6852300644c981b50521247636888f980324aaa46ad215100522c69ac8c56828b05140ea43f78bbe4e8a0eac019141d01ce189866880e3028ca20406f83560752036c01902b64642031c019015e231419a83450b724e540ed8b870a16414c25184ef001a063200dc42f08b5006600d8349003100ae420854a80330064031801a803300ac00c801b031e1cb4215402b877e006a00cd027003601bc03688d512da066c2bf820d046a00644b088b10056247436f86f5205a21c42dd87bf00e60ddc29f88f88057006c038806f1d6e0fdc01583d32442260a46ac01b044f1cbca11407380e601bca6642218b82380205ac227016a088244bc5a927150a1608c828488e7134c23a42858b02068a00dc01b076e00644be801b050a0064239891c8c9b09ac4c74473803225c433a88d5067e0e0c338897a870750d44c74285877a3ac20b3c0b500f1056681680db84264f2206cc3d3253d032e0a8922a805701cc038806f10824e0a00dc939003600ac71680d902b238b409790270032225c039807100de01b475c80db12da4d840a88ec3043246347e1904520663934065860f09be07c42178043123a03d432640db9d72409c716812f003215ec6a9896681b300ac716812f204e3ac406c8e251d71036649c802b204e15f44b68e2d003201cc03781530af23b0c4b3821902ce3f0c2aa9044819701c403783a307a64d1a015c06f00e200ac1d183d3041a24e4813801922e60a12015c02b1d72083481380191272247406580192202036c9e4902310e23ac41e98983102e4bac915919512cd032e81386df0056083449c80d9019601cc037896d048e40b42dd80db1d62280436789c08057083400d844f204e00641c1891d0afa15e4880896d12ce00ac43c8529107a434c4b543838036113c038806f108215f4015c0d90196462200dc939003600ac037807107460f4c42083831d72083449c801908e644742bd84131fde259a239c20d00e608dc4b68f910b7646121c1c939003600ac106806f00e20e8c1e99027003215e4142d34b12cd00ae8138e2d00563ae42be854902a625b482182191d8500ae097802b1c4a3ac2015d35700de01c4420801929022e3c37789670e8a260a00dc01912e2006448e9027127201bc036802b00362154a4d80db24563ac206dc6df0df221c43df807100da0d441b784730fb9006e00d8eb90032036c2bc896681b7409c00c891d00e2420c0378fdb070201cc86a8553050a25da00dd0270032247436f80db01b201c4037802b003614e423190831fb60e0c866840b00de3f6c03990d50a72409c00c86f910e2205c210896b26ba15fc4b385df0aaa43628c4c2b7048d45ce038929ca2bb3ad4365937aa2930b541e750b780be42da8a3c2cf26be0f3436186cd06c208243818713266d44de2949102a22b0f1c368442587e23f1c2124063a26e0efc03680710afa15e403183f700323ac4813891d12e2263c7f6826b222a235289bc3bf22d90d1e1df8346a25b1714816512398f619cc5784e7b8a16144ca1946878d0e0fec27a4e6788020f8a013c035004e50ec7339028970f024473d4b7d970e2df45c451098dfa10aa78bcce50b8233da16dc2db1e2d131ea238011098d430e67b8ccb195648c46874be18dba2f82787c4d10a02481404e4d01a1fe152a677d0c31e1d334e6698d011a2a432467743a786b20ec41d350fd8a6e14d401c50eb887a27fa86fc4d70a0d435e14d84f1266d433e1939434a16b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47365268a8715560b0454c433d814e0cf25f3c52317cd31a6202840318d124de1de835d126d265e2278996926f24dc01981d4828b0ef40a2922a8c73146484f46378dbe1be44388817117e22ec53d8a83239a14648a1813b0266427c31c86370fcd473e0ce81c4844f0cec11351cd94f6467454151cb97a62d14739ce2714911c4e1008712939f39cc4e74e3f9c1238fc0d3889d01c947162fa9260a0ef160c83b51c1835638da2d2c1b30b4946de0d991950b421b3c8f651958366168a894c035003e3e4470782c9036203920aac27f02aa003279ec72523f23e3c27a437d880a51821bbcca91c4e2a7a1bacf971e7a3f42161c71b0585056e0da912880db056c13e827500d9056e1ba837d02b60d72036c06d06ba0dda566d195159a19c456751958ce619d45fa483586b644bc8ca8835227d46561ad912f26620f228c8c05d0071418e09c906289fb440443d87e110f220f436f917904320f541eb87dd0c1e13fc27e91f6a0a316d48284173836205ca33ec3d9209e220c33e918ba20221ec3f0904f09c6408c4f5918983ce481a5d6d16f243e26b2012ce11175a00920eec05900ba0772348cf3b03b9101e203869126a5461681a859ca2f708bc0cd417982f20ffc1d15173836a17f28b4c5c5231945962778556a2ab144c28580e4a2a703440708246a2a31bbc20485e70e41453e33b93528427441443c887b107a1f8410950b1a2a642c2109d18d042645e289ac33f0e914086704922b033a4082891d0cb0aad169681a85a4a23b0cfc167942ea1ff0b3c1e983c8a1fb0fac8c550dd9572389c58049cf939e335a014c52f0051436606680d10bf9432e06690caa1ab1b4c29486d0a19b0b2c17850b787fa0ffc072414d82c20532853c5ff0406168a851c5ab1ea6167405090348cbb131432e84c8a11f3af464a50718db21704847505d8ce229f282acc290ce230b273dc8671cf53fb610480e482e309040b8414d829a00e2758c3d3218d39ee8db8ade9c2f0c040e7437984fa0de26a0cca7173e389c54e4d019fea385c4f54c538a1e231482990a71c61313e253825e981704bc8254c079ca63e42113c3bf044d30162dc8eb0978745bc0c14bb586b60cb49af81ab1d6d1f3e83a87cf11452d7e05785b903b110a62dd89de847b1cbc11e8428969b04e48d349978b72265a533cfd507592996222847c80e71a2429983e3253e1b24362807307950d361a69168852b0a5419241598e4a417c0ac4a538bca29924b6c3bf265d258e28f937892bf04b41cd80388be717cc072490b84d6196a146c5b7015e076c0d58f7b065a003413b828c91633a4c8b7826b025e196a343c1870621196e9ca890b11890b0e39485e704864c0c7c7415982b20fc47e387290cb6392ca3082c3116208fc214465b8afe4dbc0ac4243869a1ca412142c39c961a1a121c8b11f1e196a0acc159180a257c4b18c57048621e443d883d0fc2294c62782c314ce08648c691790832183c26a81f306023eb2161c15918a2315c5298b4d16be1c94889896d0d86238c3178bc31fda263c574826b05852d360ac8c510cea19c45748a0118a9294e0ac8c510cea35045744243a356314a0acc159182634045a682431c4e294a121c159048630346098c0b0e4a444c4b686c3180e238c28c862f0cea2b5473d8bb49a03056460689e12855006600c8d009c5700647154b8780322e1a81ac01921f9109600c842499df00646774e5d8032397271bc0191c6d051e00c8146a037006480d4b0b80322c2a2f1c0190bc5212600c88489df7006477d474f80321d3a1bdc01906f50c8600c832082470064091502780324d121cec01907391a1e00c868680130064004501f803247ba03dc01900f53fbe00c93a4915b00644564171803205c2146c01905191d9e00c87669fd300649e34fdb80324eea7e1c01927713e7e00c94328673006419c4f9180324152449c019112524de00c89369f1f00649854f8580324ada0bbc01902ed3cee00c8f3a9efb006486e4f5580324892729c0191ca516fe00c85be86bb00641ae42678032099a589c01916253b4e00c914e975b00645d64e2d80323e12707c019203d320e00c94368fe300643f84c7980324f4a638c019276d31a600c93ca8ecb00643b24bc980324c5a57bc0191c1d283e00c93109307006496848b180324552072c01901c900e600c80388763006487f415982b222c439283b118fa25b433a867115ee283c4c143b18032056445886ed11be392c39283b112da19d433889830d1250141f1840501ca144c356834512f728647138ab092db006437688df1c961c9488990710b721b0c35f90a311c6039428980a51ff2132421e84af08c60f8c2a783c5216d0ec600c897516ce389c7128a6d025e444c2dc8f3b0d860774471903482b31c9436a87030b56090c88988b10dda31e40ac84b3140225c20acc24311621bb436a872522261c0c2d58c7902b219d43fa8a1915de0f8c10c83d308024f2456141598dda1b5439291130e0616ac63c82d9140225b45e488170ce225ec6348219282604bc91583b117961b7c0ac4bc9907221c488091ab179216ec8c68c7092db19c44b64c7998fa31bc5368c67043231e42dd918d1f1e20ec0ce8873111638b25e4c72514c62f2263cc72514c631e45e386db02b125f63448725266e0b3c36686c525ca0f3c189871c92f7) (q (ReplayFast.packedGroup 6 0xd4436f86f710de1f241c6887b0fc2263c8d3804b22f2104c20883892802276410a820f05fe26fc85042778b6a15e42be86df0dee21bc3699107294647320b9c18306a21b7c5308c4302e62d3460f41738af230b40b9857d187905ce36f85b50da61bdc43887bf1d260d448d3812f1d32190c306909f08c2147ca518c37189a3ac47ed402580521b7c01286f710e221ec3df87e102e622c49ca8183041a08cc11b865b279209dc13f83d30b7202bc0ed8f7b035638fc2858dfa82e704bc0a88bc2804b05cc2bd802902e615e460f86df187a1bd40578ef10a36009461b4173805230b40b9837d846e02bc287911f272a414c21e885482e700a436f8c3d0dea02bc0b98ecd183d05ce0a9815f00c619340c14155a82610840978996826f04dc04e40dba8121bb4725837d11be1d949c280e4805300a40b981550dbe1bdc43c883d070215ec33886731f722c8c10c902316661bb439280da870315ec11c40db8432036c8c6415582e615ec4f081730052055416c86df0dee21ec3f0886f0f9221c43df85790c6e19c43b683810dbe0d4429f838d117e19f4551476d86160b6436f86f710f61f8443b88450dda1c94725837d11be1d948aa80e50d5a039c053867705f209ac4c78f43121224345ca8b9f082610648168633113219441eb921a8c6f0c2c36f86f710f61f843388e9116e629ec4c7821922f2358c135942d07a60c9c65693851e790e067a1942d1749055636f86f710f61f8443887bf116219c4060c57b0af202bc2dc802507021b5497e815124d249449c881550182003413b8dfb0a164b8c71f8c83285d0e065b98b95203a2e2a014ce7b13c200a2109c23328fd00962978024805339ec109817300521f42109c57902e500a62bc857b005219c461d8c35203a306a037c0af0b721bb472588df06fa0cfc1098f3b22aa50bc0ee806f04b237ea014c30b0dbe00a4a258765118a09ac37b88710f7e19c47498b568617024c04793f905e9084ea04876525e203920b9c2131c0205ca109c30b02e60e0431b89e10dbe1bdc43c883d10de208443b88450ce219cc7e88fb9161e2c8c47088dd043246349a387dd0c1e170c2e383d501f6084c8cf463782e61db411c4381a2e205ca0bfc52323ce473a0b9c1730dbe0c2c37b887b0fc221bc883817f0702268c338890f1df2178c395850f0c6d268e36f86f710f61f8443791070ce20dd4395850f283234042f18f12870305fc0b98381091a3be231bcd011749123619f8c52870319cc36f830b0dee21c43df867102e621ec3f0886f104221dc42288b11fa22704587821387022cb20bfc1730dbe0c2c37b8879107a21c440b848d042619c451c8b9516fe3d0c5b99143231a183c6a9844f0b7613ec5c5817f0b561312109c48d02e61b7c18586f710f220f44378821220e21dc42286710426389c541863707023502109cc9d191a29ec160918d195a16ec2de8725042605fc51e8c94891b19c40b9848d172a2dfc5b98519202e3be2246c6df06161bdc43d87e110e21efc458823882e715f4246830b02e6268a70ecefb0d59268e33886731f7227044708b2311ba13f20b9c2d9091a0c2c3388173150632fc4d189a709fa316a0b9c6710dbe1bdc43c883d02e628e45ca8f43231a354c2dd8d03171505ce338833f0dbe1bdc43787c9220e21c43df878d06a2263c8b7838d04d604bc74c85b505b21b4c29c94a328160bc417c82cb012e02b401c83b11c5a05cc488819d1c3a274433e89569c3b0b049948aa2891b0c2c2be82391c360b64246826b131e19c448689090cfa2e92246c15300c5067e287819e861719c4614830b18361b7c37a8871102e46740978e1d091a39ea70ec30b1c3a1f422f1ca530bc51f4636f86f710e21efc3388b5714ba14fc60d430b8afa0c2a246c3bd284d0c2e18589e11f890c2e70e8f991cea1b7c37a88710f7e45bc2da8671061630a452e8c0d0262253c36f86f510e21efc749916f009621dc42287fb10de3104894863308de416c22786550a4212343fc93e309fe1f42871c4ff23a90a6636682989f3339d43388f991835433601b833f1c6e433270ed12b046e3874871939523ba1b7c37a886f104221dc42291db0ce20e0462050e3825e054436f86f710e21efc8714e1da25638748ef857d0bc2306a8efc2372729387636f812f02a6054470e8b4ea2570c2c8958671183630a428c90171f8944ae18586df0dea21e441e81530ce2386c6238239272a4e1c10688a31869438e338916f16ad3f86895818c9bf738c47aa90528c1b1efc1a890e2885f10bc30645f5841a277a2f9c5f50be50e0628c86df070131660ac8c58870318cc7f0846f0caa0e046fd512996ae31043199128913318cc33d8898958f19d456351dd8ce62b628edc671181944a643887bf10de27bc82d414586b605125dac02d225105ce1b48172851b4e445da415f82be0a32529c5df14a54276395909ca1bf03ec86f45598dc61562009c4d50025088e07c82228e6703c4399511f8a1e447a63fc15918fd454639391509dff0e7c77f4e998a563a624dfc11d137d42b617f90ac8b2f03cc2cb5031860640c27f4c08f1fd11836244860c8b9b010c2e651d9808248f2331c3270cc5475e07b94d2816f079c05b401383ce004a7e1cfc71f85088e0f382229fb73f1c7ed4f919f8e3e428e8cbf50cea2b3a1f2c0ad07c9) (ReplayFast.packedGroup 6 0xde49c8803502890e3e85b83ca86f30de41ac86d5071e4e4414988f919dd238601c84ad0e9d1ad61dc86b491bb095c26248db87720ebc35ac16100490ef6287934282c31b540658e39077a032c03984052722100c3448725225e4554157414da722058435a814c919319d450b48b191b647da450cf9b0fa215b241ac3cf288615b2065c3bd01951f4606f82d728851bb67ff8d148daf16ec33b915c88170f24a21840a8d5f28ec60b460189ee180231bca8308de2a722d9ce8f007116969279122860b393437690428197032c182456f81c641022a1c6711a21111e3388cec860b38041dc89e10b664e440a2830506b61b54223856f0a86037c41a93cf113d0c1670083048a8700d41ad86af0b5614d42ce85ff01c613dc44f8834860b0c148b6857e860b16cc9c88145077222844f083050d8a4ad422786d7245600dc091803506b615942a191bf0d5d150e1dc9391028a00dc2d9922b025e44bc135916d13c2228406f85a5106a227c33b86371162150c40a910711921f4468748c98e161c247f58c3f0b823fd45f748b1994622c464c85c1196918de37a887110de210c40b91070a8618dc64e908f195918de33a86470c562c0a2d9d391028a00d44f0835b11420ee42d984a5106a037c3574305a72248ac01b812306b61b54747923b0c6e097c8f68911060a1c0a458cca314fe308465a8ec917ad228613e93d8913300947ae47d18cea2cfa3b6d3db073a0e02376c48720891ad622f8c4f20bd1abe0db89108cfb48d4673465b894e19ba326d2df11f1167e277866c88cb415c2cf4157998a11940ab85bd19a910ae11a842a8c73512c7294637830a15d21dcc34907721cb4215818f2455183601a846289fb13f473545e38b6a132a2d9c095094e24da28ec2610f5203a47a444fda10a122484443818cd619b404a88f88663017c231427f85da0f3a13bc0f31f4e0cc2138c03f007a00120e7c0f10449071e6658ce50b9e343a0d2c6af034a436c74e41c58dc63c720d2d495090a3a5a09bc671164504c6a4890e681bb3efc37b40db8dba2282060c15916d901be37780dc804b009409880250182036c0378a4d0306389c98c40db804a2b3401280c117da2ef40378a4d04322fd406d81a517aa0b6410c892f12621bec9a3887110f221ec1e9878d107a1f84307860908320c0407d81cf026d06965f685790b6a2f7c36e902d0b8a3b0c60040db804a03045f6806f149a2ef40c186751c4e2f5410c892f12621bec9a3887110f221ec3c6883d0fc2183c8c6841909aa03ec2dd81f306021d8c3ac80db026a15e48f38bdf2652354c0ce8be680df01bc2d98237004a03048e880af0a1e277c88f81d921d6414a037c02501822fb40d28bcb018200942bc8bd517ea01bc22a815122c230048c988711086205c33a907d159e1ad4031826b0c8d01be01280c10af22f54499818323a238940379017025e09c435c89a500c50696060802517be1b7437a8871102e2f2c0d28bd51e022fd20d2c0c1004a2f7c5f6815323a21b7470d93951802083489640c181820094098c9e1159903060128131018219c48e540c1804a030409882370ce22d145e98e25025e4e5456641318afa03060128acd05b204c40d280250df621c443c887b0ce21e3441e87e11776249c4948beb17a603045248219231a183c20c841309aa03ec1e9830103e620fc09bc757217e08647598137038903061b580c1015e3b3477141a58262009437d887110f61efc3f08671159a2eec5f58b4523962f4c80b8e250d7204bc485836e826300943388673159a2eec5f5813102e715e45ee41319252249c37d887b0fc221e441e86dd0262292410c9179231a358c307830109aa171c9484131815e054c70d892517f208349b340db8df621c43c681c71c3e0722014c2e5083100960128e010261009609886df01b61bdc43d87e110e21e34012802902e6069454f8cf50432104c1e983bd2041069636f86f710f61f8443c883d10e21e3433a8f9711ce2c9c10c841927920c041e983d71c1206749948eb3205a183c02280ed28c505ce012823882631b7c37b88710f7e00940148183026205cc0d28a9f0a7e15f465441a58dbe1bdc43887bf0cea289c29f857d160905ce1a886df234e04bc37b8871105208dc2d9948503ae06742f08ce30afa32a428d84290b1104c6014802501b6060c36f898f047204c454f8b2f19ea0b8c6b141318dbe1bdc43787c906a20e3433a88e9164e289c27e8af481b739ec012c9e10052060c1a880250dbe05cc37b91a710de21ec88387e104ee266c06d81310272143c2f1872b1a0232ca098c277153e29f40c1898f0c8618e42bd8a8681b7060c1a886df02e61bdc43787c9071a21ec3f088710f1a263c8d3804b04d609fc0988139133232a4650826f043245e46b1942d07a60f5c1938cb305f2025c0569329033a383c21687370f0a06946a980db192109fe36f81730dee21c43df8183153e29f41a891a70266263c13788c9133621bc3e4838d009609ac19e86430c8a427c31c90990a3a0cfc5438a8f0e6a0bc406d944b0eee0b2455580e503be2eb213bc57904ee15f436f86f710f220f40c1827f199233d410c918d21a616ec6818ce284ff263c13585b50da650241a886df234e04bc74c86f710e20b64137864310ca18342308e2d04fe0f4c1ec83cb1fb60674a518cd284ff))) (q (ReplayFast.packedGroup 6 0x1b7c121422f8afa08bc287872b03aa1bdc437887b220e1f8433a8ac315f2340456a422f83aa00941a6822f048b19d41228abe845f464c437882110ee1fec438881703aa19d4a0c80250af60fec33b84170b7608bc4ef43fba832143c39585b1113e1ab41de847f06960aec0d28557089e0cc425189971df61c440c3917a869b143c39585b10bb612a48a584c90aae225402d834b20e6427431e85350c4e19dc21485bb0df621bc33a842683ab00340ea42c38dba1b7c563422d87e23f1c39789b50d7a39fc161871e83ab19c46f881d5069a0fec11689151ec1107e2d5924315650feea01834186860b3ca20865b068202b4603868b0a1638321bdca511c4e2f621a6c1d5030608b4a0183fb16962de437b8871102e2acc5c990e516d90ce6a0185b113fa1b0c35f88c283ab37c40ea4231964a2b2c58689631631075611681d504620ce411688e906f508c60c188e9046107561a681d5067319d419c8a2683ab506411681d506f719d4122c24514550d36a0c822d0306075411843399c4e2c12122ce271611090e33a8ad2846319d455f41d58a1e09140ea8231083e090a122c9df0a1e16c434481d5167217941a68338845b19c40068245030618e456288cb131e09ac4ed94031d120b2448d822d07a645541bd48cb9c4e37c45ea4639848a29345628b6315320d0c39688cb0306464c437910710e2205c4c7826b067a29c45678df1151e29f4780891b0c72266a5b1c72d158a09148c98871102e16c428791111c1a19dc20b85bb031a37c47fe859d14fa113c2108a8e958b0034122919310e21efc5628df11e162b3429f8f22958b09147db49c59d7a2714a184ab389520a6c47a86cb12c1230e167933321ae0d047294245801a09121c1ca1515962b143e78ac8848b2acc1228b630e5a300482f8343048a10341c1919310de441c5b78acf1186389c5e84b6f979e389c5224b638e5a300482f8343232621bc8838b6316e22b3c5b74b638e5a30041a1919310de441c438881710862d8c56790e516c92d8e1a18b8d16c618ac22a94350c8d30068b586c10d7e10a2559c6750e5a09148c9886f220e21c43df86d9069230f45598c3f131e0d4429f864310ca145c6008df115fa2b3c57f4c018e5a300261fce271be22b12559c3490e5a464c437910710e2205c55b8ab1159e2ad460085170a5241f45594c3d86921cb4122919310de441c5108a25142a284c315905b159e145c50f8c018b5610a435f870297eb14a4214ceb526f619dc8494245a832143c7b88677048a10a420b4bed84323dba122c23104892f9e1b3831e97bf0d847de4bcb86c22ef25e1c68923fd25de39586ef22a21a24a028976977b4ccc8088748975b04e41b9864514bd25de20389770e392dee89a8ad68aa318a42a84b4d81be0c6c473427d93b609f477747a786921e9a173c2e703912ce6393931a863f18fc18f402f805e4332597c6d31f810d36396834c8cb718f432d495f9d32257a4dfc067137d1a467bd8690964f03248514b03801a4a2a57ac0f91d552126048884887f307841fc472982023fa225bc2cf1e0612da13ec72907e20b244598cc317921a3c13e8e0c92470ed41f5898686f7248c8854149806a05241bd4acf9d7a3a948384aaba5d23af4533c3d30cee4d42530c30324cd292604880950b4128f67aa918494770de47154a018dde399a096c3610356050c0ba910d025927860778f0e938b19dc2a849a585260c7a4d1c4011f8638124cdc1831c4e2a1a4cbc42122862dec7138a80884f2c5c59c842715f124de71685b7076200e42a491b292670b547be435f86be2bfa492c1391e1a14fa474c3f100e522862279274848b09141ce47d18992189c25185e701c9090691c92e0845f08bc120839c8e232bec57e8ae9160643d428f919b09f646ea34ac24b215a04f2349c18b1bf90ebe53383ca871f028c75f4137826e2c9a1bcc0cd1f410d66472946b0cd909f627584e90e4509e625180e484eb097497f42678d2a1a4c07241d58d1227120b0c33506360bd426086ac829b12a42d589930b421b2c3888eb4828b33dc5508219188903668c682190b760364209406d9442287487c8a1e804f16e47fb400d86b21b549c8835b001a09e4814827504fa01b46778145004e23e47ae4145a7220034814827d04ea1b541ad806d19de0ebc8cc86f104f2051485888a108963fbc2d5825f0e050516006837900d9032e133912680db00341d7919904f20d6c9c886d51c02032c889806d0472227c253868b0d3e50840e880a5071d032e00683af04f251ec700902904fa09d48cc835b2722032c450913f0fa216ac81a811f03aa129449240cb801a40a41d7827904ea46640a688e8801b278436a80cb0e4a1c0c2d5915f06b64e440b0800d114200dc0a2400da4560acc006492f8e4a1a24a0291551c3916ce12f92df0b65249e01080b09217332c8ce8caa91b7471477d472183f61c821acc359077209e40128a0101951ad6020829c86b3236c36a86b506b2242c9c8912f245644fc13a827d023e00e43e889270de2514c65c8fef07fa24bc45085ab12634554262492f86b244bc915913f0daa08e40e989fc924f242c35a835911b644bc13a87d1245644fc08f939104fa00e4a3d86d51c0218c445085ab094a40d4492c5a50b39242e46d916d0d6a0de4474ce010afd239e1ce866a86f3) (q (ReplayFast.packedGroup 6 0x3a642bc83d7004a1b4c2dc847f22be0a6438186990d4e107c0cb86fb10de00342fb823121ce42f487490e1032a03ec74f8489110201fe92a807e853305dc03683d7004a1b4c8af8fa9053108c65be86750462456a14cc5b904aa050c00e869911f214820bbc17707ae0094036857f0e2206540cb818f046608a42dc8f7b073a193401080ab0dae508425180e51a0a0a64215464d87ae00941ce889f00da16e423184cd039a406a298d1ed073905de1eb80250afe1c442988083010206440c4806d0b720f5c01281d71ef605dc231889f034e0e720bbc3d7004a01b42dc945f094e239445c84690e061a640a1817705aa0e02298c06d0b7214c4048808f20dd14c6036814f07ae00942bf8711001a16e4326846324a600dc44f84a70cb614c4140869d0d32132487d8f592226029415f86c3073a47b4349464d80da053c1eb80250b72517c7fc84a702860d34716817705aa19345a6840a8e231c949fb86891c96501446d46d78b7202ac76246bb8b72449c266930d094e0cc2357c28104b24ac2350d1270cd219bc0528e2a8c7306ac1e745e5a3d234322e8c4a7007105360a6841e8b0b06440ca9394883f12dc365841e829b16e40a68e8b096d15060a781430a4105360d7814c828706ac0a181d682bb05748a6453387622472290c89f0cd60b5401c414f829e453225bc4a91c2108c68798230885719ac334889d04f110a62fe921d2755107e2dc84a91d6a38d40d791b712710fee1df842a869b0d347c243d7a36a01b21ded10b0dae220a036c00d00d90dee227864686bf1064818860a84cf3a64294839b0521091616782f3015a029c32d808f1c5a3e44a218c6904ce07e6251866c83ab0b3c3a482f30cb6023c0568e2d1f2215bc394406d83aa009403681f90e4a0b3c25b92e5080a100c251892e83f301b40ea8025048a0d7c0fc86d30b6a0dec1858bfd0dee21bc43d91070fc20f941e983d7077a45e43a183270e9209ac4c78a4514a23f7c52543bd80da09141af81f903aa0dec18583d7004a1b4c2da83e507a60fec1de8bc087f7220c2bc8e2e87af075401286d30b6a0f941e98bfd0dee0b3c32d83d70e860c9c3a4944104d601644c78e2d17e22f8c163857917b50f96167865b26a24ccc1e686a110910f5e0128bb9077b50f44c7437b804a2d2c37b886f10f6441c3f082cf0616196c1bd8b9d16ba290410c8415083238b419380ad28810dee01282cf0cb61f841bd83bd07f62fb410c841507a610641e6832710910ef60128b5315562d021bdc3d716a907e61af81d5048a01b401282cf0616196c5fe86f710e221bc43c887b220e20f43f083bd03f20dec830898f10ae09ac1c1c2f3177a02b471641f983aa2ff437b8879107a21bc88388710f7e0b640fc838307ca2fb4713821911461aba1f2c86f220e0f9453b8fd914850f96437910710e220a40ea802507ca170428d91a50d9a27121f2cb6f116a22dc5468ff51c8a1a048c543838dee21ec3f0886f0f92441c43888170f7e0e0c1aa83e5175a2f444c48c9f1fea26b472289eb285a1a0433f85cf0ffd0f965b7853f19250e0e37b8871148e2a2454b8a79131e18ac28d86450a8107e601281f90706170475e8a6711050e0e1c18c18877b20a440b81d5004a2ff416783bd173a2e4c5ae8b7914822eac28d84150c5639821dec7e1004a0b3c32d830b077a0f5c1fd841507ca38b21fdca2d1fb228d21ebc2d9171224044828b43172e3fd472289eb285a1a0433f85d1240d0ef65aa8b4f16a61f3c5174383977214fc52d435f83aa0914036841f00490c7e7fa86d71c890b0e3158ba0848b0754012806d048716c439582cf0e0649e4361840a845f0b3c20541f9982e2edc29f8a5880db0754012822f03f219d4137806d05861bda036c1d5004a0564122826f10f61f8443c883d10e220a443781d5004a090c118831f01b2287c50a8a2500da2874315905b0b0a432218fcac115b62b8456c83510c561aea137c7250d1214cc72591c5080624ba122c87b0fc221e441e8aaf1426036455b4243a80a1a2475a86cb0d8a25841f141f9845e075401282430e4a1a2428786ad05462f0c2d8889f280a056423f82af077a0d2c15d83370aae069425184b908c224bc3e88e2d0a9215140fc8b87063e257a121c22f03aa00945e182c30cc219d43448bc302b21bd4438887710de205c3fd882107f508be0ea8243045e1bdc438887910f61efc41e87e1048a0d7c33a8b2b14562b9c55f8ad311e223cc6b1917904320d54830898f06a20c041eb804b0c8609bc2bc886515f22c5c8c6860f0a42170c871435f848a0754121822f0cea10a40ea86f710f61f841af8879107a21bc3e4910710e21efc2f2838320c2263c1a883550096190c1378741071a18e44d68e4513d60f64a168ff517da07c4271830301ee22c231ccadb15aa234456e8ebd114614942e48fa5061e218c7c645e595962854560843915910d7e556835f142510a62da8025248614a4214863d0bb725ac4b34383942e28845068a1e86bf2abc7bc8ab6869b0b547c84245848a0754121822f0dee21ec3f08879107a21c441488170cea0d341c1835f15ae2bfc7bc8a1a86bf25ec1af83d924d90d7e22a90e524da0d7c5f68a1e869b075401285ab09520d348a584c900b6118c31e853508510d360ea834d0049109e2dd915c869b1a9460042438db2) (ReplayFast.packedGroup 6 0x20fe70f8621856a4192087c4db092d04360dc81bd200e047c310410382061a6c8464103821239ac0818f21007a039c4cd8987285201e44c3908509c2043c83d8303021239ac03281031e42021c086903301ce1d2c4ea883f03c2401a4c3c9872116043c83d8303021239ac03281031e4200f408690330ac611ec84384dd1f76401c4ea92e0930f043c83d8303021239ac0818f21007a021c086903301ce261a53bc6f31cd527563a687590e96043c83d81091cd601940818f21007a021c086903301ce27548eb9081013a0b741e2907893ab138426e908511ca421a4cdc99b210a1384087907b0606042473581031e4200f404380e713aa29dc9224aa7810e39ac01e924494ef043481981e703ca07840f1908b2102401c7e58613273a100486549d5821a40cc4ea81e703c6422c501c5671f9527564cd908509c2043c83d8303021239ac0818f21007a021c07392449337043c83d8303021239ac0818f21007a021c086903301ce38a4845898789c6079c92247df9cd6422427e848b0f9b17ec841478f889e3c92353d1551ea51a5e7c08ed68bbb06bc16785dc8a8700345b9427f829a08e2038caab00e2341c67e827f1a261a9c2a1427f99fa09fc5538697195e2aac4c38c49001a2ea44cd86711a2223c45fd853f1d0e1f1419387912882025c7d846a795561a5c657827f154e261c6248a03059e2acc67485c11d922fec1b0841526be20bc86046979556341c0388aab0b6a261c7ab8d130da6312413f8aa7140633f410c86711a222acc1f28ce907a62e9a0e4c81f039217863c7879122ae1f7c53b83728bbb451c719427f84fe2aaa2b8ce071bde19b213fd11d15590526196835b0356494413f81488a1b1b3403983c10a9d13c616582d50bc101c64c38c4900e20f4c7d786a71a260f645fd896106c251cc34b857109e2143469c872b222217748298ffd0c1a06da353c07107a61cac2d88a531eb501c67d780710d122ab2038cd131a0e01c455386771a7232bc4da86d525f62ea4a088a4d0f9901c64ea832314061a9c19f8d07158201c42878ac480e313dc4c180710ae12b163958a03204e1a2c2a14ac18e36238c57b49d58e562b0465786d313a92b061be8aa7001a2ea409c89b51b7e064c6ac4987930e0fb450183ef15562b048aa8e0c9583261c0068ba9236a2a9c87e8bfb07e2344c37283d30cee1c2c44387bf1be22b024c3caab130e0acc68391350a852b0e16482f4958314fc65748e1836a2382555caab166d2ab68008d10886f19dc21b4aab8cea341a146c22f26660c8c1464a9b8dd21b846014869949e04e45eb464f89d23fb200bc54508c5001e270864f10d204f400b800726fa11da54cc2bb1d42193c1518e6a952f00e47698b3a8fab0c3c271925d0e0e1f522d9c039247616ca065cf5301964362546c20918e129de171841894b74ebc526c8170f7e2eb24b4ca4d18b6317c0ac8c6318ba25a4630867515d60b3c89a833f04d65104906898f069e2f149999443014e0e740fc90b694a30f4c4b04a4d801a2d82525c1151d8d09c61388078948f38b41e849cf92a610c49b246d781f2141a350c06b011a1364901467d9646086456f46238d321c0a2ebc67d139e33320eec6230b72184403080590dae132c0ee85d7113a224a311c61100ba01649868093047608ac311831d073a4cc2311c72b0c460aba308c259001a0a0214dd35f0d9a0a6a25bc5ad095212dc71a91b70d821b2c30886a0940b0efc5024a4588f63e8c58e84c490fb134443e4a438fc626e226fc7750fda155426f944502812906021807926e203c481b467d939e19f2306c01f0c190c46072929703f60c423d4c1ef0f5104c60988e9e945f421426f908a945b3b4401c4a27a84a228a424c94d1091289623d8fa3163a517a50bd1550991285614c8e5c942731fc2e08c66941b455426649db95462e9409c8cac93a712443a749c5859e4ccc20a83d3111e489a4d2caa9027232c24cdccaf02722a9a4cbc44f1cbd26265838139145125ee7189053089e1244754496b82b230524b1c0a70221206e1b0833f28824ccc9af82cf01460ffc473863d035623e471b80a905e5142606884a30a12155a12ec363052609749f78ff08dcf115437347d1a0563df2205c50f08161782373c46f0dce450c7f3881b0b7621143e8871c92c30d84999493980b2095a2d4c47b13a6132a232c5a908c923ce8aa88f323063dc2479d15501ca3ca42ab48f186c2100499948dda16e2ed246dc02f0071232e2da88dd0bc509e6473839d05a609e433448c3a6f63ad414789932196080c71544658a52119245ac1bb246d22c628a80a51c41219625190b690af12442ab457386c615ca424d1fd0aad1f4633b8a9a883f107c2f0472f86c22692394d2e309911c4616591388d7710248aa42138b6e054c10946a78d86226a34bc0df01c21a5a0bac17506ca3a540cd469d8e4a1a249fb83e30e3a08248aa464d8d9e33ba0bbc06d02ee02bc1eb802504530cfca2041778c9a01b41eb801d02ee0094289850f0b721a6c95f86bf0a6208a4215464d82ee144c285850f07ae00940368725222601cc3618c688a833ea414c834c8a6316e42a0417782ee0f5c012806d08171cac85282370afa50642dc889b0286053c35d86c30d7e148405285308533117c253945e846300747168933081505de0bb806d02a6)))) (q (q (ReplayFast.packedGroup 6 0x1f3673587a98026492a312c54d0006040c84486250ac6159c8428fcb0f5239ac731913116d20f0c80347a9a10a000c00980e7020e041483d903303c6131c17e87a1878241e20b1c1b9001a058a312d0810192034406787a1206631e483d83010c4a3c840828e6b007a021c00980e70ace1ea47e547a1a102153400980e703ca1e84735810720f60c042b18567210a131c7e547a1820615b484446258206422407e80ff1cd640cc2b6c5630f9a4212086c10d1f0d0b1607e8f21020a40cc70a8f8701ce033404d82c5037206f42c080538ada401a001c0030f4242143ef8f210c4a014c84181032112041c83d801310aa4234448880b0eb220fa42ac06b02064224269893b2102004c07388551c0e532c301854d0a02446c76a493b820a40cc083907b010e004c081908901ce0c04489c1e5233d215600985811226401c2cc9087200a153442a4913820a40cc1fc81170abd014e312810720f61f7c790810321121e8484284d30026039c02990652892387a029c6250fbe3c843d090850006004c06880cd01923684029885582b2041481981032112134c00980e72196180c280880b0eb238542afc1911f0d014e02a85650ace157c8d6923b00a6056496488550aee45cc4af46258fbe3c8408190890f42421426986251cd522067908e6b007a040c84484d30026039c30c87cd0eb6200c40685010c060de42c082c581ce033470a809b1dae0b123efc01301fa03fc73590332496040c84487a1210a134c00980e727791f362a685670e663f2a3d6c3d3081e475c211893a895f03f473590850026039c02180790e961d5490a8813020642243f68ed50a9a03fc819810120f6134c035801301ce254c28390870c060c4c803808903c2475c095900b2102423425790788f434e6c001c1032112034406680cf211613540018605206604145e48e6b0c4a3c8235ac56914c9189600981032112039c9de86f289af422c26b9087019a033c0688103211218148198bc91e42021c0828e6b00ca042c83d84d50026189416c82e105ba419483c89132662423432b8303206222042e592b31021189606680cf01a2040c844860520662f2479081051cd6004c9fe44d7820642243029033021641ec06680cf01a22f2479081051cd61354009843509ae21443ad875724021f8c39885bd0929135e00980cf05b20b8416e906520f24cc432b8497001720c44014003a116000c842800b1e42135c81985fb820a1e8226bc08700d6040c844801315ea17ec081908909aa135c735810720f60c0417e908120f21eb440588010eb21ad484384350c4a1f3235ac0e7019e199470f906526620b641e287df013d17ee84685fb20f6041c735810b2066004c081908910ea203430cc013106117ee043806b02064224009830321be2bd44069033242a041453b400b80064214845800b01fa39ac08190892116004c30c85fb2105186626a80431cdd17ee843808d01fe40cc080907b00d6040c84480130bf641e417e8af48bf7016c07e8103211217ec30c82ed0c21186673586b520c9002e00585fb8eaa204c00981032112135430c400b81fa39ac081800b2111000e08190892116135400185fb210e259479080fd1cd61eb44069215001712e40054965a116040c84484d512ca1d7c40987ac92cb422c00185fb210e110c06484d71cd6041c082907b20660c0c17e908d20f2199489d8e1f1c2a16ac8328f87212209648c84831a42a1bca3efc1bd200d17ee081908909aa004c3d6880d1016485440085fb20f604040838a771e4117ee081908906020bf484090790fbe17ec84147df9372160c3e6c3c5200d17ee06885fa80174dc484140038206422484584d500163c8407e80ff0f5a39ac81981032112004c0738065101a202490a80b7000601e23d6c0130206422430cc0e70a0d002e08190892116135400980e7010e002c7e5806703e21862005c1032112422c26a801301ce034406780c9001640cc08294d71cd641ec01e925700f11e8673584d7807a040c84484d5002639ba005c0870206422484584d50026033c26b854d0f421f8c05b80650002002c735810720f611ec84389e1092e0b6417082dd0cae419499890788f43004c081908901ce1e8226bd08b03ce021c081908909aa004c07384d70c311e86404850089af004c2b58964858b3e1c086908680270b14081908901a2135c06293cf210615342b585630fbe23947e5908b020e03f408290870ede019c83d8f21206620fc3ab87e3106202dca47801305fa195c382929320f1135e16280d1211a1f343d0908b0206422426b80e7091639ac08380fd020a41ec7909033107e18144f247a18206422426b82c501ce38a42ca9083210e122c0468e6b032a041c07e8189206641ec7908fcb107e0c0c03381e30f410b16081908901ce13f4842810701fa041403584d3090a41ec79090332106021c41f8759058a423418187630c43078c4c342c5820e41ec03581032112134c082903301fa3c84043883f0eae475c840875f10261f8c07387ad21160b148438ed70b02381c3019120858b041c83d8105206603f4790808723ae420421e84af20f20b14310498783123f2a3d6c10720f603f4790810321120414819883f0ebe204c26980e70c0a1412257c66528d10b1602387ad010e040c84480d105fa0b147dd80b70cae401c8458599095d) (q (ReplayFast.packedGroup 6 0x5441dc806d182631d44968a7280f7006c0c79033030a3f2c0f181910afe00f48418da1013250a484484e70ac61a6c35486b52116423483d812109c60c0c04d835b00f5026e2dc92be80f739ac0789451154e3c8202ec04301e2153403c874b0e9a1dd43f2885d002a1172029c56d10ea422a01ec03d003615fa01ec1910a9a014c8428e6b00f642240c28fcb007a063c819403d9cd612fc79084b1210e017426c843501d21dbc01e847925c2078c3a5846d0eea1f8c42e816f092e046c08e86e90c6619ec3ca403d9cd603a401e8b5880f715340299085031e40cc399807a80a7017c929801b80a642242a49083013214e42bc81911cd6010c9b8874d0fca006c22d9085086211ec843409989160644735407b830a3f2a030c2e10481017694186f280a7152484181911cd614e40c785792066014c7d1942880a703c402180790e961d343ba87e50036116c842842d002a139c241854d0ad621747e5404985b20b74170907903ba4192009c57712d1000e0c38fca800300043ef8f208003012484580032066040c844860509aa004c07380870a02202c404880f0eb21e74029822301360004023803d016e419473582ad20f60ca404f405380c23e1c001903300ba03340dc81bd00a5018608190890092422c00190330c0a135400980e7008a07048c3809a8007012484580d1019a033c5e4810b1e4241ec0018f8700c21e1403d842f200e07b40df8117034101ee030875b019a033c0688bc91e420414735803d01ce0272030c0cd019e03445e48f21020a1864735400380ba012484581cb200e07b400180cd019e03445e48f21010e0414735803d021641ec08190890092422c26a80130a3a0c0417e87a1210101762c0806100f6401c04c8f21037a06fc8198f87020a042c083805d057d041e001858100c201ec80380991e4206fc7c381210092148c0b140998092000c2c0807b0a46401c03081b901fe40cc0dd8f8702420d6ca28407b82064224024908b09aa000c1e19081078e07cc83c807b1e4203f408080ff1cd641ec8198ed90c0a103c3ce81ce80f7000c1e19081078e41e4024908b03e6040c84484d501ce01ec83d81071cd6019430c94d080f7000c1e3907901160f0c84083070092422c0f981032112039c04c8e6b020a40cc302807b081e089204cc1032112012484584d5002600f4130406182064224024908b0026039c0308f21010e04348198105021639ac83d8065007a046409381871f9606047389007085e04a404c90811c2e1d5a0c0c8310f0904a61e18002824f012426b90852116000c0f681f103e6401c7e59081073e4e7a08cc10d2066018479080490bf6422a086c0492116079c08190890c0a039c10f807b8092422c081908900260a943cf406182064224024908b09aa000c00980e701fa040407f8e6b20f640cc032860500c201ec840840f04461eb43cb407b83ce3bfc2a685d510661e7c10f406182064224024908b01fe40cc30280fd01ce3f2c38b879b242a1f32024c0030026040c84480e700920184819818100f6420c1428e6b1482010c3a5874d0ea21e043ac879d0252401c0868e5b242e087c790860302020de483d8581081e068c8408119024d043603d90830026040c03082851cd629043aa88130ea21e7400180492066060484480e7021a3c84080907b058a0de430190df044a423420794cb21010b160868f2100c240cc094900703763e1c02b8003024201ec8418285095e004c0818e6b14821d2c3f18363211203242c089b9210e110c1ae8ee528a104a603d90830026040c03082851cd629043a587e306c6000c84480cd025206dc72782c4821b01ec8418013020601841428e6b14821d2c3f183632066000c84480cd037a04348039087025206dc2c089b8850b018481980fd1e420a140e0855e850b01ec8418103211203f4790810720f6000c0248061206606040098e5b0eae1d7c3c08813112242341e08eff0786532c7e58285200d0f06083836300c2004c132436380f6040c7fc407b80f6020c7354265a0f640cc840842324e106060f281e32102049e77f8fca821b0704086407b80c240cc0938fcb03c601d40328003020642240738e29210a134c440810120f61ea490a900b20f209940c0808d0112421c803812900f50606001807500c240cc71490851102040483d8065024e3f2c0f181032112134c07387a9242a402c83c8181078242020c0c07500c240cc71490851102040483d81032112134c03291d70e961f32093c07500ca018481980490006004c081908901ce033477f8127030242041b181851f0e00fc7148079210a1d2c2698881020201ec83d9087011a475a030c6252106032406880cf18f241ec0668bc91e42041473580130de61d343ac80030d921b3c6d093fd1c3e0b6483280611605189606480d1019e31e483d80cd17923c840828e6b00061b243678013020642246d08625200e39449fe81bf05b20b847c3906500ba2c0a312c0cd019e03445e48f21020642240648c7920f604147358049085e21443ab87e30c2e0de418982c58b020b12217c0030d9a1b243678da105ba20fa162c9b9210d012621780490ac64212024c625210603f47908049020642242a68ed50fde20043ac82c4885f15343129083020642247358563210a010c21746258206422431284d31c52421241fd11520f1) (ReplayFast.packedGroup 6 0x3a4844809b013e06ec803820302b2000c84385f70bfe160427b8ed701da179204dc57d0135027e07480451e42422407c80490c42000c843939b210a1364035820d011a040c8038203013e13dc846815106063eb204fc08f01f201d40019087086a1364035808d0002039417d876b018e1fdc3ce8477013e2a647d6907a82070624844801b1f0e3f2c08a80750006421c26c806b0986040c53780ed1a3a42041328e65276a41e2081c19d0036075a076c003210e01ac046908d153240c483d404580363e1c0e0804481d301240c4807b897e040a024c003210e4e6c842843509b201ec23b80ed009203c407b907b0d462a62024c0ed09d2000c843939b210a136421a803d210603a402487990eee1d3400d8f87009a01ac046800100f239ac310876305f606247e5811502d6041404780e50c9e080c840900707aa484a082c03d00363e1c841804d0006421c9cd908509b210d407480490e9a01e473581890207043479040ed8006421c9cd908509b210d401e80e90092202c84480f912a503a6001861325f101ee01e8003210e4e6c842843509b21fbc900880d0092180c30986d7211101264008003210e12542c081590bed00f69cd90850006421c00d8f870a9a159c39880ed1f95005685385f68007000c074807a800700f479080032066006c7c381c1008a0054841804d020a012473540e9800640cc01e8f2100363e1c0e0804508f604643bb8759020500f625a9089000640cc08e908b0c0a135407c803d01d24aa201ec03d024d047601e85952109030e033809d80ca3f2c0c48e6a807b000c81984b521120054841809d200e02240f0811d025200f4061809500020bec072820921020c3c1838301211a41ec33282eb124e0b5a094c01b0006027425d81d6823b1214269806b2341027601e80c3096a422400a9083090a134c001903301f212ec04a80011b42080c07282fb0e061854189854d0ace3f2c0f184c6807b12d48448015210612142698003206603e484586050a02203401e9201013a39aa061c4b521120054841848509a6000c81980f900363e1c27784a12116030c0f38605043e14040dc81bb1012401c26f8fd51f9503b6899934081871e5c0748127002a420c3cd921526e239ac900908b013b02dc76a400381863c8425a9089013a049c00184d3013a03b400a9083032a39ac9b8874b0eea485407a806500020504845861706260c8480382fb011207a490140ed80363e1c08a8002813b005484180e90e964dc404e40e98a9a005484187ed0eea3b5484285630232422a061c19501da153404b808700363e1c0008e6b01d204740df9007018613b422185630ad62e1c8458fcb05f604540f8876109c651ac84640c39cd6153400a908300363e1c842942904e21d2c3f68775259e030c517921f1405047673580e900363e1c00a9083009a0474024d42900910476076801b1f0e0054841804d025103b600a819501da11eca1440ed803600547c380ed200e06fc0ca8e6b2106013402440ed810e006c7c381871f9604540f5908b03e2047444982fb08f6421451785550ec203a407681639cd6054615d907a823b061c7e581eb2116006c7c38115002a420c844811d024f11ec842411d890a134c077c1410aaa1dfc3fb92ce802b006c7c384b91e42005423d90850962422402280ef038206fc8199007032a39ac27e82710e96061c7e584df03d6422a08dc01f06d24d7c0584045a11203bc00d8f87008a046c08e854d032a40cc0c48fcb024e4d02094c56321160464093d3770eed04860ca9032823b046c00d8f87032a40cc0c48fcb022a078c17784930ff9046e00d8f87008a39ac02490891cd6394484180ef09fa38a484593c50eb61de458e811980363e1c2a6856b27523f2a00ac8e5002a12c48444015823200547354119a10a0464077801b1f0e011403c875510261e0a00ac4b91e42046484284d30a9a006c7c38195031240cc7e58e1503c600543ab411989f6153400d8f8709fa12e40ca8f212066062470a8fcb0eb61de49a0410d80363e1c0e080451f9604540f1810d0a9a04643b8813f0a720e14177411980363e1c3ad8e14821b006c7c3934127121dda082c01b1f0e124425884b50206420c790875b0eba1d6404380eb0ef21e740869007020a062488b8fcb0a9a4d02086c01b1f0e13ec08b8b7507f239f45b48986820b006c7c3810504061664a6e854d0ace041e9a08fca820b4214035801b1f0e00048458a2f03ce02dc3b1921f05f63f2c0ff901e8207006c7c384b5019b3854790409f862e0c8c83d908101ee4a1a04dd08905760ad404d908512d202dc84580cd0c06134c832907b01f600042838811101e1eec3ce83a1013e38ac83c40cd8e561ab205bc555130d026e04d843b016e015423140b7a11211ec8438e6b01ea006c7c3803f0c06448492c880c813f006c7c3820703fa080c7e59033200e06ec38b409d832a39aa04dc47b25f102669b8925510f901fe971907a80f71654845401b803636844da405d9b421eba029d08d060641ea024c6f301d24b9a00ac7ed0eea11d400a816c807b03e403f401b807a420c00d8da10afe063c2a68191030a40cc7358fcb01e2010c03d807900ba1d2c3aa877510263b7c42e8b6900a60dfc08990072112026404d81b903a607449718f2120f60124430409b9bfe19148324099825e))) (q (ReplayFast.packedGroup 6 0x26c22484a50942166404a85ab0066007c1b48fc323da0f3c63887650592029c17c8a0d00921bf439687250e56406c15586f104e9026e2d58a49013616ac69d8a490b3a1b0429a809d015a236a04ec5ab236e3d4c3948ac322a9026e559800d031902660d785ad2946222c0fa87250d860cfc2f78ecf0c6a31a4721838f0d5901fe2f48e4080fb08649a386fb07a63e5443c407b880e1c9435686bb28c901e62039353081224c202ec51b02a9014e36d80dd0ca5013601b80230501012682f8ea6807b328c00d81771939006e7488ca321fa306400d8aff131623c41678961194a0f4c8c9910b10f619dc3f0866d08220c9ca2080a710c9006e33a8c9c801716b42ee4003a1fa0f5a000c03d1cd600040019087011a006c7c3800b210601242a6804d2116136c02e848b211215ac7e5811503e2014c354876101e641ea02ec04d2116012400d8f87007a39ac01f800125a60462026c0490ac60002024c0010902002c841803d1cd60004001908709ce13cc844908b09164dc404c89690e9616f4521400b80363e1c01e8e6b007e0004024908901ea002c714908b248e0462005cb1d000300048198187007a002a022c4f70e36483a005cfcb210a000c843801b1f0e39ac01f800b009a0114398404d809a012427e400b809a39ac7e58003210e421426c8001206615342aa908b03fa185c00584fd08de449492785810e0a1a6c0298ed7211a498c402400b80363e1c01f8003210e421426c800b211203d49df400ba10a00048198003210e44942c084bf1dae002c790404d80363e1c735803f1f9604540019087210a13640009033210650a4077804d2116153402e9089224a160476b8803242a01f202ec003210e4dc407a87551026254a026c04d259e01163f987f722621d540b3921e807b0484000c0c3007a0004844860501f2000c84384db03ce02349338001008a3c8402e9083007a422430280f90006421c26d81e700f23f2c03d809b00fe4234181830920f641e430e81b908d5026e00090850136062427e409b8006421c21a92152402000484480f900363e1c23980e9235e39aa03fc43b0ad633ea03dc001007a422430280f90006421c406912080f3006c7c3811500ba420c000803d2112181407c8003210e136c282880d0ef24d040a0854d163a421202ec001007a422430280f90006421c26d81e7011a006c7c38431013239ac02e8485210a062415d8fcb20f6019c530908d279e04643bf881322410176006804d089e03e4280880d101e1fac3ce845b043e04e497c8b648003014c01e81e70006421c00d8f8700fe000479080eb1c2a0bbc3ad87570b7a1de405f9341013900060298001007a079c001908700363e1c02e908501361a8403c8779016e50a202ec05d0a72014c00190870002420c218801b1f0e013401e84db03ce02346d080ed0a9a15ac08c8fcb0eee44c403381151002031c39d87ff01e241ec735833700f501e6029801b1f0e0004841804d007a079c001908701361a84900921500f101fe02e85390006421c0009083086200f426d8103210a4f7c03f407980f21cc40748e6a8207000c84384db1b4203b408c93df0eed03b63d7857e80ff014c0019087007a136c0f3808d00d6026c3b1405d80363e1c0009083009a00f4001908700ba401c08b81bb0b0603b409f405d80ba01fa05bc189016e041a04dc0f101ee058a03fc01b1f0e368404d80e103fe3f2c08a87fd1e42130408180f700fd040e00d8f87022a014c0019087007a136c0f3808d0ec215342aa84812109026e048805300363e1c0009083009a000c843803d09b6079c0468103020a0434089809b1cd6019490192150ef201e4a1484e70232120204dc09b1e42014c0019087007a136c0f3808d031201448aa8fcb05b20ccc03391f720f5044e07b8215042e4e3c83d410d820600040828a79021a03dc10d907b06922952086c0010186014c0019087210610c400d8f87009a00f426d81e7011a480c3b18771100204fc0898739036d026e0298003210e00f426d81e7011a006c7c380eb0186026a082c01b226e151a081c001007a000c00d81050206225c82586cb0a4e0954a0d81890e4a1a7c4208669004a055a082c05300363e1c0009083009a000c843803d09b6079c0468e6b01e24912081c50b0122014c0019087007a136c046801b1f0e06247e58efb022a41ec2bf854d0ffd03b6705856081d302dc01e407b8492000c84382ad20ca093483c82eb05ae195c24b40538d521a6c029400180f6062473580e9200e07fc04880f100363e1c01f8003210e00f426d81e7011a000492282fb01ca13ac84683030d5241ea074ce6b00363e1c001908720ee00f204dd3890ec500f68458003210e023400d8f872736421403584d9086a00f404d9089008a13f407c8f210c420aec15a818920f641947e5804b022a03a48408d1d211a0c0c8f287ff23aa1bac237855306ae093c495876881d3000c84380cd811a027e43691d70f69026e01e908b0006421c9cd908509b201ac046801b1f0e368402494290c421aa434d907b211a03dc18187630eb238547f98f20809312f46d092be807b422c00d8f87009200f4735803f01e201e43a68759013612fc066409ba11642249cd908500363e1c01e8e6b007e03c403c87551026000c84384d90a0500f601e939b210a006c7c380750c42) (q (ReplayFast.packedGroup 6 0x241c07485b9015e2e5419f82f90c5605dc135807881d32d545cd86db120e1bdc43d87e1172a01b437784071eca039e1f190110d3901e620386ef0c8e19c422781830d120f8c34e80790812128c3b240dd956e19d45ca40d1866a2b0a066d1130d7e10aa065d241112d030e713803c816f1b7437a8877108a1fec43888430c5611bc5d090f50c8e3b6c85d848e81431a1c2a340318b4e1c9c2f880a1016e4c04a0b8030817f2b4455e8b07124a28a205bc0a1017e02da050c00d0cc2177c2d380a107ed02fea0b868f02e102de00686610bbe169c70180a18d8e4d5204ec0151fc1026e72990b7004901be87e8bfe809b00345b5403f86c20eba018c5151f1d0086300926f0d59007e4348b48802b007c006804d006200fc01083611f3600542cc818c802b001c2d580150d4a1312026c015003e001c395827f0b561c9492184a9009a259c8db852f0b4900fe003801f0e5a2262018c00d002a007c003872b04fe01bc12f40158b56001c39587252486005422f85290bb60034681846100de007c13f86a50aae15e48654015803e001c395827f0b561c9492186fd002a12a401f804d05aa027425f805b0aae40d48658993036a0f1c2b285b2802b001c00f872d0e5616ac3929243006246dc050801500b602dc2644015806216ac003872b0e4a490c00f809b0e5a09fc37e86a50aae118c06880370a6a110451e80151eba4b0c01240b7a2aa22f444c40a18b56001c018872b003e09fc05086a50aae2cd423140a180b61a942644031801a007c003872d094a01bc0c6802113fe00c47cd409d8b56001c3958725248612a401f91b709920b4c8aa409b8066056a037c0070e561c9439686fd003e06342d592430952128425289ff00de14bc2f684a9094a27fc71690ef0de22442037c2ab1c5a0f2a026c5ab000e1cac3929243095200fc8ae91b705aa1a7c593839c800f007c003804d0b5609fc0d784b70141013600385ab25fa007c04d84a9007e18440268f7300dd026e00385ab25fa007c026809b013a27fc050c7030d8644fa04ec01f000e16ac97e804d20be01be0378ea70989026e2d592fd031a3a2c2ce406f9d4e24e4265403b84322b5a003c007007600fe2d584a9207e1df420d841d0cde19b447081b30d961a341ce91550b3a0284065403b803e001c01f803b0b5601bc6f89363069246dca0e86c320b20f241f688f280df001c01d806f004a026a037c01f007e16ac1b080b7013a17c420084070dde01bc9f289d726a6455432e8e3b036a3e3c26484c508be028401c91b924f9027600f803f0b560274287850b0a261aa434d9243216e275c0d9829522a90276264809d0aad02de1b0801f007e16ac36092dd232a16741e488bd008a45547fd86ac807f06bc01f8630813b0404940409b803e3d7201dc0070b564bf400f8095094212940c68599007e4d8c04e803b0042026c523409d831a025436483d10137082477d80450d5a144c85b8898807716ac00392fd031a166401d803f8d860f3a01dc44b0b564bf40c68449003e4d8c368803186c22262003c007095216ac0188e8d0942024c00f87030d863e6c1e591ed05a2455401d871b1c3900ee2d580070952007c01887031d1a12843618f9b05a2024c8f6915525263872018c5990e061b540c640078b561c0c04985ab0b021b0436186bd232a16740038f530996143c285851322aa00c43f88e2b05f610cc927854d223200ec6c88dbd1b6e367c6da824b0d2e04f201dc03b1b5234f46d38d8f1dae468c70f403b807600fc7d98d44807f092c01f87a30f6e04f439f8d4c807f20043ac8ed71c3e351a01dcd9d1b32365c2708ec0800f1b0498a83c50b56167470891950d7a1b0c049801f00a200fc287850b0a26095c8aa84bf00621fc47158023007610cc92780071236091a003c54d08fa001c6c68d831af63614a618d7c800f11f404d8db31b7a349c6cf8db5090e001a04dc09b1b9e34bc6f28ddf1b4e079404684dd0b2d026e07b809d013634842e68d98813b34b46ee8dd71b9a3694270808d03ca165a04dc0f7013637ac2e68d36813701aca6184e11b5203346d1403f8d82384436986d5262a06d4a28801f00a20f142d580930b02155c26280cf01ce040407f80a10d5a031404d865705aa00e4216803f013a02dc03280771aaa357c6ac8d611aba1224180808d09a2244a05bcd331a4e34ac6988d2f011a1344035809e813b1d2c3a987e30f76126c6db886d1ba100fe6a88d1f1b0e36246c2803f053a235424d409b8da6503c16b401f8b56026c00f91b7013a0ba4185833f016e0be417880a7059238ac8aa86ac816f007c2d5809d0e060ba41858ab3236e026c13580b705920bb435340b7867e1b0c18585bb05ea0f2405383d313061ab427d850f0a1642dc7298c6901d1027606186fd003e16ac392872b2486027405391b7013602fc7cf876505e202bc05680b71c7600540da80dd1c6d03a6012807115361bb45d791f3110e2e6c9f68bee81bb1bf42d58699257e0a7c262832508be0f0c2b293cc817f0cfc2d587250e56490c37e801f013a02b405b809b01860bc45c19307036a02fc71b40c3803e16ac392872b24861bf404e80ad016e06d48db80a705960b2401c915501ca2e6498380bf88be15fa05bd3150d9e395c81a401f867e007c25280951c6e012617c82f1015a0b2c01c401f8952) (ReplayFast.packedGroup 6 0x26c20e9c00f0df621c44148089011a4c8400a89c2839f073c43881be839f20a42d88089011a00544e189fd26421b4c4cc41cb93d2003c0e5884f10e61bea0e5c1cb0b2602340458f1113f1072e2c981bf10e2213400781bd081a0094046808b13d218cc200914f0cbd06f600781bd2356164a0dec1bd002a21c4414800f00061cb4044808d137a4c8482f89908387022404688fb264223fa0dec00f0386253c0bb867511a206f445780851035070e4ac8671129d06fe37d800e837b003447b8089002a25143e1893d0b6a1b4c00789fd0af22524864893e836b003446741018cea004a07ec00d11f502f60428ab28023003403c400f801e256c00888cd01fa2774995878b22c6005405e89c681fb03f400a89c681fb00444668089010e03f441787930afa267499e81b4802300440428089010e022c05789f10ce2281c16782f31dea196c8e040fd81120234990899d0aee3a144d940bd8112023491b9321136615e44ce40bba1a2411c20790b881730214072837f0112022c535900d179203f408083950726216a059c5ad03b2148c0fe8464801f27c40078671140d003e007801191da19d44f8400f867202240468087002a271c6f8899d264220bc3c9800f001a0fc448c933d0e2a2332007c1b5011a022400a89dd138e37c44ce9321105a223450881bd016626cc07689350dca1c2497483d3105e1e4c415851b010e4cf442588cd046a02e4459808701120234990882f0f264cf44668011001e23b411c86750176195c31d8858817702f405d8a3681730054044808d138e37c44ce9321142202cc4d980ed126a20ac28d884b0c5627c2059c9dd002a06f40468089138e37c44ce9321105220e441787931056208c40c851b081a02cc00880bd0172021c4ca86e31f9a450c81790d30ab20a5c09784850776246499e821d0f3648043bc847710be192442541bd802a27744e385bb0b7a17044d9909b142106d600689188367068c25c88ad05e5068e16788f505361c4c33641a1a19243e40ce8491053506061ad828c820f464c2e2886f1042282c441830f0ab2041c84b817188ce39b20b7c89d22a905862dc945f099a02ac0b0416d8386209c8ba416ba65622aa0b3d23f05f1055e0ab803882c738c435488c482c302542e8415d8e2208e20adcd570e05055e12d82590c5a45020aac46300b60be20a8c2f10161052615c81a482831bbc445840110a6298c1018a3b0e3d04fe7b59126827b1c9c2f38721167104a67c780e50e3e0c54356403b807a00ec50d41278356196c88988f91f221c4c3354121916a434a031ca5f025e018c1359392823b19c400941198dba1bd443c883d26ce282c2e288630d0219fc8d08606822f4e1c13f41139fae45ba086c02d0291005e21f8016820f1b747b141058b621422081c63f0e5d03e69ed88e681eb12dc0a640ef876e15ca076c3b50f6500be019802e81c7024c499404786460582009cc7f18fa1b649058013181a0ee45b380e3178e0d44023872d06e237d41a483fa81c7004c87e8c0c8027011c6288c7f00262f1c1b0801501c6319c63e91a52325038e63f801518ce284c2e780ef18dd004e009897501ea038c2dd80f9138203b44ef86bf045608ec13c40f981ea011c63f8e0113be2d9c6fa820d1c2503d663780e3002a284a071cc7f00262bc4a4482e3001a43c45b3404798fa004c6f88c0d18fe25bc4ba89730db2464c437887910f6441c41e87e1002a319c69c8c6f1d7a284c33b870d1382227c1e983dd06be083410c8a6d02ba0d32009cc7d01c630341a1872d18fe464c009825518a2190436180f50b76011c637823d1c460fb41f78b1281eb21bc8838c7f235246941e9863518cd004e63f80e3181a464c43887bf07722d9c0098bc722de37c46fa40ed9136011c63740e380262f1c4ba8c7f02b210341ec8c7d004a0b3c0768c6f218e25a407a822f26be510c06780e30d1a0cd406888e7059a1d2402c86cb0d8a18f475b88e1024a49aa07ac40d002631f40128c7f178e1b341ad933716ce19dca1e83a481db056420682430049004e87e8c0d06c231f400990ff01d9004e63f8c7d0db21bdc076887110de0f4c414910728e60674009872b18de31ec63f801518ce284c2c586591d79004e07683d328e6067463f86d90dee21c44148013002a417c6378c6720ea3142023cc7f0b8a25a42dd8e411425004e63f8975008e226c00986bf22163dbc0768677041a14c44e04047808e0054633404798fe0d8436c86f7058e25a407a83cb008e0f2207ac3610db21bdc43d87e107a60ff41ff910b082219dc193872b16261ab2023c6f114da31fc2c086d90dee21c441488170f7e1e344b78973033a0f147ea857718a24c841d38b671bea0d5499e837322fa297c02384310fcd004e63f83610db21bdc1e9863501ea319c8d28c5100260b1c63f40f587a631fc1b0863518ce173c077c57b12d103b663f88830b76248c60680ed18de31fc2fa8f6e81db16ec63f86d9218e284c4b48e4114da08649a440eb973601e48da8b9521fa01b206ed0b712c1017640b882900b901e65cb8b9b00f205dc5ca407980f23cfc0c1407980f22e6c7f2887b0fc221bc8838b9d0dc22d5406e82d912022414075910b23524d24208867f0d024622075ca5101b903a672587250d120f8c8e281610eca1a7203ccb9b0db61bdc438884301ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec43d87e110f220f416c8207185626ac2be8cc1043245e48c6860f083207cc26a80fb0602040a0f0cff51c8a138c1ec83510fc21f1c3a3841108263a4c8a280f703ce0782108cb110cea331a103c0710006331a09fc0fb09aa04fa07ccc1b01f205dc61040f99d5a308480486fb10de441c07c803d183a28044b0801518460f4c7ef8c1681f3307460d862b201230840068b4f040e1a141a88bb30df621c442186470ce2113c60f89b5223e0b3c35f80a7146603e2103cc1b04d6402416c867116f6307a101c3e90fa604fa0e6c2b119f104660e6861a800b001408c409f800a027a100c005258107fe002918a83fb00148e941f7800a2d1a0fac00523ad04ae002812a83db001492241eb800a40c20f4c0051fb9079600289be83c3001448b41dd800a1ffa0e9c00521d9073e002926683970014a2b41bf800a47920dec0050ec106d6002919e8363001439a41a1800a1daa063c005018d05ae002876282970014901413f800a48b2092c0050e6d040e00291f681fb001443f40cf88c20ec205ec49125e502ee3388a8e8173028464a40b795fa19d464a40b1951e389c64b40a19c4e2a2a046c6751715022e6368cf1011a2c840458cea811b19d4673408b800a02341bf800d17261bec43b884510e21efc4e5808b1526389c1aa8c9b0af232f4673846f058602c476d830d08ae114c129873c81170cfc04683b719ce022c0588c9b089e084c0a98f25272a38c4a1784e519060282046c08d19cd02c6058808b193633c42bc8cbd016e33aa058c37f011b05dc678408b99e214e4046800d011502360468cdf0cea2c8437d80af10e23bc442187bf102e1ac435c80b11726018c322920c816338f40bb408d8a7219d42468b208117326c5498b93027238946784089a0d2198c16f906c810f32ac6728ba302262fda042c515014e04fa02bd333059e0f4c20a877280a701744bd883926b5003e10885cb0c110016007800510e21bea01ac24503a900160df800d006a00144678675121900d600280bd10521e340e581bd081a003c0068d3900f205ac2bc800b11fa068447f4005836a0dac05e81cb010e022c002803508c21abc30884b905663cb201ac0bd0f7e00141358373025e0dbc35c81b5112e00d2002c0bd0b6a072c0da87bf000a11844f78053095200d64148089011a00d2029c5b50f7e11844f78829011202342f18057112e00d607e86750b1a2362002c0850f7e02f40e181cb036a1b4c0028037006a14ac253863d08be113429988cb0ad22892002c0850f7e02f40e185b5036a20a43c688430396195c044808d010e02ec35b86b906a2014c16a83b1016200642278291017200141b686471e363bcc4de8665078a163c78f87d51e3102e62da80850396014c16a80190112023409284b91eda0db480140b1810a070c029808503960b540a3405386a21adc0428103017202c4535811f00a600e205cc1cb010a0224046808b201e19bc08f88f88163072c04284a30362014c01c814b023e02c48de83d1019e02e20d8c1cf001d040e35b85b5010a040c0d884b900a600620e7c177125106c6046808b20d60db47c94103810e022c78a836d0009014e00781cb010a00cc5f3863f0a420a0c2c9867700a502ee05e886f220e072c04280bb0d9614b41d8852105aa19dc08181cb037a003c0bb89291fea153c4fc40bb817a1efc1b8812f010a070c2da81b50f1a072c2a581cf05aa00e40d884b901760784092c08503960b5401c84b9017616d436983c5035604940e981dd0d8a0a9c1d641dd8396188c33440bb837a0224046901528aa0f140d5861d017506c604281cb05aa00e416987bf001e0a440e186d30112023404381dd1e8e3bdc3328667094623941e281ab036204947a686d101ca3d1482f8f411dd61c3c7a587070aaa07940bb89f9165e269a0f2ce05115226da0eec08503960b543df8371025e070c0ee81e18316257a0eec08503960b5401c878d03560edc0e9c1bd001e05dc45f857d265627420e7c0bd0b6a1efc0de8371025e152c04281c3036a1b4c43781cb081a021c04581cf1e5a29ac0e981ab024e0d341cb891c83a7072c043808d01163ccc25187bf037a0dc409785b50a9602140e188e5052212c45358f2d03a623e401c81b704d208040fb82a11e5e3c142078f2a83a7022c0438a6b1faa3ba47988f351e5a06c40e981971e09074e04580871e5a074c2a685551e6e15f42fc41d3810e022c39982bd1bf1073e0e5800f010a0224046808b097212fc807866f2166515431488f92076164c1ac81ab024a1b6c85780511fa61d0474085530e65070e367834f06e204bc74c839b1c5906d60de80bd10f61f843df81cb010a0b3c32d83830396417c2da81bd059e1034046808b04d60dcc1b7812f069e4d7c999944307a6104c208820d064e4e54a2091370a9612e485583b7034503f6044808d0b1a26f205ec1cb010a06d405e8ab3132202f40da887b0fc2261407e88290f7e022404681cf04d63d3c1b740bd836a20a43c681cb01120234043808b264202f400681c3267a0b3c45b80af285e0ae479641cf8396003c0de8bcb02ed02f605e81ca836b074c0e781d30cea06d4046808910524c8446c878d0396021c99e80f5114d074e4148089011a264499080151379073e33a88d68397072c338800f039e276437d88711052074c4cc8579002a) (q (ReplayFast.packedGroup 6 0x3946a5411d830e36046e4811d045a036c287800f03ce04046d880f300ca1c0437e86d30afe06142b5817b2542056c6e184871b8212c40a691551b8a385417d93dd0ead061e0c3811d81b608b408e80431b9204046b58db103e21a6c6e5830309c604046d880f303d9047608e8469045a04043698db11b824c1421d8ea71a7e01846c9411d823a036a116c0db023a517469a80db0a9a346c69481f100ce040469381970326347c68c921f0ef21a6c69b81eb89c604aa06dc1eb1a5207ac06d818b1a3507ae08086fd0d5a036c116823b0ad6062c0f5423b9ae211a400780c5091635b2116c0db02021bf435687010da64f3c1168d1b0afe061c313422d801e1c0437e86d30afe189c0c38d71091235ba06dc1010dfa1ab4007822d279e08f406d87010dfa1b4c11d423d845a1c0437e86d31a5208ee2bf81970c4d08be6ea8dd9091234b2116c7010202059423488e50dfa1ab406284c482df0bfc0b78d22845704049cb80fb1a4d088e36993731955085e1538dc684034eb46cd41eb81b6003a0ecc665134106d61818fb282df0a9c6944159820236d46e78d8507563512020c0411a5a013c6904101857604020a6cdc1097e34fa08ec6d30a1e15fa020c04300823652085c10b048d040615c87011a521aa46e3800f091612246e08dc311ca4c1426440e589ba21aa060c0c1001d036e6e380c18912370a029c5c100a502a60978c048147170428d892a809b078c1004013814602a44b08361216e4d7c86b81ab11f1003e02680c1001e004c06d86fb10e219c40728a71149a15f462a40db801a3962007c013018201340ac800d0df621c44378879220e20f43fa867112f231cc643818301b629c45268c550af225a486385c51dba4d9c007860713ee0c3c10b81b481b700340c186fb10e2205c3df8843015e036c62a8e2502de404a06dc159190e25e42bc8969000a3202060c04d01b60134080811d029a03040ec81eb044628620f5c04d020204740a680c10df6076443881eb044725841e9910b0cee3eba0f5c00d00262ac4526857d15d10766009804d0db21bec43d87e110f220f4437910702b207644698aef15aa28648bc8d63043200541ee8aed1d7a07ac30541d9809a1bec438800d03b2088c0758a4d007a15e41b0801512d20b1c6324223809a1bec437910710f60d841678961082a0f4c6078fdf077a30220ecc01512c229a468440c182b2013408e8a7500261bec438800d0182293462c8579029a25ac43d87e110f220f42be89690dba260463b821922f246346b1860f03e6170c18080fb0369053602680030025047608080e5023a44740a6416f8a76018a0a6c04d0df621e441e88711052205c0ac8af915d22bbc13f8aed027b146c2e08b8e823b01340ac80130df621bc883800306c2053400e810507a60ffc1fe915505323ea4071907f15f22bbc5798fdf15d904161e583c90a82069c0b740e580260df4205404d809a43f400984b301ca34e424680e51a72315c0ac8c89002601340068c1316d629cc52687db110e25c43958361059e25845de8071117a28cc1e986e116261c2c33b82ae81cb01346098361002a31ac63a80e514e624840ac8013191217044b8805780ae1b8403840e5924201344bf881b023a3212026c04d027a2f340ac8c890dca0054635835101ca041462b851b0e821ef429f91b514e504f6009862b00e104166f880e5979a05646448c131242004c00a8c6b01ca31d42e090f10ce209ac89a8c8481cb24840ac80130ce2090c64240db82ee004a05dc085044a0efc2124085810a01f46584085801a060c03e822519fe312c5548219149a1c943ed883908260f4c7ce407d801a076437d88710f7e205c06d807d010a02ec5d68182817719c406d4085813201f406d81d904461bec4388817044a1c943388aa502b2439437380bb0bd62a1a03ec0db03b2026482e821d010a03e401e822500f9036e04c800d01b629ec09e8b7281b70214006809903b2088c11580e511822a747dc8725067e01ec0ac81050cee036c2f58a8281cb021404c82251c4e0392115c37703050766042826f0afd050607580c3152904f610e8085044a030c713807d01f1039610e800d01d628e45ab807d8e4a01f2066c3672291026604c8223044a237c39286890e3a0f8c1049405010a16e4889869d019a029435f810b0a9e0f140ec409994020394042821d0e4a0264082c40117be0502073c8e30c5d039611c8085844a021497b8223280a04a2042d419080e454411292f7010a16fc072840722a200c449788b0810b08741128085020a1bec43d87e1080e506409e80f901ce3f4209ed419020a021409e82251f2e101c37d887b0fc2087407388c914b904f610e8105044a101ca0c86fb10f61f8400680851c4e3c2c0738aaf0cea2d5a082c085044a088c7248105025316c439386890a1e48a409e834b0251021611593e50456101c11292f712ee4544018808501c908ae393822504461a24529871c844b3ddc35e8e3884470874012421f8d8a4ce2044d06901120b6c79c41dd822a077210ed1b5043905567538154843b1e9c1d982b3001a37c4116827d11d23c2c5668f97135e3f420dec1f10379084e28584f88423005404e818d1d1e127c8f6941f1bdd081e6638211067e081c05786712882333a103c0710df621c40068b81150a2934647821100e2) (ReplayFast.packedGroup 6 0xdc5518b33220221c443d87bf0fc20114749853f05c6106410c8956808b00345d2403786fe009432b86df07b200dc37b910b11064d24437887b09c6079c3e487e108220c0c07b86830fae1fa40d081cb00d20e1a01bc37f006e0f6436f8883269216ec2fa404187b20e243a39222806f01b41ec86df004a1bdc441886f10f6441c3f080371ef2170418f8a8a806f1b7c37b887b0fc20f64885867f0d022a54a168411042a083c4e686df0dee21c43df80110b36040a010c0210312013c02280370042040436186fd0da61ab415a86130afe01040ca82a901023a24833805500b212d40268d9280b31b4c23180210e02507401b82b50d7e19a402c81630471016601b87010996040437e86ad09d20084084805102a2016402d8bb511b5016e1048b0b2035016627a831b0be5015601b81010dfa1ab435f86c1113e009402c844d097e015202cc037113e040425a805585f23d72027c0450e02016471485950c261312022c021056a0af402780451b25013e0c88020808b00840ca80450042016c25f82a9057a003c080910900c206e402a80370e021bf46e58d6b1b9237040ad80011b020c0c03381f109c6013c08a824b01ee04ac0b581b10ee24ae2030c045004212fc36186bd057a0aa41d480370dfa1c0435f84b50cd200946e0815b0c8a088a02dc02105520af4026c055009a34fa02ac1011b61013601b81011f660c0c9c68dac808b00dc08086fd0d5900de020803680870bfc7d940418332008201bc0370e021a6c0208dc3018a239426240419b8e003c01086d300d615fc0c4854d1ad601042428dc08083008438086fd0da60154231842d03220ad4154819502b6364c0008d810096092c08a804c806f143c01087010dfa00dc6e1939b032a189a01bc1010042003c6d88dc701f6180c38086d300d6134c2428dc1032a01542318e191b0210f428284c9101234740fa8dbe80430084694802100861b4c0208d2f001e00dc69684851a66184c2bf85671a361a6c69b84e10202349c181854d032e064c68f81dd1a3100de010803728ba346a01bc6d300420104697806b0202349c37e8061097e016c25c86ad1a66118c115938102de348469884d10202349c02186bf00ca00dc692866f074201143dd81f71a5500de01b804309ee1afc361831d002a47b416b8bc90d1210a468f860303c6073a032c04302020b6419e82f10206077c7154061804204046938d1700c234dc1818fb327023482030cd170da6040469387010d36132421e8ea702aa34847d982ff05fa348c0ec8d2480430084020c0430da601042b186130afd016636985630afd010602181010dfa05a43564021801e010c08086d30042010424584871bc236d4309869b0afe37942b383031ade01646cb8fb31a8a12d46ef8dc309ba065c07e8d8480b3121c1598dc28083003c3698043020208bc6d98dd50c2603cc34d857f1bba15342b3830309c235b48c78d771ada04046d9869b1bba0c0c02180590082365413b80fd1f6610346c181191a8501666b681011b661a6c6ee830301e6144c02184e90da61b540308d4300b2019416c80af065e3a6c3dc8d5b242a2212032c05904ae51540e88f8280c304046d98ddd06061c04361809710d6132c0f788b918d23732010c1010da61b540308db5004212fc6a2824105b20b844a38d96804304046da80f30da61c04a0e80430dfa1ab46f080210afe15342b38d6f00ca13246ef84d100ee369c3d881d31b9e078c4c180ff1b0901de1538dc280cb1b4c6f081010dfa1ab40078043087a12e406083311d4e35140cb8d5d0402361408880648043040437e86ad0da61c04a0e800f0086185c6c280211bbe10f425c83311d4e04446a28d5d040201964c181c102b1008602186171b0a180c6f081010dfa1ab46da80f30da61834380941d00ca12442689121112a20344058809085a1de440081f5092a125c6e785810cae260c38d8209004222c40db854d0ace35e45b48d6e80c31b4c380941d00ca003c02181010dfa1224030850f0c2e48a403b88951bce00dc21684d9013e036c6cd409f806e36240808db900861b544a18963013e260c6e940db9b1204046dc939700ca010c92d809f0e961d4c6e987e30f76260c19184970742258c32b82d71b5d01de6c481011b72010c369843d09720cc47538d49022235846cd8983038247646e940618da6003c2448043020215fc2b380771b7235c406d8de7087a12e47538d4900c2366a06dc00f0912040437e86ad0da61c04a0e804309b204046dc93970a9a1b0c10b8dab13ce1ec40e98dd303c6390c4c1823f1b1101de289804309d21b4c2bf86c30d3601dc63484f480ef010c27486c3002a47b42fe40438da6010c08e86c10d7a036c28791190d25010e06d850f045a036c08e80e5032e1b4c2bf818b0a9a064c0218065020235fc6b38d5101e61a6c0f8921f1b1a1de418184e30295010e08e8193045a036c072814d0086040407881e700ee355434d8d650606138c0f6407781ca079c369857f0a9a04740c5822d01b6019408080770e9648543ba921f1ad21a6c0f58d74829b065c08086d31b66360c079850f0afe062c2a681931ada51d46ad40e5823a08b406d80e5031635ca072c1971b16078c0808dbb0d3637b418180f3001e03946ed8043090e07b46f184dd11ca37a2072c1011b760c0c25884bf1bd2))) (q (ReplayFast.packedGroup 6 0x13c44d803680cb003c5fc806517ba44144378821002a010484b8bf280cb15e40254063809e012c031803702e6008401b8bf9220a21bc883806507ce2faa031c021009e012c2bc805510de441c0318bf917ba019444d8bea80cb00949138a671415018e025857917c2013c006802500ca1bdc43791070016010403b8ba500c62dfa03bc98f219e1d0a032c04b009e009412a800d07a60f649998ba50d9e0d9c1b490610366302a031c5cf22fd012e027800f001a012c01b91ca809701f402580f916ae018c010805510f220f462380250b7203d402088a313fa30ea031c05510f220f4437910710e220a440b8bbb20c204ec099812f131e311c4a581b9041a521403b804115be10841368451024a018c3cd80b4809706e403e804b12122d145d283d922024f24441910b10de21ec2dd81e709c6441c3f089eb01ee0c0c0fe82c10b822dfc72080408097008403e802500ca0154438886f10f221ec40b8829220e1f2441e804b17f22f4c44d80150b722fac020808d91460834110404b9052205c03e86570dbe0d44830898f071a012c0458cad166604cc13680f50082146c2108451024a0b8c3c288030fba4ab4990810f0b11022e830898f00960d4436f838d0fc2408c82783d911060e2c0f089eb228a138c18181e70c960a1c07b814b03ca427a032c2d900fa0154438886f10f6441c3e487e100ee2f4c4c68cad06a226b40f089eb1fea408c722914503e20a2433f806480ef0094005805d0081019e010936280c717049748ebd20e2228c1f083df13ee13fc0f480c7100e1e1c95693750b121964292849680ab464ca37404f802a08741eb804f1be246d49b78f1300aa01042e09071086e105a02ac3d717d62a544d7803c809f0ee41eb936f01d60d24396821d174a2e7c8d5886f220e005456780408027004ca2040418042013c020808b00ee02642db94a28083027c6708021009e02c416c809f1136335c02a8077011a018c04f8c3517ca0f648638cb700820a24033835107b2431c712838b2046413c44181330436138c0de40b1813e01dc0468063016230d44dd8be507b20104670828903fe220a058c0b1013e01dc0468063004a1c140278181171502c658d809f80c605dc03b40638042027c02780630cae0d8444d80a1001a0842050c0af01a216e41b092d7142e069c1ff83ca813f008403186570c62013a031c02100c6013c3188021009e027c03180770df621e444d80b7014219d466b800f001a20945c58cb71c4a1bc4097817d1be6013c2dc808d00ee19d461a92d70df621ec3f0910b082619dc106889f076e45340968a9681432c6c05883d3014102c6010804f11360d8496b80770df621c440b83c90796227427881ab034e45540b0844f0e8a14f41c885170de2445448e866701565082050c04f0b72023456d92d700ee1b6488593490cee08340a78531025a23e204fc02100c601dc02785b7013e4b5c1b090a913fa19d458c810507a6220c2bc90f2813f013c96b836119c6027c45485270c7e18f43e8409f8042013c2db89fd19ae01dc65b90c7012f0f4c0824063809e018c013c021001a0c2c44d911d06c20844792825108be009a031c021009e226c03b86fb10e2205c3df8843012e003488e83610306084464b878f00c5025e027911d19c501560068054811b46d40274077809e3394757911d08b1009e0108027015e226c2dc84631c5a01dc0af82110e52059a03bc027126e118a035c455001d01a601089fc809f013c02dc72b00b5019e2bc8c9480cb03dc081404f809e00340338b5314b230cc61c8e2701f201a461a867515b615e46128065009a2584758808a80d3013c61b86711869019e03380691dc2336a034c00d00ce03ac5448cdd0186335c03286750df62c64438887b10861f84167836114660f3c7e48bbd19b2440c135862b06f6151a033c06719ca111c0338ce500d219d458f806b011615e44be406b952201ac5f48abb1cf101ae1b08579138a32ea034cc9908b20084548800d172204e410c89c900d22fa484a8fcf011632eca51821f01d101a64b083d314b5019e033806900ca01341b0806b00ee1bc40468097143e0b3c4b0935f146615c432d8fd522060d642ba40978df621ec3f08e2722f2294405b408d85b219d405080b680ef01ac026808b00ca1bec43c883d10de441c0468a8b0cea01da046c2191c4e4d9c64540779502287c528922680d7013404580650df621bc883806b151619d450f857912c22554540406b8df621ec3f08879107a08648bc83d312c24d9c2bc839080d30134033808b00d219c454780b1043215e493d91ea80d31bec43c883d151608647138c950af240e2033c00d1f56003451a821900ca0034500808b1ede0f4c4b0805480cb013c01b806d17c901861b08e4680b700848874055811a2ad2027d0fd009e37c402a8a9117d2339464c8351001e115483140559be2013c03680b8809f00345c8806d17150136010804c806f00341bf806d006e013c6148a5d12a200945ab89af01f2015461d910520c221c443c812f105220f409082671869016631f803305aa0d9c066828f0c5901561bf803700da29745ab89af0afa03e2027c03706fe01b40068b5714ba389c2bc80f8806f008401b804d906e01f201bc00d006e21c48804037806e0dfc0368ba5009a00943df8e9304d60752026c37f00da) (q (ReplayFast.packedGroup 6 0x464061811d0b8203ac00d8a9502720b9a08ecf131749046637d8871102e19d407d85c114562afc7f18b0881f719d437d8871102e1efc075801b175a288205ec20d00c615e405e40c3a1ba288a05ed1eb01d6030c48f8140810f15e403e407f884e0102031c04f010e018c11b8579007a1bec438881700fe010400790e50179018e2bc823500fa08cc00e8062817b08dc043820d046a1bec43d87e1187637cc2094087841a08dc2bc8235010e1bec43d87e110f220f41bf807d0c1e47ac26a80bd023a27d46238419082603ec08c411d841a1bec43c883d23d616ec45180410b5a50e208cc30103e6080a05ec20d23d616ec72086fb10e2205c058c04121ca003a043c0f9003647ac37d8879107a183c43d87e106fe01f42098419060207cc043899f254e04fa043c6fb10f61f8420983d310f220f445190c50081015e00a800d017a15ec5d180b11542010408c80bd00ae31140768bf7010e343c67b85791e2e32ac7ae8139023a0834513411d8dca22cc1e9847082332e8c02b8c4513e60d04092891a817b02c455080871a1e332c3718057188a005448d805b1be201040e383d319ee456486181bb227902c602b91b51889015e08c8123041a04740438015017a32ac02b80b11542010428789df0b6216ec2bd8319129a215a091c0b1154202f4655813900ae04ea08ec0b1154202f4655813900ae2cc42068cf7028a052205ec015008202c42be814a80af02c402b80871a1e02c4550840d017a332c00a8041038e016c67b8abb17ee0514371816d01e30674a3983d3227902f60438015008202c4550840d1a1e016c67b81450af232ac09c8a268163021c68780b1018e048a058c087002a01046878ccb038e1b8c058870d111e1f842098411041a03dc063811c8163021c68780c70161021e06281350e4e2a840068ba3006201040a68cab027208942d8850f2826021c40a8a6306c2458c2dd80bd01e105362be8135802a0314020891519ee00345d18aa1028a04d46558139029a332c4ae890a829b00345d18915188a33dc0208aa1028a04d4655813902922cc428d822513e602640748d0b00e23ae43198fb517ed04d60a5804080af2a8409c8cab00ae15f467b4057954204e4655813505b2086402b87c50f7e1e4441e87db08261064180814d0082434c7c5414d93da3e2c304860f001e16ec2e385c309fe05fa02bc01500822a8409c8cab043227cc2da81c3013215e468781c719961b8c02b851f099e342c32c849c829733dc6f88145001e15e466585bd0a3e182441d8823233601c20a4c81f0bc23ec209dc1c91661049e4cb8040824704ec0588cf7024e048c0a584130fb61f644149107002a0284386804109223bb2091c23919ee049c058812308261f648838c110e19048e2dc813b06c21bc4058840d13e6083471e812d029e052407981d7019a048a0a5c13b1c7a0834058840d02922d7a09dcbf70af232ac2a680b119ee06e4093917f1eea221c444820d0f7e20a43e5800d174626b48b78e55025e4604a428040823b332c28f8cf7244e221c41485c522b243dc0ce811d0b6e45da08eccf71996489c446883d110e205c2e287051956430c412813b0a7a273c30340b199ee27cc1e983d917ee0d8486283cb079201040ce814b001a02c46658995246e19dc41787e1083204747ae820d05aa227c0a78f8481630f645fb86f10af200341e983d917ee0d841e5819d0356069c86280410792052c44e8cf713e632ac83a882f023a1f847ae841905aa45541068161029e02c41a6414b801a103c1ec8bf706c20f4c67b89f3023a3d740828cab0a36126208ec3d917ee0d8408e80210141052667b8c45174616e40ce89f3035e06ac0d381270082052c208832702922cc405780d1118a28340b388ad142d052e3ed87d91052441c7bf414985c601c47ef88870f7e20a48d8836e8257005402041278c0616ec2e28f171c82332a092cc450e5a0fac5fb835107e2343c37281250182417c3de8aa10a7e32aa092d163220e3d7400a8df100b6010478b8cab19ee1c2428d8f510cee15443a0411d87a60f644b08bf6823300345d1411588c224da065c2bb029101ee617804f128230a433a8ad901964154344833f00f5032e61480cb0c56081a065cc31185219d456c80cb04d619c408a40cb985e00345a88119009e1bec438867515b2210c33886470afa30b42278c2712c2032c7178d08823300345a8811d14ae0464617411d985219d456c8671223a30b208cce2701f1045689a8c2c8043008410841118042049a087c0210c450426010825c820300841f240fd804209d2079c021123903c6010865c81cb00847f740db80423d7a063c02111350316010915e8183008488940b98042111205bc02125c502d601092be8163008491d409f80421c0a04cc0212945025e2c489030c11022e01086cb0c9901de96b8961059e03744c1859e80cb4b5c031d0b717bd01562d58040809f05dc025c04f0096015403185791851018e027805517761b7c007806318761be44378821006e012c0a98065022e0102032c5bd0a3e466c62040639a72012a02ac04d009e0034025806300ca00dc03b8ba515c62ccc4fd8037004a01544c7887110f61efc3f082e30386025c208407780ca013c006804b00ee026402a886f10f6441c3e4808a81330f6403c90c70af22dfa03bc02100ca) (ReplayFast.packedGroup 6 0x16dc04f83b702a6043c3528669026212e4965402d800a01142a28005009e0114230845f02123df400285b7012600b49fa869b07010116002857900760114a2f84910092386c0024049800a0adc29480410a2e000c37d88711052175c2c34045800a16dc05a403b8afa0012012cae30009002e87e804e800b0124002800b0df621c4022812f0b7202bc02e81db003706bc020400b8076009402480050006012c032800b11762974528801a8017389c0054065806e002c0018e728097002c03e80031e0d009601d8049004a01f4006800302390096012804b00b6026a025c6fb002a0d84032404980b6012200dc6d9000a0b64885888326921d0c27181e700350126001804b0076306c03e8cad131a003c01e85c90afe37cc36c800505b2442c44193490e86172c10d806c8077001411380bd0afd0016027803b0006012460d807d195a2c044c686fb10e221bc4149107104201e401e8fd10ce601fc1e983db194e0d8400a80411d7a17041db936b191a039c0024079800600ec03e8cad0df601241b0886f1042306c00a83b7194e010403c83d326d632342e7851f2336003a03cc72b0df621ec3f0910b082219dc0cf40498076000c02490fd17a501261bf804e807701240638045009e012401d823880cb465c020403b809216e4a0e812f00fa00ec0e685b90df621e441e88711052000c07a83610082146c04b90130bae02ac03180ef0de2022c09680f2807704bc02485b9283a003c2dc86fb10e220a400180f50082019401d8cbf00c62f7c0eb914d00f10126005807d001a000c024811d008a04e41ba88bb152a013c1db807f07a62a7405b87ab014d0126022800b000604e4027804921fa2972024c003001604e403e800d13b6464c511812f001e013c43788210db204cc2bd8a830a32012404381650ab6173c095408780062a0c28c83b706fe464c43788210db2066c1068a9d0c6e1f749a494990aba0cac18083dd0ba606fa024c0031506464c437882110ee211436c807500a22a7431b81c5212e1fe40938a9e808b3894005c00b008a000c2a1800d1472003c0248003001a1bec00a8041007615ec5bf404981d60124095404580fa000c0224065a32621e441e88711052205c046400b818e46d4006807d01d6000c2a18045232621bc88380dd010e000c0068b57121e002c40d804100ca2d1206ec00d01d6464c43c883d10e220a440b823901ea04f402040b78df621e44128004814f2a0c09c8c8c81431704020403b90de441c43888290076173c87b86591a9d026e1b08003232600340a08579197e00541638040810f000c8da8015004a010437d8361014221c4439849100420174793815f195901268c98879107a21c441488170f9d00ce37d886f104221dc422837f08de466c32886550aba0c34145877b1495006e07b806c8007000c0bb86fb10e221e440b883d00660dac00780dd06c2012403e805b002a008402080a121ca006c87e80f90ce232cc21c8a7c8093000c0bb92d70df621c40198087089e4e9c135809b05f2029c22f804911ba12fc25c80150af216d404c805b0bee117c82f847f0d3213e2054c5b501f62312043c5b5000603740bb80a9016e02bc04340a980661bec438800302062314a17826b059202a447541038b6a000c0bb92d701ba00cc37d8871020609ac475812f1d32225c2a38f690a5a02b40ab4103800616d42bc82f905e202b4165801901db06440078193148a02d40d2408786c24b5c05b80ad014e0bac1e7944301da44dc2628547010e20d205bc0b7099903ee17b82cb01f602dc71840fb88be0452076c361117a510c8aa40dd82ee000c061c33f216a01da00cc5b525be006203bd2d7059e037403b865b06b2128c345821281370cfc001408797323f6c250809a806700347b2817700064b5c559817700060cfc019808725ae030c16788bd1466510446380a711ba0e740fc40c3880e1bbc34e40a58cb638da043d11d000500ce0bb8033000501fe37d886f220e442c8d48fa50cee01fa019c33b28160ecc006872d22ce0fd41f99155068e3dc41ce8f648007000c019406d8606040a01dc86f1042441c43888291a9e173c073830f235100ce04380330df621c44378829220e029403e803b0b6215ec39580150a1e010433a8b0915f614446a785cf0b0e19dc2488ffb245100ee04380a500fa03e4019800d00da1bec43d87e110f220f41b0867501f600ec50d8b0922f24d9c1e98fbd15f502960268033014a15e42be8657002a19d400786fb10f220f44378821220e21c441480c301da2cac515918d15cd03b602080c32352105c18780e7143a2b648c68b0c81cf147c2ac919b02e243da061c04122b617048e140b181621332041c51301060692058c051034902960528033002a15f402086fb10f220f433a813710ce3e5c338804d0432228c59e40a5810e3c8a019c033010e031c03e81770cea006c37d83611612107c02082c71f4a37cc57d403382a615e42db8f7b0afa05dc11c811706c202c42fb820b1d3204141fe91551f523df407180330c7e1d3c3b684a3014a1a42058c3610af2039a043c6fb10e2205c00a80b080f306740d583c513a64c82032c40d174a01e41ec8e7680c715ec0278063010e02f48a9836100ca279c14f833c817b03b40274087801a15e4043804f0df621c43c68063041a02f42dd87a50082)))) (q (q (ReplayFast.packedGroup 6 0x5104012401380260c6ca174013a81601340fd804704663cec027856f00260092028d11d0042414a027d40b0806386c7bb8766809b1cac30f809e808f0004a0183430e5a25b4502834703f6011c356839d004d011e396896d140a07eca01809f008e4552013c6710009009600280078ce20002002c0530b6a001c0328005004a0054034804100a201fc013807900c608640308579009a1b8c28f80f10931009e0028025002a000c02985b500d201fc0038065009e057c0548027030609ac8788060810319d4000406380a2001c0328005004a3b2400a807e80a704ac002802500b60144031800300a60014012858100b601fc028800700ca01e410c808701020182043c00700ca00147ba80248103016c0288005004a018c03c800700ca0864513812f010250ec0c1405784320522000c00100ad007e000801e810b000405f4071800201c2041c0011311020600089a480ff0004751407d80022e1203dc001145101e60008aa880eb00045ad406f80022d22036c00116ed01960008c4a80c70004658406180022ffa028c00119fd013e0008a08809b0004668404b80022efa024c00117ad01160008b0680870004594403f80022b9201dc001167d00de00088ee806700045f74031800232d2017c001176100b60008ad08057000458a402980022af2012c0011a29005e0008a3e80230004527400b800229fa003d1b50002001c0208df11962004400681830226002a008c001001a060c6f889a48017000403740078e5a001a002c001000a245462540058002031400280571eae02ea002c00508021bbc062803100c20a9c01f4005800200340c180c515522ffc7ab8cb1134a14fc3e2881d000a33fc01894130081001600080c51eae1034301808500ad000e7ae8001800a0094008800f009e16d400b83b70002000c15f85790d5215f4522804d002a05e401988490261000e002802b08c2117c0008029009e0edc37d88770ff6003c2da8003052615e4022814714590006002804f076e02040c881890002151c0168018800306240028025009e0edc0c8857d0af2005c02880750052000437d88770ff6003c0058003089e123c31b8f670cfa005c01280510022013c15482bb07460f140444029832a00140128011009e0edc0058029057e0d2c0bc9406805300140128011009e0edc2da8063002e00a423090730b52117c37d88770ff6003c0018293054601140a3857d019e00e401783650a26414418981310067000c0268048805300142da8a45004a00142da92df009e0edc00780170016020c05894070a16063c06f83110a8d000600280250022013c1db800f0b6a005c8128579148a411401480b1060a1a6c35480510552413481e8f090d2a0002014c011204a009400780170066412402882a9057600a2019c011204a1a6c35484bf209a40f40da8f0880533c2481e80430001004601d804f04d60acc14f800f0006005c012800500222a547dc804d002a2a8c02081070af22a0a008c6fb10e221ec3f0802900021efc001800500220dbc12986b70d720d3c359804b006e33cc2bc8033197d012e00b8003165a00cc4f38b0e806f1bec43887bf04a621ec3f08879107a1e34012800b006e0014001804b188215e4019807a809745e46b18219231a0b94195860f09aa471c99440118df621ec3f08879107a002c0018017004a00140068b571e8600445cf8f0b08264db406c83d3174a08145fa80a080531efc3c6800b0006005c012800d06e628e45ab8ab91e8600440148fb0802f00142bc85b5002e012c0ce80650a9203b200bc005009e15f400b826b0df621c43df8579001e003400180eb197e0dcc1b786dd0d6e1ae41a9803319e5012e03c804b0016005c00180050afa0094027857904e60edc13d826b0df621e441e887110521efc3c6806d025e3a6471b89a31f1201042eb8121231a01ea03cc04b000a15f400b826b009e1bec43888290f7e00942bc800d000628e454a8a8306e648dc09780411d323e2471b406d8016003400183731d662d5a032c01704f609cc002804b0762013c74c83651c6d012e002857d009e0edc00b826b0df621c43df8025001600340018091011e230448783730b223aea022d2df13524fd445089e2802f00140158461002e1524027940908be3b4c19e833f1a720bc41db802f0312001402782a907460b2c1e2895e805f0edc012800b057e0a4c0ba8038805700140278579001e16d452280b5076e06941548191031200aa016c293108100960638025000a08e48e480af000a15e4027804508c2117c769802f005a386c19f85f7118a059c05981ad01c900be0028579005e00940028e1b009501767738040805f0094002804508be1184001805d13c608e40178f7c80bb15340228b1d001e00142db846f00ca026402e4065809e0edc870405d800a013c022846108be16dc37d88770ff6113c00790f509f6153423793f51da6123c03a8003005a00942eb85291dce435477e81a901fa00e413184a11df60edc15f402d809e1bbc37880c7005a00542fb404b8df621bc8838003040e333466480490cf100b600285b7016a012c0638025000a013c022845f1bee003c01681310b0a08e2025c0c7009e1bc43778003009300542eb402d876e013a012c005008a117c027802d0d8e1b1437786f11bee009400188c30bae17dc002804f001e) (q (ReplayFast.packedGroup 5 0x168da80210002006c010800300020014006801d010200fc01d85c1001200b437283d906a243c432180a28013000c010803b001200341b083cb00e20f4c7ef8887111a205c414883d02790076010801c801300840ce81a7236a000400d8009003b19d402240098042000c00e8239018200042dc800d0cea00fc01d85c120ea20b44468e45005a0d8403886e11fbe1c241e986770792227c44e82d500120d348aa92bb0d22017c1cc401b8cea010a006c01b0045001600681b900090076741801c8047000c0128029012a032406980d501ae007401188a51f3d00a606380250006008411c802f005200f4011804909ee4062017c89d079e0f3436693b0805300940108239005e033479d81d70bb23e147168039079e01740148a8d21960124333856501b500be0178031009100861be80208047006c01280408043030405785b900061cb400580d1003a04040ae8021021a0cb47048dfb034e4552010c0c1001616e4080815d00061cb400e80af01a20134010818d013a0da445c80231bf6283c5af404d80060304396801d015e03442dc8a1701c2069c79d8b5e800f0034003400f88de003a020c5a1008101262d18040807b12ac0204031895a0102017c535008100a629b8040804b16b40204017a7b614c2003c007008e005a003c007002f0204014400780b601d40128003005e03ac01880051d92030c0374005800e001400b80010cea447401440318b7617042e280410f1201f200cc1391461005603d8219007d000e0628003001e00c400c804f00921c6c20184050e4a455406586ac8007013c0248719002a00f490480b90a1a000a00cc04f00921c6c018804d0806101448a803d002a1c94006805122aa1834356944f02160ae415d801880a316d48aa86ad1df60d2c8b24031807a00c2024c0150e4a012438e905f1eed01263448048809f00540398024809b2804024c003007b009410f9405002a0264074897c8063000433a8036803339a40cd40158002009c00c85af0d121c9428780150d8a19a491784a3125e179c59c81fb0e450056a028014803350141128015a5ee04a2005c02500160134023905f0cb6005403b81a3223a08a402c8095015a12e401c8019023e046a00ac3452741004e1b4863880170034026805b0026002c5af942f01820f0c35580508017000400780150082016c1e980470ce20014038862b0062002c01e826b0c8e211c40e90e4807b0cf4122807703a9002e023803d01f2002c036821908261f6ca1e93a680630f4c22a8645007a03e4005806d0432104c3e087d906a2441c0248fdf080200c2026c2cf0049004e19f804d03f6011c009824701fe) (ReplayFast.packedGroup 3 0x4c00f80110066012c02b802c8027001c2bc800d000e000c8b787bf0fb6020403d803b007e3de4021400d8102020a004d0fd06c2001c2bc808100f6011401f83b70af6010c00a936b07a6104c3ed8a4d0001001604080c7236a008411c8037000600ec006801709f600241b080051f52150414c83d301c6004c1e78a15033a45640154009802e13ec0108037047200247d482991efa038c08880cc802f008401b823900060304021803b001a170437f803f003600b4722888d107a182c106814f028623e400b869f0d1a001414c82308037008401b82390006010c01d800d06c201c43708005020a0f4c7654009818e))) (q (ReplayFast.packedGroup 2 0xc00086750016011401d804300d60014004802b0a32001c1dc90fd0109001e0008675000a001a005c0470015001e03d80150032001a005c001004e002c7e382cf12c24ccc1b480a500690026002857b000e15e400685790012020402240098022019c02a80070012044c040802c802315e4003836b0012) (q (ReplayFast.packedGroup 1 0x340008007010200ec021916928fa1562003c0070af2003a008c675007d003e33a802a801b002c00380010af219d4015800f00e100266f8800780b6) (ReplayFast.packedGroup 0 0x10012002c008800b000a000c040807a8007002c02d80030256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40057 : (runProg 6 (evenMask 217) (s40057,get4 s40057 0) p40057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h94 h102 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z7304,(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R (R Z4703 u115 115) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1592 93),Z5505,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2453,Z6724,Z2453,Z2453⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3875,(R Z7588 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z915 u114 114),Z5021,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1816 u100 100) u115 115),(R (R Z5698 u100 100) u115 115),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2843,Z6823,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),Z4285,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5271 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),Z5849,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3205 126),Z6932,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z545,(R Z4509 u100 100),Z545,Z545⟩,⟨Z1355,(R Z5385 u115 115),Z1355,Z1355⟩,⟨Z2295,(R Z6310 u28 28),Z2295,Z2295⟩,⟨Z3441,Z7088,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3716,Z7399,(R u65 Z22 65)⟩,⟨(R Z781 u12 12),Z4930,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1642,(R Z5615 u124 124),Z1642,Z1642⟩,⟨(R u108 Z2497 108),Z6748,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u102 Z286 102),(R Z3951 u114 114),Z7624,(R u102 Z286 102)⟩,⟨(R u84 Z1001 84),(R (R Z5045 u114 114) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1899 102),Z5770,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2913 120),(R Z6847 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4334,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5291,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3260 u125 125),(R Z6961 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z620 u29 29),Z4594,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1385,(R Z5404 u114 114),Z1385,Z1385⟩,⟨(R Z2345 u125 125),(R Z6410 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3498,(R Z7132 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,Z7439,(R u1 Z38 1)⟩,⟨(R u76 Z802 76),Z4951,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1695 65),(R (R Z5638 u114 114) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6774,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4100 u114 114),Z7705,(R u7 Z314 7)⟩,⟨Z1023,Z5209,Z1023,Z1023⟩,⟨(R u102 Z1965 102),(R Z5797 u115 115),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2952 121),Z6871,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4436,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1222,Z5314,Z1222,Z1222⟩,⟨(R (R Z2161 u46 46) u58 58),Z6066,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3327,(R Z6992 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z663,(R Z4631 u115 115),Z663,Z663⟩,⟨(R u93 Z1484 93),Z5442,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2404,(R Z6538 u28 28),Z2404,Z2404⟩,⟨Z3566,Z7181,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7480,(R u65 Z71 65)⟩,⟨(R u65 Z851 65),Z4987,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1756 102),(R (R Z5678 u100 100) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2757,Z6797,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),(R Z4231 u114 114),(R Z7751 u28 28),(R u71 Z331 71)⟩,⟨Z1088,(R Z5242 u115 115),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R (R Z5823 u114 114) u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),Z6896,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z486,(R Z4474 u100 100),Z486,Z486⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5354 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2217 108),Z6150,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3382,Z7045,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4675 u114 114) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,Z5480,Z1572,Z1572⟩,⟨Z2431,Z6634,Z2431,Z2431⟩,⟨Z3619,(R Z7252 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7325,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z4716 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1598,(R Z5590 u100 100),Z1598,Z1598⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6730,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R Z7592 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,Z5029,Z935,Z935⟩,⟨Z1825,(R (R Z5707 u100 100) u124 124),Z1825,Z1825⟩,⟨(R u120 Z2853 120),Z6830,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4289 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5276,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2058 102),(R (R Z5856 u114 114) u115 115),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6936 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4563,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1363 u28 28),Z5390,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6330,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3449,Z7099,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,Z7403,(R u65 Z26 65)⟩,⟨(R u76 Z785 76),(R Z4935 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1656 u94 94),(R Z5619 u114 114),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2507,(R Z6754 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z290,Z4058,(R Z7645 u28 28),Z290⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5052 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1905 102),(R Z5775 u114 114),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6851,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4347 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,(R Z5296 u124 124),Z1184,Z1184⟩,⟨(R u121 Z2115 121),(R Z5990 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3294 126),Z6966,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z629,(R Z4600 u114 114),Z629,Z629⟩,⟨Z1391,(R (R Z5410 u115 115) u124 124),Z1391,Z1391⟩,⟨(R u126 Z2380 126),Z6426,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3505,Z7147,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R Z7448 u28 28),(R u1 Z42 1)⟩,⟨Z811,(R Z4960 u114 114),Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5645 u115 115) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z6781,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z318 71),Z4107,Z7715,(R u71 Z318 71)⟩,⟨(R u93 Z1051 93),Z5214,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5803 u114 114),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z2957 121),Z6884,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,Z4443,Z472,Z472⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5325 u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2177 108),Z6082,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3341,(R Z6996 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4644 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5449 u100 100) u115 115),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2409,(R Z6558 u28 28),Z2409,Z2409⟩,⟨Z3572,Z7197,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7502 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z4994 u100 100),Z859,Z859⟩,⟨Z1768,(R Z5683 u100 100),Z1768,Z1768⟩,⟨(R (R Z2766 u118 118) u125 125),Z6807,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4239,(R Z7767 u28 28),(R u7 Z335 7)⟩,⟨Z1103,(R Z5248 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R (R Z5830 u115 115) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z512,(R Z4480 u100 100),Z512,Z512⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5359 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2223 108),Z6190,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3388,Z7060,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z4679 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u29 29),(R Z5486 u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2438,Z6662,Z2438,Z2438⟩,⟨Z3633,Z7265,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,Z7346,(R u1 Z14 1)⟩,⟨Z762,(R Z4731 u124 124),Z762,Z762⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5594 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6737,Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3899,Z7602,(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R Z5034 u124 124),Z943,Z943⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨(R u120 Z2860 120),Z6834,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z386,(R Z4295 u115 115),Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5280 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2071 102),(R (R Z5864 u115 115) u124 124),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3245,Z6941,Z3245,Z3245⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4567 u114 114),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1369,(R Z5395 u124 124),Z1369,Z1369⟩,⟨Z2325,Z6358,Z2325,Z2325⟩,⟨Z3456,Z7110,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,Z7412,(R u65 Z30 65)⟩,⟨Z794,Z4942,Z794,Z794⟩,⟨(R u1 Z1666 1),Z5624,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6761,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z294,(R Z4074 u100 100),Z7668,Z294⟩,⟨(R u84 Z1010 84),(R Z5196 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1951 102),(R Z5784 u124 124),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2940 57),Z6858,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z446,Z4355,Z446,Z446⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5301 u114 114) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6975,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z637 93),Z4607,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u76 Z1423 76),(R Z5417 u124 124),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6494 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3521,Z7153,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,Z7458,(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z4965,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1714,(R (R Z5666 u100 100) u114 114),Z1714,Z1714⟩,⟨(R Z2634 u52 52),Z6785,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4203,(R Z7735 u28 28),(R u71 Z322 71)⟩,⟨(R u93 Z1060 93),(R Z5220 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1981 7),(R Z5812 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6888,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4448 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),Z5343,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z6110,Z2202,Z2202⟩,⟨Z3355,Z7004,Z3355,Z3355⟩⟩,⟨⟨Z683,(R Z4651 u114 114),Z683,Z683⟩,⟨(R (R u93 Z1499 93) u125 125),Z5466,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2417,Z6578,Z2417,Z2417⟩,⟨Z3609,Z7222,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,(R Z7526 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R Z4998 u100 100),Z882,Z882⟩,⟨Z1779,(R (R Z5688 u100 100) u115 115),Z1779,Z1779⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6811,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4249,Z7800,(R u7 Z339 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5252 u100 100) u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R Z5837 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),Z6912,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R (R Z4490 u100 100) u114 114),Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2233,Z6214,Z2233,Z2233⟩,⟨Z3415,Z7069,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4687 u114 114) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1583 93),Z5493,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2443,Z6714,Z2443,Z2443⟩,⟨Z3645,Z7273,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,Z7377,(R u1 Z18 1)⟩,⟨Z774,(R Z4925 u100 100),Z774,Z774⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5610,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6742,Z2488,Z2488⟩⟩,⟨⟨Z268,Z3935,Z7612,Z268⟩,⟨(R Z969 u115 115),Z5038,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1895 u38 38),(R Z5766 u124 124),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4307 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5285,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3256,Z6950,Z3256,Z3256⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4575,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1375,Z5399,Z1375,Z1375⟩,⟨Z2336,Z6378,Z2336,Z2336⟩,⟨Z3470,Z7121,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7427,(R u65 Z34 65)⟩,⟨Z798,(R Z4946 u114 114),Z798,Z798⟩,⟨Z1680,(R Z5630 u124 124),Z1680,Z1680⟩,⟨(R u57 Z2525 57),(R Z6769 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4094,(R Z7691 u28 28),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5202 u114 114),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u102 Z1957 102),Z5792,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2947 57),Z6864,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,(R Z4422 u100 100),Z459,Z459⟩,⟨(R u120 Z1217 120),(R Z5306 u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3322,(R Z6982 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z652,Z4622,Z652,Z652⟩,⟨(R u84 Z1431 84),Z5436,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6514,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3547,Z7164,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,Z7468,(R u65 Z67 65)⟩,⟨(R u65 Z843 65),Z4983,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,(R Z5671 u100 100),Z1732,Z1732⟩,⟨(R u54 Z2722 54),Z6790,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z327 71),Z4223,(R Z7745 u28 28),(R u71 Z327 71)⟩,⟨Z1076,Z5238,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5818 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z6892,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4455,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1265 121),Z5348,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),Z6134,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,Z7028,Z3373,Z3373⟩⟩,⟨⟨(R Z702 u94 94),Z4659,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1560,Z5472,Z1560,Z1560⟩,⟨Z2427,Z6610,Z2427,Z2427⟩,⟨Z3614,Z7243,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3863,(R Z7568 u28 28),(R Z163 u12 12)⟩,⟨(R u84 Z901 84),Z5014,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,(R (R (R Z5693 u100 100) u114 114) u115 115),Z1791,Z1791⟩,⟨Z2836,Z6817,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z343 7),(R Z4266 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5257 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2024,(R Z5842 u114 114),Z2024,Z2024⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6924,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4497 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1338,Z5381,Z1338,Z1338⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6266,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3425,Z7074,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R Z4691 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1588,(R Z5498 u114 114),Z1588,Z1588⟩,⟨Z2449,Z6719,Z2449,Z2449⟩,⟨Z3654,Z7293,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7314,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R Z4704 u115 115) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1594 93),(R Z5508 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3880,(R Z7589 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨Z917,(R Z5023 u114 114),Z917,Z917⟩,⟨(R Z1817 u115 115),(R (R (R Z5700 u100 100) u115 115) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2848 u56 56),Z6824,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4286,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5272 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5852 u124 124),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6933,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4510 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,Z5386,Z1358,Z1358⟩,⟨Z2310,Z6318,Z2310,Z2310⟩,⟨Z3443,Z7090,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,Z7400,(R u65 Z23 65)⟩,⟨Z782,(R Z4931 u114 114),Z782,Z782⟩,⟨(R Z1653 u94 94),Z5616,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u108 Z2498 108),Z6749,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z287,(R Z3955 u115 115),(R Z7633 u28 28),Z287⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5046 u114 114),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u102 Z1900 102),(R Z5772 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 Z2914 120),Z6848,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4338,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R Z5292 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3261 u125 125),Z6963,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z621,(R Z4597 u114 114),Z621,Z621⟩,⟨Z1388,(R (R Z5406 u114 114) u124 124),Z1388,Z1388⟩,⟨(R Z2346 u125 125),Z6414,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3500,Z7140,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R Z7445 u28 28),(R u1 Z39 1)⟩,⟨(R u76 Z803 76),Z4956,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1698 65),(R Z5639 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2567 54),Z6776,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4102 u115 115),Z7707,(R u7 Z315 7)⟩,⟨(R Z1044 u29 29),(R Z5210 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1968 102),Z5798,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2953 121),Z6873,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4438,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1223 120),Z5320,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6070,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3333,(R Z6993 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4635,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1485 93),(R Z5444 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2406,(R Z6542 u28 28),Z2406,Z2406⟩,⟨Z3568,(R Z7192 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7487,Z88⟩,⟨(R u65 Z853 65),(R Z4989 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5679 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2758,Z6799,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),(R Z4232 u114 114),(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R u54 Z1089 54),Z5243,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1997 7),(R Z5824 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3030 57),Z6898,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,(R Z4475 u100 100),Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5355 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2220 108),Z6158,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3384,Z7046,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4676 u114 114) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1574 u29 29),Z5481,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2433,Z6642,Z2433,Z2433⟩,⟨Z3620,(R Z7254 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,Z7332,(R u1 Z11 1)⟩,⟨Z754,Z4717,Z754,Z754⟩,⟨Z1604,(R Z5591 u100 100),Z1604,Z1604⟩,⟨(R (R Z2478 u46 46) u64 64),Z6731,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),(R Z5030 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z5753,Z1831,Z1831⟩,⟨(R u120 Z2854 120),Z6831,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4290 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5277,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R (R Z5858 u114 114) u124 124),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6938,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4564,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1364 u28 28),(R Z5391 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6338,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,Z7404,(R u65 Z27 65)⟩,⟨Z788,Z4936,Z788,Z788⟩,⟨(R Z1658 u94 94),(R Z5620 u115 115),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2509 57),Z6756,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4059,(R Z7646 u28 28),(R u102 Z291 102)⟩,⟨(R u84 Z1007 84),Z5053,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1911,(R (R Z5777 u114 114) u124 124),Z1911,Z1911⟩,⟨(R u120 Z2924 120),Z6853,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4350 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,Z5297,Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z5994,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6971,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4601 u115 115),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1392,(R Z5411 u115 115),Z1392,Z1392⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6430,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3506,Z7149,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R Z7450 u28 28),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z4961 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5648 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,Z6782,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z4108,Z7718,(R u71 Z319 71)⟩,⟨(R u93 Z1054 93),Z5215,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5805 u114 114) u124 124),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2961 121),Z6885,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,(R Z4445 u114 114),Z473,Z473⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5326,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2187,Z6090,Z2187,Z2187⟩,⟨Z3351,(R Z6998 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4645,Z679,Z679⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5450 u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2411,(R Z6566 u28 28),Z2411,Z2411⟩,⟨Z3575,(R Z7217 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7506,(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z4995 u100 100),Z864,Z864⟩,⟨Z1770,(R (R Z5685 u100 100) u124 124),Z1770,Z1770⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6808 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4246 u124 124),Z7769,(R u7 Z336 7)⟩,⟨Z1105,(R Z5249 u100 100),Z1105,Z1105⟩,⟨(R u71 Z2013 71),(R Z5831 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R Z6907 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4482 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1288,(R (R Z5361 u100 100) u124 124),Z1288,Z1288⟩,⟨(R u108 Z2224 108),(R Z6194 u28 28),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3390,Z7061,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4680 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1580 93),(R Z5488 u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2439,Z6670,Z2439,Z2439⟩,⟨Z3635,Z7266,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R Z7355 u28 28),(R u1 Z15 1)⟩,⟨Z768,Z4921,Z768,Z768⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5596 u100 100) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),(R Z6738 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3915,Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z945 84),Z5035,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1883,Z5761,Z1883,Z1883⟩,⟨Z2865,Z6836,Z2865,Z2865⟩⟩,⟨⟨Z387,Z4298,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5281,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 (R u102 Z2072 102) 120),(R (R Z5868 u115 115) u124 124),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3246,Z6943,Z3246,Z3246⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4570 u115 115),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1372,Z5396,Z1372,Z1372⟩,⟨Z2330,(R Z6362 u28 28),Z2330,Z2330⟩,⟨Z3458,Z7112,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7413 u28 28),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z4943,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1669 1),Z5625,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2518 57),Z6764,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4082,Z7673,(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5198,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u102 Z1952 102),Z5785,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u57 Z2941 57),Z6860,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z450,Z4356,Z450,Z450⟩,⟨(R u84 Z1209 84),(R Z5302 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2125 121),Z6010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z641 93),(R Z4615 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1425 84),Z5433,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2390 126),Z6502,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z7155,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,Z7461,(R u65 Z64 65)⟩,⟨(R u1 Z825 1),(R Z4979 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1715,(R (R Z5667 u100 100) u115 115),Z1715,Z1715⟩,⟨(R Z2635 u52 52),Z6786,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4205 u100 100),(R Z7736 u28 28),(R u71 Z324 71)⟩,⟨(R u93 Z1064 93),Z5221,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1984 7),Z5813,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4450 u115 115),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),Z5344,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,Z6118,Z2204,Z2204⟩,⟨Z3357,Z7009,Z3357,Z3357⟩⟩,⟨⟨Z685,(R Z4654 u115 115),Z685,Z685⟩,⟨Z1553,(R Z5467 u114 114),Z1553,Z1553⟩,⟨Z2418,Z6582,Z2418,Z2418⟩,⟨Z3611,Z7232,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,Z7541,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),(R (R Z5000 u100 100) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1782,(R Z5689 u100 100),Z1782,Z1782⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6812,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4251,Z7822,(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R (R Z5253 u100 100) u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2021 71),(R (R Z5838 u114 114) u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3069 u115 115) u124 124),Z6918,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4491 u100 100) u114 114),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5376 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2234,Z6222,Z2234,Z2234⟩,⟨Z3417,Z7071,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4688 u114 114) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,(R (R Z5494 u114 114) u115 115),Z1584,Z1584⟩,⟨Z2444,Z6715,Z2444,Z2444⟩,⟨Z3647,Z7275,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,Z7378,(R u65 Z19 65)⟩,⟨Z778,Z4927,Z778,Z778⟩,⟨Z1637,(R Z5611 u114 114),Z1637,Z1637⟩,⟨Z2489,Z6743,Z2489,Z2489⟩⟩,⟨⟨(R Z269 u38 38),Z3939,Z7613,(R Z269 u38 38)⟩,⟨(R u84 Z997 84),(R Z5040 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1896 u38 38),Z5767,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6842 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u1 Z401 1),Z4318,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1169 71),(R Z5286 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3257,Z6953,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z593 76),Z4576,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1376,(R Z5401 u124 124),Z1376,Z1376⟩,⟨Z2339,Z6382,Z2339,Z2339⟩,⟨Z3471,Z7123,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7428,Z35⟩,⟨Z799,(R Z4947 u115 115),Z799,Z799⟩,⟨(R u65 Z1689 65),(R Z5632 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2530,Z6771,Z2530,Z2530⟩⟩,⟨⟨(R u7 Z309 7),(R Z4097 u114 114),(R Z7692 u28 28),(R u7 Z309 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5204,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u102 Z1959 102),(R Z5794 u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6866,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z460,(R Z4423 u100 100),Z460,Z460⟩,⟨(R u84 Z1219 84),(R Z5308 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨Z3323,Z6984,Z3323,Z3323⟩⟩,⟨⟨Z653,(R Z4625 u114 114),Z653,Z653⟩,⟨(R u76 Z1432 76),(R Z5437 u114 114),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2401,Z6522,Z2401,Z2401⟩,⟨Z3550,Z7166,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7469,(R u65 Z68 65)⟩,⟨(R u65 Z845 65),Z4984,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u38 38),(R (R Z5674 u100 100) u114 114),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u54 Z2725 54),Z6792,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z328 71),Z4227,(R Z7747 u28 28),(R u71 Z328 71)⟩,⟨Z1077,Z5239,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5819,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z483,(R Z4463 u124 124),Z483,Z483⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5350 u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2212 u44 44),Z6138,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,Z7030,Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),(R Z4666 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1562,Z5474,Z1562,Z1562⟩,⟨Z2428,Z6618,Z2428,Z2428⟩,⟨Z3615,(R Z7249 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z7578 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z902 84),(R Z5015 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1813 u100 100),(R (R Z5694 u100 100) u114 114),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2838,(R Z6819 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),Z4275,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5268,Z1129,Z1129⟩,⟨Z2030,(R Z5843 u115 115),Z2030,Z2030⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6925,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4498 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1339 u94 94),Z5382,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6294,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3427,Z7075,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R Z4692 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1589,(R (R Z5501 u115 115) u124 124),Z1589,Z1589⟩,⟨Z2450,Z6720,Z2450,Z2450⟩,⟨Z3656,Z7295,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,Z7320,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4707 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1595 93),(R Z5588 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2463,Z6726,Z2463,Z2463⟩⟩,⟨⟨Z194,Z3881,(R Z7590 u28 28),Z194⟩,⟨Z928,(R Z5024 u115 115),Z928,Z928⟩,⟨Z1819,(R (R Z5703 u100 100) u124 124),Z1819,Z1819⟩,⟨(R Z2849 u56 56),Z6826,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4287,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5273,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5853 u114 114) u115 115),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z3211,Z6934,Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4559,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1361,(R Z5388 u124 124),Z1361,Z1361⟩,⟨Z2313,Z6322,Z2313,Z2313⟩,⟨Z3445,Z7092,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3722,(R Z7401 u28 28),(R u65 Z24 65)⟩,⟨(R Z783 u12 12),(R Z4932 u115 115),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1654 u94 94),Z5617,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2499 108),Z6751,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u102 Z288 102),Z3959,Z7636,(R u102 Z288 102)⟩,⟨(R u84 Z1004 84),(R Z5047 u115 115),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1902 102),Z5773,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6849,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,(R Z5293 u115 115),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z5982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6964,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4598 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1389,(R Z5407 u114 114),Z1389,Z1389⟩,⟨(R Z2347 u125 125),Z6418,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R Z7446 u28 28),(R u1 Z40 1)⟩,⟨Z804,Z4958,Z804,Z804⟩,⟨(R u65 Z1700 65),(R (R Z5641 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2579 54),Z6779,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4103 u115 115),Z7709,(R u7 Z316 7)⟩,⟨Z1046,Z5212,Z1046,Z1046⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5800 u124 124),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z2955 121),Z6875,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4439,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 Z1224 120),(R Z5321 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2164 108),Z6074,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3337,(R Z6994 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4642 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1487 93),(R Z5445 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2407,(R Z6546 u28 28),Z2407,Z2407⟩,⟨Z3569,Z7194,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z4990,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5680 u100 100),Z1765,Z1765⟩,⟨Z2761,Z6801,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),(R Z4235 u115 115),(R Z7754 u28 28),(R u71 Z333 71)⟩,⟨(R u54 Z1092 54),(R Z5245 u124 124),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2007 71),(R (R Z5826 u114 114) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,(R Z4477 u100 100),Z493,Z493⟩,⟨(R u121 Z1277 121),(R Z5356 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),Z6166,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3385,Z7048,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z4677 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u29 29),(R Z5482 u114 114),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2435,Z6650,Z2435,Z2435⟩,⟨Z3627,Z7260,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z7333 u28 28),(R u1 Z12 1)⟩,⟨Z758,Z4718,Z758,Z758⟩,⟨Z1606,(R (R Z5592 u100 100) u114 114),Z1606,Z1606⟩,⟨(R (R Z2479 u44 44) u64 64),Z6733,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R Z5031 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5755 u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 Z2855 120),Z6832,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4291 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5278,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2064 120),(R Z5859 u114 114),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6939,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4565 u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),(R Z5392 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6346,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3452,Z7102,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7406,(R u65 Z28 65)⟩,⟨(R u76 Z790 76),Z4937,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1659,Z5621,Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6757,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4062,(R Z7647 u28 28),(R u102 Z292 102)⟩,⟨(R u84 Z1008 84),Z5193,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,(R Z5778 u114 114),Z1914,Z1914⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6856,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z436,(R Z4351 u115 115),Z436,Z436⟩,⟨(R Z1203 u20 20),(R (R Z5298 u114 114) u115 115),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6972 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z632,(R Z4603 u115 115),Z632,Z632⟩,⟨Z1393,(R Z5413 u124 124),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6446,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,Z7151,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R Z7452 u28 28),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),Z4962,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,Z5649,Z1706,Z1706⟩,⟨Z2629,(R Z6783 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z320 71),(R Z4115 u124 124),(R Z7733 u28 28),(R u71 Z320 71)⟩,⟨Z1056,(R Z5216 u114 114),Z1056,Z1056⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5806 u114 114),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u121 Z2962 121),Z6886,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z476,(R Z4446 u114 114),Z476,Z476⟩,⟨(R u120 Z1228 120),(R Z5340 u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2189,Z6098,Z2189,Z2189⟩,⟨Z3352,(R Z7000 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4649 u114 114),Z680,Z680⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5452 u100 100) u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2412,Z6570,Z2412,Z2412⟩,⟨Z3579,Z7219,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7512 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z869,(R (R Z4996 u100 100) u114 114),Z869,Z869⟩,⟨Z1771,(R Z5686 u100 100),Z1771,Z1771⟩,⟨(R (R Z2769 u118 118) u125 125),Z6809,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4247 u124 124),Z7776,(R u7 Z337 7)⟩,⟨Z1108,(R Z5250 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5833 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3056 121),Z6909,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4486 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1296,(R Z5362 u100 100),Z1296,Z1296⟩,⟨Z2226,Z6202,Z2226,Z2226⟩,⟨Z3412,Z7062,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4685 u114 114) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1581 93),Z5490,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2440,Z6706,Z2440,Z2440⟩,⟨Z3642,Z7267,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨Z772,Z4922,Z772,Z772⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5597 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u108 Z2486 108),Z6740,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3923,Z7607,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R Z5036 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u38 38),(R Z5762 u114 114),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2866,(R Z6839 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z389 1),Z4300,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5283 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),(R Z5871 u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3247,Z6947,Z3247,Z3247⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4571 u115 115),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1373,(R Z5397 u114 114),Z1373,Z1373⟩,⟨Z2332,Z6370,Z2332,Z2332⟩,⟨Z3465,(R Z7118 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7416,(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z4944,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1672 1),(R Z5626 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),Z6766,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4089,(R Z7689 u28 28),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5200,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1954 102),(R Z5788 u124 124),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2945 57),Z6862,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z457,(R Z4363 u124 124),Z457,Z457⟩,⟨(R u120 Z1212 120),(R Z5303 u115 115),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z6018,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z6977,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z644 93),Z4618,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u76 Z1426 76),Z5434,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6506,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3545,Z7157,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,Z7463,(R u65 Z65 65)⟩,⟨(R u1 Z827 1),Z4981,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,(R Z5668 u100 100),Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z6787,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4206 u100 100),(R Z7741 u28 28),(R u71 Z325 71)⟩,⟨(R u93 Z1067 93),(R Z5235 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),(R Z5816 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6890,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4451 u115 115),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1245 57),Z5345,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6126,Z2207,Z2207⟩,⟨Z3359,Z7017,Z3359,Z3359⟩⟩,⟨⟨(R Z699 u94 94),(R Z4655 u115 115),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1558,Z5469,Z1558,Z1558⟩,⟨Z2423,Z6602,Z2423,Z2423⟩,⟨Z3612,Z7240,Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7547,Z141⟩,⟨(R u84 Z892 84),(R Z5001 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1787,(R (R Z5691 u100 100) u124 124),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6813,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4262,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5254 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2022 71),(R Z5839 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4492 u100 100) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1336 u94 94),Z5378,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z6230,Z2241,Z2241⟩,⟨Z3422,(R Z7072 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z728,(R Z4689 u114 114),Z728,Z728⟩,⟨Z1585,(R Z5495 u114 114),Z1585,Z1585⟩,⟨Z2446,Z6716,Z2446,Z2446⟩,⟨Z3649,Z7278,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,Z7380,(R u65 Z20 65)⟩,⟨(R Z779 u12 12),Z4928,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1639,(R Z5612 u115 115),Z1639,Z1639⟩,⟨(R u108 Z2491 108),Z6745,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R Z270 u38 38),Z3943,Z7615,(R Z270 u38 38)⟩,⟨(R u84 Z998 84),(R (R Z5042 u114 114) u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,(R Z5768 u114 114),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6843 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4322 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),Z5288,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z5966,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3258 u125 125),Z6954,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z599,(R Z4583 u124 124),Z599,Z599⟩,⟨Z1378,Z5402,Z1378,Z1378⟩,⟨(R Z2342 u125 125),Z6398,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3472,(R Z7129 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7434 u28 28),(R u1 Z36 1)⟩,⟨Z800,Z4948,Z800,Z800⟩,⟨(R u65 Z1692 65),Z5634,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6772,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4098 u114 114),(R Z7694 u28 28),(R u7 Z310 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5206 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z1961 102),Z5795,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2949 121),Z6868,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4431,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1220 84),Z5309,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6050,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3325,Z6985,Z3325,Z3325⟩⟩,⟨⟨Z654,(R Z4627 u114 114),Z654,Z654⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5439,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2402,Z6530,Z2402,Z2402⟩,⟨Z3563,Z7176,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,Z7471,(R u65 Z69 65)⟩,⟨(R u65 Z847 65),(R Z4985 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1735 u38 38),(R (R Z5675 u100 100) u115 115),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2735,Z6795,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R Z4229 u114 114),(R Z7748 u28 28),(R u71 Z329 71)⟩,⟨Z1079,Z5240,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5821 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z484,Z4466,Z484,Z484⟩,⟨(R u121 Z1270 121),Z5351,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),Z6142,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,Z7038,Z3376,Z3376⟩⟩,⟨⟨(R Z704 u94 94),(R Z4667 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1563,(R Z5475 u114 114),Z1563,Z1563⟩,⟨Z2429,Z6626,Z2429,Z2429⟩,⟨Z3616,(R Z7250 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3866,Z7580,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z904 84),Z5017,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2840,Z6821,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z361 71),Z4279,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5269,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,(R (R Z5845 u115 115) u124 124),Z2035,Z2035⟩,⟨(R u126 Z3200 126),Z6927,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4506 u100 100) u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1340 u94 94),Z5383,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6298,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3428,Z7077,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),(R Z4695 u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1590 93),(R Z5502 u115 115),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2451,(R Z6721 u28 28),Z2451,Z2451⟩,⟨Z3658,(R Z7297 u28 28),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R Z7322 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4715 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1597,(R Z5589 u100 100),Z1597,Z1597⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6728,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,Z5025,Z932,Z932⟩,⟨Z1822,(R Z5704 u100 100),Z1822,Z1822⟩,⟨(R Z2850 u56 56),(R Z6829 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4288,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5275 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u56 56),(R (R (R Z5855 u114 114) u115 115) u124 124),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3231,Z6935,Z3231,Z3231⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4562,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1362 u28 28),Z5389,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6326,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,Z7402,(R u65 Z25 65)⟩,⟨(R Z784 u12 12),Z4933,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1655 u94 94),Z5618,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2504,Z6753,Z2504,Z2504⟩⟩,⟨⟨(R u102 Z289 102),Z4055,(R Z7644 u28 28),(R u102 Z289 102)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5049 u115 115) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1903 102),(R (R Z5774 u114 114) u115 115),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6850,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4345 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z5294,Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3293 126),Z6965,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4599 u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1390,(R Z5408 u115 115),Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6422,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R Z7447 u28 28),(R u1 Z41 1)⟩,⟨Z808,Z4959,Z808,Z808⟩,⟨(R u65 Z1701 65),(R Z5642 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6780,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4106,Z7713,(R u7 Z317 7)⟩,⟨(R Z1049 u29 29),Z5213,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5802 u114 114) u115 115),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z2956 121),Z6882,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4442,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1225 84),Z5323,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2173 108),Z6078,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3339,(R Z6995 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4643 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1490 93),(R (R Z5448 u100 100) u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2408,(R Z6550 u28 28),Z2408,Z2408⟩,⟨Z3570,Z7195,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,Z7494,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z4992 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1767,(R (R Z5681 u100 100) u114 114),Z1767,Z1767⟩,⟨Z2764,Z6806,Z2764,Z2764⟩⟩,⟨⟨Z334,Z4237,(R Z7760 u28 28),Z334⟩,⟨(R u54 Z1095 54),Z5246,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2010 71),(R Z5827 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z509,(R Z4478 u100 100),Z509,Z509⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5357 u100 100) u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2222 108),Z6174,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3386,(R Z7058 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z4678 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1578,Z5484,Z1578,Z1578⟩,⟨Z2437,Z6654,Z2437,Z2437⟩,⟨Z3632,Z7262,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,Z7337,(R u1 Z13 1)⟩,⟨Z761,Z4719,Z761,Z761⟩,⟨Z1614,(R (R Z5593 u100 100) u115 115),Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6735,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,Z7598,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),Z5032,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5756 u115 115),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u120 Z2859 120),Z6833,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4292 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5279 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R (R Z5862 u114 114) u124 124),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3243,Z6940,Z3243,Z3243⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4566 u114 114),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1366 u28 28),Z5393,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2321 u61 61),Z6350,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,Z7106,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,Z7408,(R u65 Z29 65)⟩,⟨(R u76 Z791 76),Z4939,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1663 1),(R Z5623 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6759,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u102 Z293 102),Z4071,Z7667,(R u102 Z293 102)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5195,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1923,(R (R Z5781 u115 115) u124 124),Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z6857,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4353,Z440,Z440⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5299 u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),Z6002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3306 126),Z6973,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 Z635 93),Z4606,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1422 84),Z5414,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2386 126),Z6474,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3519,Z7152,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,Z7454,(R u1 Z45 1)⟩,⟨(R u1 Z821 1),(R Z4964 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1712,(R Z5665 u100 100),Z1712,Z1712⟩,⟨Z2632,Z6784,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4191,(R Z7734 u28 28),(R u71 Z321 71)⟩,⟨(R u93 Z1058 93),Z5218,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1977,(R Z5807 u115 115),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4447 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,Z5342,Z1235,Z1235⟩,⟨Z2200,Z6102,Z2200,Z2200⟩,⟨Z3353,Z7002,Z3353,Z3353⟩⟩,⟨⟨Z682,(R Z4650 u114 114),Z682,Z682⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5465,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2413,Z6574,Z2413,Z2413⟩,⟨Z3606,Z7220,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7517,(R u71 (R u65 Z125 65) 71)⟩,⟨Z873,(R (R Z4997 u100 100) u115 115),Z873,Z873⟩,⟨Z1773,(R (R Z5687 u100 100) u114 114),Z1773,Z1773⟩,⟨(R (R Z2770 u118 118) u125 125),Z6810,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4248 u124 124),Z7777,(R u7 Z338 7)⟩,⟨Z1114,(R Z5251 u100 100),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5834,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),Z6910,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4489 u100 100) u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5374,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2232,Z6206,Z2232,Z2232⟩,⟨Z3413,Z7068,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4686 u114 114) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1582 93),(R Z5492 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2441,Z6713,Z2441,Z2441⟩,⟨Z3644,Z7272,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z7370,(R u1 Z17 1)⟩,⟨Z773,Z4924,Z773,Z773⟩,⟨(R (R Z1631 u28 28) u64 64),Z5609,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2487 108),Z6741,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z247,(R Z3927 u100 100),Z7611,Z247⟩,⟨Z954,(R Z5037 u115 115),Z954,Z954⟩,⟨(R Z1894 u38 38),Z5764,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2877 u115 115),(R Z6840 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4306 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5284,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z3254,(R Z6949 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4574,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1374,(R Z5398 u115 115),Z1374,Z1374⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3469,Z7120,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7418,(R u65 Z33 65)⟩,⟨(R u76 Z797 76),Z4945,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1675 1),Z5628,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2524 57),Z6767,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4091,(R Z7690 u28 28),(R u7 Z306 7)⟩,⟨(R u84 Z1013 84),Z5201,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1955 102),(R Z5790 u114 114),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2946 57),Z6863,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z458,Z4366,Z458,Z458⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5305 u115 115) u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2128 121),Z6026,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩,⟨⟨Z647,Z4619,Z647,Z647⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5435,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2393 126),Z6510,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,Z7158,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,Z7465,(R u65 Z66 65)⟩,⟨(R u65 Z840 65),Z4982,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1728,(R (R Z5670 u100 100) u124 124),Z1728,Z1728⟩,⟨Z2719,Z6788,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),Z4215,(R Z7743 u28 28),(R u71 Z326 71)⟩,⟨Z1072,Z5237,Z1072,Z1072⟩,⟨(R u7 Z1987 7),(R Z5817 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z6891 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z481 76),Z4454,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1250 57),(R Z5346 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2208,(R Z6130 u28 28),Z2208,Z2208⟩,⟨Z3372,Z7019,Z3372,Z3372⟩⟩,⟨⟨(R Z701 u94 94),Z4658,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1559,(R Z5471 u124 124),Z1559,Z1559⟩,⟨Z2426,Z6606,Z2426,Z2426⟩,⟨Z3613,Z7241,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3862,Z7549,(R (R Z162 u12 12) u20 20)⟩,⟨Z895,Z5013,Z895,Z895⟩,⟨Z1788,(R Z5692 u100 100),Z1788,Z1788⟩,⟨Z2825,Z6815,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4263,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5256 u100 100) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z5841 u114 114) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6922 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4494 u100 100) u115 115),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1337 u94 94),(R Z5380 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2269 108),Z6262,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3424,Z7073,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R Z4690 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1586,(R (R Z5497 u114 114) u124 124),Z1586,Z1586⟩,⟨Z2448,Z6718,Z2448,Z2448⟩,⟨Z3651,Z7284,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7398,(R u65 Z21 65)⟩,⟨(R Z780 u12 12),Z4929,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1640,Z5613,Z1640,Z1640⟩,⟨(R u108 Z2493 108),Z6747,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R Z271 u38 38),Z3947,Z7618,(R Z271 u38 38)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5043 u114 114),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1898 102),(R Z5769 u115 115),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u120 Z2912 120),(R Z6845 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5290 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3259 u125 125),Z6958,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z603,Z4585,Z603,Z603⟩,⟨Z1379,(R (R Z5403 u114 114) u115 115),Z1379,Z1379⟩,⟨(R Z2344 u125 125),Z6406,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3475,(R Z7130 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7437,(R u1 Z37 1)⟩,⟨(R u76 Z801 76),(R Z4950 u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1694 65),(R Z5636 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6773,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4099 u114 114),Z7698,(R u7 Z312 7)⟩,⟨(R u84 Z1017 84),Z5207,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1963 102),(R Z5796 u114 114),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2951 121),Z6869,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4435,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5312 u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6062 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z6989,Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z4630 u115 115),Z657,Z657⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5441 u124 124),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2403,(R Z6534 u28 28),Z2403,Z2403⟩,⟨Z3564,Z7180,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,Z7474,(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z4986 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1743 102),(R Z5676 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2745 u61 61),(R Z6796 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4230 u114 114),(R Z7749 u28 28),(R u71 Z330 71)⟩,⟨Z1082,(R Z5241 u114 114),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5822,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z485,(R Z4473 u100 100),Z485,Z485⟩,⟨(R u121 Z1271 121),(R Z5353 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2216 108),Z6146,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3380,(R Z7043 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z705,Z4670,Z705,Z705⟩,⟨Z1571,Z5477,Z1571,Z1571⟩,⟨Z2430,Z6630,Z2430,Z2430⟩,⟨Z3618,(R Z7251 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3868,Z7581,(R (R Z166 u12 12) u20 20)⟩,⟨Z907,(R Z5019 u124 124),Z907,Z907⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5697 u100 100) u114 114),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2842,Z6822,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z362 71),Z4283,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z5848 u124 124),Z2048,Z2048⟩,⟨(R u126 Z3202 126),Z6929,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z535,(R (R Z4508 u100 100) u124 124),Z535,Z535⟩,⟨Z1341,(R Z5384 u114 114),Z1341,Z1341⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6306,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,⟨Z3430,Z7079,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4702 u115 115) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1591 93),(R Z5504 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2452,Z6723,Z2452,Z2452⟩,⟨Z3661,Z7300,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40057 ok40057)
