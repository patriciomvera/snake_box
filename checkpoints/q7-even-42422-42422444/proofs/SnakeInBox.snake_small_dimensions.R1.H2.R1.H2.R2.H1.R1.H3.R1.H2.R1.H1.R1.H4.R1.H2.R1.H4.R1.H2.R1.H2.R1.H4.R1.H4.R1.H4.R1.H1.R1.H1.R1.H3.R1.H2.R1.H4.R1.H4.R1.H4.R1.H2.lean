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
private def s21971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863184614424630) (lf 57349) (lf 57349)) (node (lf 11879620745) (lf 7231871355800711905300) (lf 11879620745) (lf 11879620745)) (lf 122609976631495) (lf 3424597)) (node (node (lf 106507) (lf 6124949611188743929864) (lf 106507) (lf 106507)) (node (lf 169328347856916) (lf 8781532967083465801750) (lf 169328347856916) (lf 169328347856916)) (lf 6913040483) (lf 3490021387)) (node (node (lf 12013707411) (lf 7453250292487068925960) (lf 12013707411) (lf 12013707411)) (node (lf 15235326147) (lf 999900283486847014) (lf 15235326147) (lf 15235326147)) (lf 8523800663) (lf 119852807585820)) (node (node (lf 10805829783) (lf 6272631652368769122316) (lf 10805829783) (lf 10805829783)) (lf 6375989319) (lf 3277083) (lf 6711476268))) (node (node (node (lf 1335429) (lf 1053965465221333056) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 891813891221798932) (lf 26941055131685) (lf 26941055131685)) (lf 122610245066955) (lf 3440993)) (node (node (lf 647185) (lf 7231790284410349322248) (lf 647185) (lf 647185)) (node (lf 135802505322663) (lf 8191246166121964421146) (lf 135802505322663) (lf 135802505322663)) (lf 13355938164155175485482) (lf 139646432804875)) (node (node (lf 1237015) (lf 7674728314962298044424) (lf 1237015) (lf 1237015)) (node (lf 47833655337027) (lf 882806693846089776) (lf 47833655337027) (lf 47833655337027)) (lf 1720444884563640382) (lf 116554944118812)) (node (node (lf 87046201075363972919820304) (lf 7453250294686092181516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12396644407632502259728) (lf 3326247) (lf 117654589980716))) (node (node (node (lf 1409392645) (lf 981901273710936148) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 8781559987581718446100) (lf 7449468967) (lf 7449468967)) (lf 69825364418639) (lf 3391859)) (node (node (lf 1695903) (lf 7674521149379438624776) (lf 1695903) (lf 1695903)) (node (lf 12013887643) (lf 7305703374689027883040) (lf 12013887643) (lf 12013887643)) (lf 13503584176538449985582) (lf 128651921014856)) (node (node (lf 1515669) (lf 828743704692031500) (lf 1515669) (lf 1515669)) (node (lf 44535120437257) (lf 999907981276201030) (lf 44535120437257) (lf 44535120437257)) (lf 3449251) (lf 4295393324)) (node (node (lf 11476983971) (lf 5903633724897170210836) (lf 11476983971) (lf 11476983971)) (lf 14430150867) (lf 3350935) (lf 8053882924))) (node (node (node (lf 188423) (lf 119854821310554) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 6493992586751244533782) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9371954918371161194654) (lf 3383707)) (node (node (lf 11879456909) (lf 7674566185375712411656) (lf 11879456909) (lf 11879456909)) (node (lf 17114325151) (lf 828755800930730020) (lf 17114325151) (lf 17114325151)) (lf 811091) (lf 123154362990688)) (node (node (lf 1279039888305635348) (lf 7674521151578461880332) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 14027415693) (lf 3260687) (lf 100063611633708)) (node (node (lf 10847144907794593103878) (lf 6125039689778361270292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 117112082825364) (lf 3424585) (lf 117654455762996)))) (node (node (node (node (lf 548869) (lf 1008906378800791606) (lf 548869) (lf 548869)) (node (lf 1351817) (lf 8781397857995132813332) (lf 1351817) (lf 1351817)) (lf 15101255893) (lf 3359063)) (node (node (lf 1155211) (lf 7010393326728413020168) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 6272613645666841002010) (lf 34638307581975) (lf 34638307581975)) (lf 15772442787) (lf 9060286508)) (node (node (lf 12013756563) (lf 7674638242969750470664) (lf 12013756563) (lf 12013756563)) (node (lf 14161633475) (lf 8191237165519779430438) (lf 14161633475) (lf 14161633475)) (lf 7986667575) (lf 128649974349852)) (node (node (lf 12819095707) (lf 7674584201973245181964) (lf 12819095707) (lf 12819095707)) (lf 14027448519) (lf 3490077) (lf 139646433034284))) (node (node (node (lf 1597575) (lf 1144042956669141056) (lf 1597575) (lf 1597575)) (node (lf 3288703013) (lf 7305766418486741418004) (lf 3288703013) (lf 3288703013)) (lf 122060489244826) (lf 3359079)) (node (node (lf 81605370723245044590002182) (lf 8191020976244990836744) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 828752502127362080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 130857656139946) (lf 8053489675)) (node (node (lf 10256777044239291965446) (lf 7674737322161552801800) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 56630687899719) (lf 7674728336952530599984) (lf 56630687899719) (lf 56630687899719)) (lf 140203773386943) (lf 1053959967663112220)) (node (node (lf 123156108132496) (lf 7010555458514021908492) (lf 123156108132496) (lf 123156108132496)) (lf 15101206735) (lf 3178801) (lf 1008926169741606956))) (node (node (node (lf 4630683653) (lf 116556286427220) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 6272586621870053474326) (lf 12819243183) (lf 12819243183)) (lf 105785658223678075989245982) (lf 3252619)) (node (node (lf 1140957193) (lf 6272586614173472079880) (lf 1140957193) (lf 1140957193)) (node (lf 35738356211743) (lf 909828290536620064) (lf 35738356211743) (lf 35738356211743)) (lf 16040943791) (lf 116554944118795)) (node (node (lf 1269787) (lf 7453151215494289850380) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 7674737351848366751806) (lf 1663051) (lf 1663051)) (lf 3227913) (lf 6711312428)) (node (node (lf 15235113123) (lf 6493929535256949604372) (lf 15235113123) (lf 15235113123)) (lf 14698602707) (lf 3522881) (lf 128650914381868))) (node (node (node (lf 1237127) (lf 123153356193888) (lf 1237127) (lf 1237127)) (node (lf 1450129) (lf 7231871356900223533078) (lf 1450129) (lf 1450129)) (lf 1843297) (lf 117656804573195)) (node (node (lf 14026940553) (lf 7010501413119470108680) (lf 14026940553) (lf 14026940553)) (node (lf 35738356162593) (lf 855785095276511268) (lf 35738356162593) (lf 35738356162593)) (lf 2023651) (lf 128649974808587)) (node (node (lf 1302559) (lf 6272586616372495335436) (lf 1302559) (lf 1302559)) (lf 114362766885004) (lf 3195157) (lf 117653516058668)) (node (node (lf 12282355879) (lf 7453205263087864905748) (lf 12282355879) (lf 12282355879)) (lf 52232641372183) (lf 3195211) (lf 123152013983796)))) (node (node (node (node (lf 548875) (lf 100063612010550) (lf 548875) (lf 548875)) (node (lf 1515657) (lf 7453250299084138692628) (lf 1515657) (lf 1515657)) (lf 15034138836) (lf 3391835)) (node (node (lf 1155085) (lf 7674476113383164837896) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 6272640667264605274138) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1603336999258325028) (lf 6711246855)) (node (node (lf 29139004465171) (lf 936849886690279432) (lf 29139004465171) (lf 29139004465171)) (node (lf 55530236715075) (lf 7674755353052736733222) (lf 55530236715075) (lf 55530236715075)) (lf 139654554370230) (lf 128649974415388)) (node (node (lf 14966841503) (lf 7231871351402665394188) (lf 14966841503) (lf 14966841503)) (lf 14966972619) (lf 3244321) (lf 116554944118828))) (node (node (node (lf 1335443) (lf 119853479051336) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 7674728321559367811092) (lf 3288719403) (lf 3288719403)) (lf 53332690034775) (lf 3441003)) (node (node (lf 1433745) (lf 6051207670890045292552) (lf 1433745) (lf 1433745)) (node (lf 1564851) (lf 7674584212968361459744) (lf 1564851) (lf 1564851)) (lf 876589) (lf 6711410699)) (node (node (lf 14429905047) (lf 8191291192222633558024) (lf 14429905047) (lf 14429905047)) (node (lf 963883583311200390) (lf 891817192172601406) (lf 963883583311200390) (lf 963883583311200390)) (lf 140203706269886) (lf 6845923356)) (node (node (lf 6644080675) (lf 891813890684928012) (lf 6644080675) (lf 6644080675)) (lf 15101206673) (lf 3391797) (lf 1144034160575987756))) (node (node (node (lf 10000375941) (lf 117654590095446) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 6125039690877872898070) (lf 16040452267) (lf 16040452267)) (lf 140202833862815) (lf 3449251)) (node (node (lf 2214731785) (lf 6125039683181291503624) (lf 2214731785) (lf 2214731785)) (node (lf 11732417495893667069982) (lf 7305793446681575456800) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1144045712696787118) (lf 117655797940235)) (node (node (lf 10671579283) (lf 5903633720499123699724) (lf 10671579283) (lf 10671579283)) (lf 14698537163) (lf 3178765) (lf 100059853537324)) (node (node (lf 29140078338053) (lf 7453160227091591118868) (lf 29140078338053) (lf 29140078338053)) (lf 14698569875) (lf 3227973) (lf 100063611633716))) (node (node (node (lf 1188959098322862084) (lf 139646433280100) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691405347) (lf 7674638250666331865110) (lf 3691405347) (lf 3691405347)) (lf 1585320401457250336) (lf 6711115783)) (node (node (lf 7674638256168252833928) (lf 7010510420318724866056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1597507) (lf 8781415882289246978086) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 1144042956669140999)) (node (node (lf 6375612447) (lf 6125039685380314759180) (lf 6375612447) (lf 6375612447)) (lf 1695823) (lf 3211543) (lf 6845628460)) (node (node (lf 12416508069) (lf 6125057704176870785044) (lf 12416508069) (lf 12416508069)) (lf 12618104419007622332438) (lf 3178833) (lf 139646433263668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116554944118848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 7453277320681902964756) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1558297154224275530) (lf 3318163)) (node (node (lf 9887652997286160605194) (lf 5903624711100845686792) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101717107859607) (lf 7453250302382673575962) (lf 101717107859607) (lf 101717107859607)) (lf 13208400238163494748198) (lf 128649974349835)) (node (node (lf 10182981046450943836164) (lf 7305766411889671651336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14295802051) (lf 891813892698193962) (lf 14295802051) (lf 14295802051)) (lf 3080313) (lf 4832362524)) (node (node (lf 53328528777233) (lf 6494019602851450667020) (lf 53328528777233) (lf 53328528777233)) (lf 16040845519) (lf 3211559) (lf 1144030862041055276))) (node (node (node (lf 872488965) (lf 8053882952) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 7674737328758622568468) (lf 3154468903) (lf 3154468903)) (lf 69825498701903) (lf 3309935)) (node (node (lf 1302663) (lf 828744803935240200) (lf 1302663) (lf 1302663)) (node (lf 1400987) (lf 7674593220167616217120) (lf 1400987) (lf 1400987)) (lf 61030076833839) (lf 117653516124167)) (node (node (lf 1237129) (lf 6051198665889813790732) (lf 1237129) (lf 1237129)) (node (lf 963883583311200390) (lf 999906881764573252) (lf 963883583311200390) (lf 963883583311200390)) (lf 3227907) (lf 128649974824988)) (node (node (lf 11208532131) (lf 7674737324360576057356) (lf 11208532131) (lf 11208532131)) (lf 6107619411) (lf 3162431) (lf 123153356161068))) (node (node (node (lf 13221798021) (lf 9371999949413457674326) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 7305631311597431685142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 140202699579599) (lf 3187075)) (node (node (lf 5436088337) (lf 7010483398720960593928) (lf 5436088337) (lf 5436088337)) (node (lf 12819292335) (lf 8191246169420499304480) (lf 12819292335) (lf 12819292335)) (lf 15973613744) (lf 123152013983751)) (node (node (lf 18143888236565) (lf 6493929530858903093260) (lf 18143888236565) (lf 18143888236565)) (lf 15772377291) (lf 3326221) (lf 981884780365135916)) (node (node (lf 30239724199971) (lf 828747003763834900) (lf 30239724199971) (lf 30239724199971)) (lf 1531270608053633044) (lf 3260743) (lf 128649974579252))) (node (node (node (lf 1188989885118226438) (lf 5460866824533992112136) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1466531) (lf 7231979443291280621590) (lf 1466531) (lf 1466531)) (lf 123710025113761) (lf 128651921014812)) (node (node (lf 1812127763) (lf 8191102041038283653128) (lf 1812127763) (lf 1812127763)) (node (lf 97322144410151951708749891) (lf 882806693175001126) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 8523817079) (lf 4295327772)) (node (node (lf 4228112407) (lf 7231844329804901122060) (lf 4228112407) (lf 4228112407)) (lf 7449747535) (lf 3326231) (lf 116553870278700)) (node (node (lf 12416508041) (lf 7674584206371291693076) (lf 12416508041) (lf 12416508041)) (lf 16577716439) (lf 3293521) (lf 1053942375476887606))))) (node (node (node (node (node (lf 90117) (lf 963870382527004726) (lf 90117) (lf 90117)) (node (lf 1450149) (lf 7305658332095684329492) (lf 1450149) (lf 1450149)) (lf 135804653068487) (lf 3473749)) (node (node (lf 221195) (lf 6272523563778688778248) (lf 221195) (lf 221195)) (node (lf 169328347742228) (lf 7674737329858134196246) (lf 169328347742228) (lf 169328347742228)) (lf 6778806339) (lf 9060220972)) (node (node (lf 14161191059) (lf 828759097586614280) (lf 14161191059) (lf 14161191059)) (node (lf 13624729795) (lf 1071957877524906022) (lf 13624729795) (lf 13624729795)) (lf 8523800631) (lf 123151745122332)) (node (node (lf 12819112095) (lf 828752500785184780) (lf 12819112095) (lf 12819112095)) (lf 7449731143) (lf 3375389) (lf 6845693996))) (node (node (node (lf 1597573) (lf 6845923392) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 909828289731313684) (lf 26941055131661) (lf 26941055131661)) (lf 122610245066907) (lf 3490145)) (node (node (lf 385055) (lf 7305577260705321746440) (lf 385055) (lf 385055)) (node (lf 7010591510958326464662) (lf 6125057710773940551712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407411962059) (lf 9060220980)) (node (node (lf 47832447049751) (lf 8191237149027105013768) (lf 47832447049751) (lf 47832447049751)) (node (lf 56629748359235) (lf 891813893100847152) (lf 56629748359235) (lf 56629748359235)) (lf 1720444884563509310) (lf 1053958868151468060)) (node (node (lf 10625756967207516225552) (lf 7674611223571009454092) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1513254010252492816) (lf 3162411) (lf 1053959967663112236))) (node (node (node (lf 2483134469) (lf 1008922871475208276) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 8191291198819703324692) (lf 7449600047) (lf 7449600047)) (lf 69825364418591) (lf 3424627)) (node (node (lf 1695919) (lf 8191029983444245594120) (lf 1695919) (lf 1695919)) (node (lf 104465551409306) (lf 7674638256163890004000) (lf 104465551409306) (lf 104465551409306)) (lf 13503584176538181550126) (lf 139646433034247)) (node (node (lf 1319049) (lf 7010429357724455305228) (lf 1319049) (lf 1319049)) (node (lf 1477224663142154308) (lf 1071965575314260038) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3383707) (lf 4832264236)) (node (node (lf 12013854883) (lf 6051207677487115059220) (lf 12013854883) (lf 12013854883)) (lf 14698586323) (lf 3408193) (lf 139646433263660))) (node (node (node (lf 319495) (lf 1144034160576069722) (lf 319495) (lf 319495)) (node (lf 1369121227842879504) (lf 828752501456273430) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 9371954918371161129118) (lf 3441023)) (node (node (lf 14026940557) (lf 8191075019440519381000) (lf 14026940557) (lf 14026940557)) (node (lf 140200551833775) (lf 7453250307880231714852) (lf 140200551833775) (lf 140200551833775)) (lf 811059) (lf 123153356161035)) (node (node (lf 1279039888305635340) (lf 8191029985643268849676) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 13624713357) (lf 3293455) (lf 1144014369366392876)) (node (node (lf 10847144912193109417990) (lf 6272613642368306118676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1761367) (lf 3457353) (lf 1053959967663112244)))) (node (node (node (node (lf 548871) (lf 1008906380142968886) (lf 548871) (lf 548871)) (node (lf 12416589961) (lf 6494019607249497178132) (lf 12416589961) (lf 12416589961)) (lf 1761493) (lf 3424599)) (node (node (lf 1269899) (lf 7231754255613330292744) (lf 1269899) (lf 1269899)) (node (lf 11437260579116744491030) (lf 828750302701420570) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 128658095751330) (lf 116553870049291)) (node (node (lf 14161240211) (lf 8781442887394336833544) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 8781532975879558823974) (lf 15235375299) (lf 15235375299)) (lf 17114783959) (lf 8053424156)) (node (node (lf 14966579355) (lf 8781388846397831544844) (lf 14966579355) (lf 14966579355)) (lf 14966989007) (lf 3522845) (lf 963886874261880876))) (node (node (node (lf 1204363) (lf 116554944118856) (lf 1204363) (lf 1204363)) (node (lf 3288702989) (lf 7674701299961603538964) (lf 3288702989) (lf 3288702989)) (lf 122060489179290) (lf 3408231)) (node (node (lf 1187979) (lf 8781316786604770230280) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 7010501426313609642016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 130857655943338) (lf 100062269456395)) (node (node (lf 84023517546408279781031942) (lf 8191246156226359771144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98530627489893313900199942) (lf 8191237171017337569328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140204243271902) (lf 119853479051292)) (node (node (lf 1335331) (lf 7231916387398939181068) (lf 1335331) (lf 1335331)) (lf 1712335) (lf 3211569) (lf 119853479051308))) (node (node (node (lf 9463472261) (lf 1144030862041186388) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 7305604289999667413014) (lf 16040468655) (lf 16040468655)) (lf 123710025195735) (lf 3375481)) (node (node (lf 2214731789) (lf 7231817306008113594376) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956087) (lf 936849888300892192) (lf 69823350956087) (lf 69823350956087)) (lf 17114718415) (lf 116556286296075)) (node (node (lf 10404098780955983101962) (lf 7674512144379207122956) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12175256455500754599946) (lf 8191246189211708604484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3260681) (lf 128649974415404)) (node (node (lf 8338730055520019054755) (lf 828744804740546580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430134467) (lf 3547567) (lf 1144042956669141036))) (node (node (node (lf 1368199) (lf 1144037459110953056) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 7231889371298733047830) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 123154362793995)) (node (node (lf 11879587985) (lf 7674584199774221926408) (lf 11879587985) (lf 11879587985)) (node (lf 175926223028272) (lf 7674728330355460833316) (lf 175926223028272) (lf 175926223028272)) (lf 2023635) (lf 9060679780)) (node (node (lf 2214846491) (lf 828747003226963980) (lf 2214846491) (lf 2214846491)) (lf 13960298636) (lf 3227925) (lf 119852807749676)) (node (node (lf 100617059360931) (lf 7674566191972782178324) (lf 100617059360931) (lf 100617059360931)) (lf 65427317907479) (lf 3244363) (lf 6845923380)))) (node (node (node (node (lf 286739) (lf 1144014369366769718) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 828759098391920660) (lf 828759099600830600) (lf 828759099600830600)) (lf 1794139) (lf 3440987)) (node (node (lf 80999653353768227677749252) (lf 8190984947447971807240) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957927) (lf 828753601236353050) (lf 101717107957927) (lf 101717107957927)) (lf 61029808136231) (lf 6711246859)) (node (node (lf 46732801122323) (lf 999900281473581064) (lf 46732801122323) (lf 46732801122323)) (node (lf 55531042054213) (lf 8781559997477323096102) (lf 55531042054213) (lf 55531042054213)) (lf 25233924214) (lf 100062269456412)) (node (node (lf 1318945) (lf 7305658327697637818380) (lf 1318945) (lf 1318945)) (lf 16040714443) (lf 3277089) (lf 116555078336556))) (node (node (node (lf 1597587) (lf 123152013983816) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 8191237155624174780436) (lf 3288719399) (lf 3288719399)) (lf 69825498701915) (lf 3211631)) (node (node (lf 1695889) (lf 6124994647185017716744) (lf 1695889) (lf 1695889)) (node (lf 1564843) (lf 6494001599448057430048) (lf 1564843) (lf 1564843)) (lf 827437) (lf 9328951360)) (node (node (lf 7896026205551422750854) (lf 5534689831825006821388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 113263053914246) (lf 909831590682116158) (lf 113263053914246) (lf 113263053914246)) (lf 3162371) (lf 128649974808604)) (node (node (lf 2886000675) (lf 936849886958714892) (lf 2886000675) (lf 2886000675)) (lf 1728595) (lf 3424565) (lf 123152013983788))) (node (node (node (lf 13221601413) (lf 1053959967663226966) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 6493974572352735019030) (lf 12819226791) (lf 12819226791)) (lf 140202699612375) (lf 3473785)) (node (node (lf 3288473609) (lf 6272613635771236352008) (lf 3288473609) (lf 3288473609)) (node (lf 11732696719620923834398) (lf 7674728328156437577760) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1958097) (lf 119853479051275)) (node (node (lf 14698143899) (lf 6051207673089068548108) (lf 14698143899) (lf 14698143899)) (lf 15772278987) (lf 3195149) (lf 100060390408236)) (node (node (lf 55528894341157) (lf 7674521155976508391444) (lf 55528894341157) (lf 55528894341157)) (lf 1744981) (lf 3162439) (lf 6711410740))) (node (node (node (lf 9740205138888510980100) (lf 128650914381924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499315) (lf 882806692101259286) (lf 1499315) (lf 1499315)) (lf 193520556703776) (lf 9060515868)) (node (node (lf 1204243) (lf 7231871349203642138632) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 828759099599880230) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 1144042956669141003)) (node (node (lf 2080595991) (lf 6272613637970259607564) (lf 2080595991) (lf 2080595991)) (lf 5436465227) (lf 3227927) (lf 128649974513708)) (node (node (lf 1368229) (lf 6493992585651732906004) (lf 1368229) (lf 1368229)) (lf 14967038163) (lf 3211601) (lf 128649974825012)))) (node (node (node (node (lf 1106053) (lf 117654455763008) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 7674638249566820237332) (lf 15772016811) (lf 15772016811)) (lf 1558297154224275482) (lf 3342687)) (node (node (lf 9731940485) (lf 6124985639985762959368) (lf 9731940485) (lf 9731940485)) (node (lf 135802102669479) (lf 891813891624452122) (lf 135802102669479) (lf 135802102669479)) (lf 1925227) (lf 8053424135)) (node (node (lf 14295408787) (lf 8781505937789120135176) (lf 14295408787) (lf 14295408787)) (node (lf 14295801989) (lf 7453376411968333201450) (lf 14295801989) (lf 14295801989)) (lf 2089087) (lf 6711410716)) (node (node (lf 53330676293661) (lf 828755799320117260) (lf 53330676293661) (lf 53330676293661)) (lf 1712209) (lf 3227943) (lf 981902372551442476))) (node (node (node (lf 1409359877) (lf 139646433263688) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 8191246162823429537812) (lf 4228243499) (lf 4228243499)) (lf 69825498701855) (lf 3342703)) (node (node (lf 1433735) (lf 7231799291609604079624) (lf 1433735) (lf 1433735)) (node (lf 12819259563) (lf 7305676353091263610912) (lf 12819259563) (lf 12819259563)) (lf 69826438291535) (lf 6711476231)) (node (node (lf 1515671) (lf 6124985642184786214924) (lf 1515671) (lf 1515671)) (node (lf 44535120453701) (lf 1071964475802632260) (lf 44535120453701) (lf 44535120453701)) (lf 3260675) (lf 128650914381852)) (node (node (lf 11476967587) (lf 8191246158425383026700) (lf 11476967587) (lf 11476967587)) (lf 5839151171) (lf 3244351) (lf 1144037459110920236))) (node (node (node (lf 7231862348606289805445) (lf 1008926170010091610) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 7674566193072293806102) (lf 1450033) (lf 1450033)) (lf 140202699579551) (lf 3219847)) (node (node (lf 5436219409) (lf 7231844327605877866504) (lf 5436219409) (lf 5436219409)) (node (lf 12819292319) (lf 7674755349754201849888) (lf 12819292319) (lf 12819292319)) (lf 974947) (lf 123154362826848)) (node (node (lf 18143888236557) (lf 7231799293808627335180) (lf 18143888236557) (lf 18143888236557)) (lf 129207314768067) (lf 3162383) (lf 1008906378532012076)) (node (node (lf 56628540137507) (lf 7305604288900155785236) (lf 56628540137507) (lf 56628540137507)) (lf 186922681532436) (lf 3293511) (lf 139646433034292))) (node (node (node (lf 1122437) (lf 5534653800828964536328) (lf 1122437) (lf 1122437)) (node (lf 1466515) (lf 8191210135125922136086) (lf 1466515) (lf 1466515)) (lf 15101206689) (lf 9060679708)) (node (node (lf 3422740499) (lf 8781397851398063046664) (lf 3422740499) (lf 3422740499)) (node (lf 13356277955) (lf 891813892429758502) (lf 13356277955) (lf 13356277955)) (lf 8121147495) (lf 4832198684)) (node (node (lf 6375596055) (lf 7305631306099873546252) (lf 6375596055) (lf 6375596055)) (lf 5302214727) (lf 3162395) (lf 117653516124204)) (node (node (lf 1515687) (lf 6272640663966070390804) (lf 1515687) (lf 1515687)) (lf 14967038103) (lf 3342673) (lf 100063611715638))))) (node (node (node (node (node (lf 155653) (lf 963870383869182006) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 7453232284685629177876) (lf 12416491657) (lf 12416491657)) (lf 122609976533143) (lf 3490133)) (node (node (lf 352267) (lf 6493884492663606050824) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 8191246163922941165590) (lf 1499191) (lf 1499191)) (lf 7181492323) (lf 4295327755)) (node (node (lf 10403111059) (lf 7010555456314998652936) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 8781505954281794551846) (lf 14161600707) (lf 14161600707)) (lf 7986798679) (lf 6711246876)) (node (node (lf 14966595743) (lf 7010501415318493364236) (lf 14966595743) (lf 14966595743)) (lf 7449862223) (lf 3391773) (lf 128649974579244))) (node (node (node (lf 1204359) (lf 128649974808640) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 936849887495585812) (lf 24741897609229) (lf 24741897609229)) (lf 122610245001371) (lf 3514795)) (node (node (lf 647199) (lf 7453151213295266594824) (lf 647199) (lf 647199)) (node (lf 9076653869361651925158) (lf 6272631663363885400096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407411765419) (lf 123154362794036)) (node (node (lf 10256632915856606773254) (lf 8781532959386884407304) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 47834058006599) (lf 909828291610361904) (lf 47834058006599) (lf 47834058006599)) (lf 140204310388959) (lf 981902372551442460)) (node (node (lf 15100813471) (lf 8191120057635816423436) (lf 15100813471) (lf 15100813471)) (lf 1513262256791076880) (lf 3195179) (lf 117655797940268))) (node (node (node (lf 4630618117) (lf 116555078467668) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 8781587009179482718228) (lf 11879702699) (lf 11879702699)) (lf 105784551419033653416149022) (lf 3473779)) (node (node (lf 7600842271574581133446) (lf 8781325793804024987656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1564735) (lf 882806692772347936) (lf 1564735) (lf 1564735)) (lf 17114718443) (lf 1008922873824018516)) (node (node (lf 1515681) (lf 7231790286609372577804) (lf 1515681) (lf 1515681)) (node (lf 1477220814650114056) (lf 999913478834339920) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3178761) (lf 119852807651372)) (node (node (lf 15235080355) (lf 6124994653782087483412) (lf 15235080355) (lf 15235080355)) (lf 14295916739) (lf 3440961) (lf 8053899308))) (node (node (node (lf 581639) (lf 123152148234336) (lf 581639) (lf 581639)) (node (lf 1369129474381430800) (lf 7674584207470803320854) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 9371954918370892693662) (lf 100064618266635)) (node (node (lf 10805715081) (lf 8781370829800298774536) (lf 10805715081) (lf 10805715081)) (node (lf 140200551833759) (lf 828759099465662500) (lf 140200551833759) (lf 140200551833759)) (lf 679987) (lf 6845923339)) (node (node (lf 1279038238836817932) (lf 8781325796003048243212) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14027366541) (lf 3326223) (lf 4832362540)) (node (node (lf 88859811120685952352403462) (lf 828750302298767380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 52232641470487) (lf 3490121) (lf 117655797940276)))) (node (node (node (node (lf 155659) (lf 100062404050998) (lf 155659) (lf 155659)) (node (lf 1515697) (lf 828755799856988180) (lf 1515697) (lf 1515697)) (lf 1843415) (lf 3490135)) (node (node (lf 1400971) (lf 7305541231908302716936) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578646) (lf 7305631313796454940698) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6778806309) (lf 119852807585803)) (node (node (lf 7748434236364146507923) (lf 882806691161735176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 7674737338654227218470) (lf 1613893) (lf 1613893)) (lf 17114783927) (lf 139646432804892)) (node (node (lf 12819095703) (lf 6494001588452941152268) (lf 12819095703) (lf 12819095703)) (lf 16040730831) (lf 3178785) (lf 981901273039798316))) (node (node (node (lf 1335435) (lf 1144030862041055304) (lf 1335435) (lf 1335435)) (node (lf 3020201997) (lf 7305793440084505690132) (lf 3020201997) (lf 3020201997)) (lf 120410617757850) (lf 3457383)) (node (node (lf 1187975) (lf 5682272789415183171592) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 7231862355198526914592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 129207784521898) (lf 100064887078966)) (node (node (lf 12282159251) (lf 8781541966586139164680) (lf 12282159251) (lf 12282159251)) (node (lf 98531217785703672605851654) (lf 8191246178216592326704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140204243271870) (lf 1053962166686400540)) (node (node (lf 2617548835) (lf 7305703363693911605260) (lf 2617548835) (lf 2617548835)) (lf 1843409) (lf 3244337) (lf 1053962166686400556))) (node (node (node (lf 11074084997) (lf 981902373222563926) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 8191048005539336503318) (lf 11745452199) (lf 11745452199)) (lf 140202833862875) (lf 3408249)) (node (node (lf 3288473613) (lf 7305604282303086018568) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956079) (lf 1071957877122252832) (lf 69823350956079) (lf 69823350956079)) (lf 17114718383) (lf 1008923973335646294)) (node (node (lf 85232590831888008332066826) (lf 8191020978444014092300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12175328513094792527882) (lf 3293449) (lf 8053489708)) (node (node (lf 1351717) (lf 7231799298206673846292) (lf 1351717) (lf 1351717)) (lf 14430134419) (lf 3457347) (lf 139646433427500))) (node (node (node (lf 1630343) (lf 128649974825060) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 7453250300183650320406) (lf 3691421747) (lf 3691421747)) (lf 193520556818512) (lf 2953019403)) (node (node (lf 14027071633) (lf 6494001586253917896712) (lf 14027071633) (lf 14027071633)) (node (lf 175926223028256) (lf 8191246171619522560036) (lf 175926223028256) (lf 175926223028256)) (lf 2023603) (lf 139646433263627)) (node (node (lf 2214846487) (lf 7305604284502109274124) (lf 2214846487) (lf 2214846487)) (lf 13557596300) (lf 3277077) (lf 123151745286188)) (node (node (lf 819750800901554310) (lf 8191075026037589147668) (lf 819750800901554310) (lf 819750800901554310)) (lf 12618104422856248672326) (lf 3293515) (lf 128649974808628)))) (node (node (node (node (lf 548883) (lf 6711476288) (lf 548883) (lf 548883)) (node (lf 10994466657705893576714) (lf 7231916391796985692180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 52232909840411) (lf 3539291)) (node (node (lf 9887580933094851559428) (lf 8781280757807751200776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015777091751) (lf 6494019610548032061466) (lf 105015777091751) (lf 105015777091751)) (lf 13208400242012121219142) (lf 6845464587)) (node (node (lf 29139004465157) (lf 1071957875511640072) (lf 29139004465157) (lf 29139004465157)) (node (lf 11953868501719538221060) (lf 8191291208715307974694) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 25233924214) (lf 1053942375476805660)) (node (node (lf 35736342749213) (lf 7453232280287582666764) (lf 35736342749213) (lf 35736342749213)) (lf 14966972615) (lf 3326241) (lf 1053958868151468076))) (node (node (node (lf 1597603) (lf 1144037459110920264) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 8781532965983954173972) (lf 4228259887) (lf 4228259887)) (lf 53332690001999) (lf 3244399)) (node (node (lf 1302667) (lf 6272568599774962565128) (lf 1302667) (lf 1302667)) (node (lf 1564827) (lf 828753601639006240) (lf 1564827) (lf 1564827)) (lf 1957999) (lf 9060679744)) (node (node (lf 1237141) (lf 5682263784414951669772) (lf 1237141) (lf 1237141)) (node (lf 117661100425350) (lf 891820490707484740) (lf 117661100425350) (lf 117661100425350)) (lf 3187075) (lf 8053882908)) (node (node (lf 3422871587) (lf 7305766414088694906892) (lf 3422871587) (lf 3422871587)) (lf 5839167571) (lf 3522869) (lf 123152148201516))) (node (node (node (lf 11074183301) (lf 117655798054998) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 7010483406417541988374) (lf 16040452263) (lf 16040452263)) (lf 122610245099679) (lf 3506553)) (node (node (lf 5435957257) (lf 6493974564656153624584) (lf 5435957257) (lf 5435957257)) (node (lf 96114251527134608588390430) (lf 7453376406470775062560) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16040730801) (lf 119855828107354)) (node (node (lf 14698111123) (lf 6124994649384040972300) (lf 14698111123) (lf 14698111123)) (lf 14698504387) (lf 3244301) (lf 954863182198259756)) (node (node (lf 11074289796) (lf 8781325800401094754324) (lf 11074289796) (lf 11074289796)) (lf 186922681647172) (lf 3211591) (lf 128649974513716))) (node (node (node (lf 9740205138888510980100) (lf 1144042956669141092) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388643) (lf 891813891356016662) (lf 12282388643) (lf 12282388643)) (lf 15101321425) (lf 6711115787)) (node (node (lf 1543675923) (lf 7305658325498614562824) (lf 1543675923) (lf 1543675923)) (node (lf 5033730115) (lf 7231916401692590342182) (lf 5033730115) (lf 5033730115)) (lf 135255098540210) (lf 3490021404)) (node (node (lf 4228112411) (lf 6493974566855176880140) (lf 4228112411) (lf 4228112411)) (lf 5436465223) (lf 3277079) (lf 8053588012)) (node (node (lf 12416589991) (lf 7231862348601457147924) (lf 12416589991) (lf 12416589991)) (lf 14430134471) (lf 3244369) (lf 128650914381876)))) (node (node (node (node (lf 1138821) (lf 119853479051328) (lf 1138821) (lf 1138821)) (node (lf 15771984035) (lf 8781442893991406600212) (lf 15771984035) (lf 15771984035)) (lf 1558295504352788506) (lf 3375457)) (node (node (lf 79174300680324) (lf 6493920521460625080328) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015642841255) (lf 909828290133966874) (lf 105015642841255) (lf 105015642841255)) (lf 7449960523) (lf 9329115180)) (node (node (lf 14295408773) (lf 7305793433487435923464) (lf 14295408773) (lf 14295408773)) (node (lf 116561454579844) (lf 7674737340853250474026) (lf 116561454579844) (lf 116561454579844)) (lf 69826438225983) (lf 6711476252)) (node (node (lf 10625612834976808796176) (lf 7010528436916257636364) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 53331750412361) (lf 3260711) (lf 1008923970718318636))) (node (node (node (lf 2483101701) (lf 1144042956669141064) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 8781541973183208931348) (lf 7449468971) (lf 7449468971)) (lf 52232909938767) (lf 3482023)) (node (node (lf 1695879) (lf 7305586267904576503816) (lf 1695879) (lf 1695879)) (node (lf 12819259547) (lf 7453250305681208459296) (lf 12819259547) (lf 12819259547)) (lf 69826438291503) (lf 9060515912)) (node (node (lf 1319061) (lf 6272559594774731063308) (lf 1319061) (lf 1319061)) (node (lf 40136939708425) (lf 909835988728627270) (lf 40136939708425) (lf 40136939708425)) (lf 3318163) (lf 1144042956669141020)) (node (node (lf 12013838499) (lf 8191291194421656813580) (lf 12013838499) (lf 12013838499)) (lf 5839151123) (lf 3309887) (lf 6845923372))) (node (node (node (lf 1105927) (lf 119853613351002) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 8191075027137100775446) (lf 35737416622125) (lf 35737416622125)) (lf 9371954918371161194702) (lf 3416479)) (node (node (lf 9731940489) (lf 7305631303900850290696) (lf 9731940489) (lf 9731940489)) (node (lf 17114325175) (lf 8191291205416773091360) (lf 17114325175) (lf 17114325175)) (lf 974931) (lf 123152013983755)) (node (node (lf 15944730714125) (lf 7305586270103599759372) (lf 15944730714125) (lf 15944730714125)) (lf 8634058124478159274122) (lf 3211535) (lf 100062269456428)) (node (node (lf 56628540203047) (lf 7453178241490100633620) (lf 56628540203047) (lf 56628540203047)) (lf 14295916741) (lf 3342663) (lf 116554944118836))) (node (node (node (lf 1187977) (lf 5682227753418909384712) (lf 1187977) (lf 1187977)) (node (lf 29140480991253) (lf 7305793441184017317910) (lf 29140480991253) (lf 29140480991253)) (lf 123709957996704) (lf 8053293067)) (node (node (lf 5570224147) (lf 7231889363602151653384) (lf 5570224147) (lf 5570224147)) (node (lf 13624713411) (lf 909828290939273254) (lf 13624713411) (lf 13624713411)) (lf 8121147479) (lf 116553870049308)) (node (node (lf 6375858207) (lf 7453205258689818394636) (lf 6375858207) (lf 6375858207)) (lf 6375989323) (lf 3195163) (lf 119852807815212)) (node (node (lf 1368201) (lf 6494001592850987663380) (lf 1368201) (lf 1368201)) (lf 16577650887) (lf 3375445) (lf 100062269603894))))) (node (node (node (node (node (lf 286725) (lf 981884781036519478) (lf 286725) (lf 286725)) (node (lf 1515685) (lf 7674593213570546450452) (lf 1515685) (lf 1515685)) (lf 9076798001593970114710) (lf 3539285)) (node (node (lf 614411) (lf 828739306377019400) (lf 614411) (lf 614411)) (node (lf 30239992635415) (lf 6051252716781923729434) (lf 30239992635415) (lf 30239992635415)) (lf 15772442819) (lf 4832198663)) (node (node (lf 12013723795) (lf 7231916385199915925512) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 7674728331454972461094) (lf 15235342531) (lf 15235342531)) (lf 7986798647) (lf 6845464604)) (node (node (lf 10671579287) (lf 7453223273088327909388) (lf 10671579287) (lf 10671579287)) (lf 14027448523) (lf 3440925) (lf 8053653548))) (node (node (node (lf 1335431) (lf 8053882944) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1071957876316946452) (lf 26941055082509) (lf 26941055082509)) (lf 122060489244874) (lf 3391845)) (node (node (lf 647215) (lf 7674512142180183867400) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 6493992592248802672672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 130857656139978) (lf 6711312395)) (node (node (lf 10256777031044682629126) (lf 7453376393276635529224) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 56630151028807) (lf 936849889374634032) (lf 56630151028807) (lf 56630151028807)) (lf 140204310257855) (lf 117654455762972)) (node (node (lf 15100813457) (lf 828759097855049740) (lf 15100813457) (lf 15100813457)) (lf 12396644407632502259728) (lf 3309867) (lf 1144031961552699436))) (node (node (node (lf 2483200005) (lf 1053958868151599188) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 5903651740395191353366) (lf 11879702695) (lf 11879702695)) (lf 105785658228184424395685918) (lf 3506547)) (node (node (lf 1187857) (lf 5903651732698609958920) (lf 1187857) (lf 1187857)) (node (lf 35738356211759) (lf 891813892027105312) (lf 35738356211759) (lf 35738356211759)) (lf 16040943823) (lf 116554944118791)) (node (node (lf 828750302433935496) (lf 7305577262904345001996) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1477224663142154248) (lf 1071971072872398928) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3211529) (lf 123151745187884)) (node (node (lf 12013887651) (lf 6272568606372032331796) (lf 12013887651) (lf 12013887651)) (lf 14295916691) (lf 3506497) (lf 139646433280044))) (node (node (node (lf 1122439) (lf 1053965465221365856) (lf 1122439) (lf 1122439)) (node (lf 1450159) (lf 828753600967917590) (lf 1450159) (lf 1450159)) (lf 9371950412022486253726) (lf 9060286475)) (node (node (lf 11879456905) (lf 6493992579054663139336) (lf 11879456905) (lf 11879456905)) (node (lf 1144019320927797406) (lf 7674638258362913259556) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1666396739890462770) (lf 9328967780)) (node (node (lf 1279039888305586188) (lf 6051225687487578062860) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 13960298692) (lf 3178773) (lf 116553870213164)) (node (node (lf 12282290339) (lf 7305631310497920057364) (lf 12282290339) (lf 12282290339)) (lf 47834326425623) (lf 3162443) (lf 119853479051316)))) (node (node (node (node (lf 286731) (lf 1053942375477182518) (lf 286731) (lf 286731)) (node (lf 1450121) (lf 7231889370199221420052) (lf 1450121) (lf 1450121)) (lf 1843413) (lf 3359067)) (node (node (lf 1663115) (lf 7453115184498247565320) (lf 1663115) (lf 1663115)) (node (lf 11437512780695877238806) (lf 7453223280784909303834) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6778560549) (lf 123151745122315)) (node (node (lf 1220629) (lf 891813890416492552) (lf 1220629) (lf 1220629)) (node (lf 46734143692867) (lf 8191246172719034187814) (lf 46734143692867) (lf 46734143692867)) (lf 16577650871) (lf 6711312412)) (node (node (lf 14966579351) (lf 828753600296828940) (lf 14966579351) (lf 14966579351)) (lf 13893198023) (lf 3211553) (lf 1008922871206674476))) (node (node (node (lf 1597579) (lf 117654455763016) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 7453367392674450538516) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3391851)) (node (node (lf 1302673) (lf 5903633718300100444168) (lf 1302673) (lf 1302673)) (node (lf 1515703) (lf 7305649331493499338784) (lf 1515703) (lf 1515703)) (lf 876645) (lf 4832362507)) (node (node (lf 12282224791) (lf 7674755336560062316552) (lf 12282224791) (lf 12282224791)) (node (lf 98531217821735768159698950) (lf 7674755358550294872112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140204243140798) (lf 123152013983772)) (node (node (lf 2885984291) (lf 8191147079233580695564) (lf 2885984291) (lf 2885984291)) (lf 1712273) (lf 3309873) (lf 119854821228588))) (node (node (node (lf 13221568645) (lf 1008923970986836054) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 6051252714582900473878) (lf 12819226795) (lf 12819226795)) (lf 140202833862871) (lf 3424633)) (node (node (lf 5435957261) (lf 6051252706886319079432) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956063) (lf 7305766425083811184672) (lf 69823350956063) (lf 69823350956063)) (lf 140203773485231) (lf 117657073123414)) (node (node (lf 10404368998033136959498) (lf 8781316788803793485836) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 99740291233317385788735498) (lf 3326217) (lf 139646432870444)) (node (node (lf 55528894275619) (lf 7305586274501646270484) (lf 55528894275619) (lf 55528894275619)) (lf 14698569923) (lf 3195205) (lf 100062269456436))) (node (node (node (lf 1122313) (lf 8053899364) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 7231916392896497319958) (lf 3557187603) (lf 3557187603)) (lf 193520556818464) (lf 123154362794012)) (node (node (lf 14027202705) (lf 828753600028393480) (lf 14027202705) (lf 14027202705)) (node (lf 175926222913568) (lf 828755801064947750) (lf 175926222913568) (lf 175926222913568)) (lf 1859795) (lf 9060679782)) (node (node (lf 4228128799) (lf 6051252709085342334988) (lf 4228128799) (lf 4228128799)) (lf 13960249484) (lf 3162391) (lf 6711410732)) (node (node (lf 11879637157) (lf 8781370836397368541204) (lf 11879637157) (lf 11879637157)) (lf 12618104422856248672278) (lf 3342667) (lf 8053882932)))) (node (node (node (node (lf 548899) (lf 139646433034304) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 7305703368091958116372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 50033349713947) (lf 3162463)) (node (node (lf 9887652990688889487364) (lf 5534689829625983565832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015777091735) (lf 828755800259641370) (lf 105015777091735) (lf 105015777091735)) (lf 13208400242012121219110) (lf 128649974349831)) (node (node (lf 46732801187861) (lf 7231979435594699227144) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953940559313576148996) (lf 828759099868315690) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 25233924214) (lf 100063611633692)) (node (node (lf 35736342732817) (lf 7674593209172499939340) (lf 35736342732817) (lf 35736342732817)) (lf 16040714439) (lf 3162407) (lf 116556286296108))) (node (node (node (lf 7158066364012550996100) (lf 128649974808648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 7453376399873705295892) (lf 7449485359) (lf 7449485359)) (lf 69825498701911) (lf 3285391)) (node (node (lf 1695883) (lf 6493929528659879837704) (lf 1695883) (lf 1695883)) (node (lf 1466539) (lf 7305658338692754096160) (lf 1466539) (lf 1466539)) (lf 69826438324327) (lf 8053587979)) (node (node (lf 1319063) (lf 5903624713299868942348) (lf 1319063) (lf 1319063)) (node (lf 117661570228358) (lf 936856486981271620) (lf 117661570228358) (lf 117661570228358)) (lf 3195139) (lf 139646433263644)) (node (node (lf 6644097059) (lf 7674701295563557027852) (lf 6644097059) (lf 6644097059)) (lf 6107603027) (lf 3359031) (lf 1053965465221333036))) (node (node (node (lf 13221666949) (lf 1144031961552814166) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 7231844335302459260950) (lf 16040583343) (lf 16040583343)) (lf 140202699612319) (lf 3539321)) (node (node (lf 3288604689) (lf 828750301493461000) (lf 3288604689) (lf 3288604689)) (node (lf 11732696719070564040734) (lf 7674737335355692335136) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1712305) (lf 119854821228555)) (node (node (lf 981871590588432522) (lf 6272568601973985820684) (lf 981871590588432522) (lf 981871590588432522)) (lf 15772246211) (lf 3260685) (lf 963870381587218476)) (node (node (lf 1368103) (lf 6125012668180596998164) (lf 1368103) (lf 1368103)) (lf 186922681647124) (lf 3227975) (lf 6711476276))) (node (node (node (lf 1188989884648439812) (lf 1144042956669255786) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12282388627) (lf 936849887629803542) (lf 12282388627) (lf 12282388627)) (lf 15101321377) (lf 9060532252)) (node (node (lf 1812111379) (lf 7674593206973476683784) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 855785095410728998) (lf 5033746499) (lf 5033746499)) (lf 2023543) (lf 100059182366748)) (node (node (lf 6375596059) (lf 828750301761896460) (lf 6375596059) (lf 6375596059)) (lf 6376005711) (lf 3293463) (lf 139646432968748)) (node (node (lf 1450151) (lf 7305649324896429572116) (lf 1450151) (lf 1450151)) (lf 14967038151) (lf 3260753) (lf 1144042956669141044)))) (node (node (node (node (lf 1204357) (lf 123152013983808) (lf 1204357) (lf 1204357)) (node (lf 1053937981793255562) (lf 882806691967041556) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 12765570287405265141786) (lf 3408225)) (node (node (lf 253969) (lf 828743704423596040) (lf 253969) (lf 253969)) (node (lf 105015642841239) (lf 7674737332057157451802) (lf 105015642841239) (lf 105015642841239)) (lf 61030076604459) (lf 139646432804871)) (node (node (lf 116558232961156) (lf 7453367386077380771848) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630279) (lf 7674755355251759988778) (lf 1630279) (lf 1630279)) (lf 1720444884563640414) (lf 139646433034268)) (node (node (lf 10625756950164884652048) (lf 7305676342096147333132) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 53331750363153) (lf 3309863) (lf 117654455762988))) (node (node (node (lf 4630585349) (lf 963886875201421396) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 7674755343157132083220) (lf 4228243495) (lf 4228243495)) (lf 69825364451415) (lf 3359091)) (node (node (lf 1433759) (lf 7453160220494521352200) (lf 1433759) (lf 1433759)) (node (lf 12819194011) (lf 828759099197227040) (lf 12819194011) (lf 12819194011)) (lf 13503516619794991923246) (lf 6711476235)) (node (node (lf 1220745) (lf 6493920523659648335884) (lf 1220745) (lf 1220745)) (node (lf 44535120453641) (lf 936857586492899398) (lf 44535120453641) (lf 44535120453641)) (lf 3326211) (lf 100059182432300)) (node (node (lf 15235063971) (lf 8781587004781436207116) (lf 15235063971) (lf 15235063971)) (lf 6107586627) (lf 3326271) (lf 128649974808620))) (node (node (node (lf 73735) (lf 1053962166686482522) (lf 73735) (lf 73735)) (node (lf 35737416605713) (lf 6125057705276382412822) (lf 35737416605713) (lf 35737416605713)) (lf 8265145767599913156766) (lf 3359103)) (node (node (lf 10805715085) (lf 7453205256490795139080) (lf 10805715085) (lf 10805715085)) (node (lf 17114325167) (lf 828753601907441700) (lf 17114325167) (lf 17114325167)) (lf 974899) (lf 123154362843232)) (node (node (lf 18143888187405) (lf 7453160222693544607756) (lf 18143888187405) (lf 18143888187405)) (lf 14027415749) (lf 3244303) (lf 1053942375476805676)) (node (node (lf 10846928735012479320070) (lf 8191048004439824875540) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14295802005) (lf 3408201) (lf 981902372551442484))) (node (node (node (lf 1138699) (lf 5903588682303826657288) (lf 1138699) (lf 1138699)) (node (lf 169328347856932) (lf 7674728322658879438870) (lf 169328347856932) (lf 169328347856932)) (lf 1859683) (lf 139647037456412)) (node (node (lf 10403094675) (lf 7305676339897124077576) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 936849888703545382) (lf 14161584323) (lf 14161584323)) (lf 8121147447) (lf 117653515894812)) (node (node (lf 10805829787) (lf 7674566187574735667212) (lf 10805829787) (lf 10805829787)) (lf 7449731147) (lf 3244315) (lf 123151745351724)) (node (node (lf 12416589989) (lf 828753600833699860) (lf 12416589989) (lf 12416589989)) (lf 14430036119) (lf 3391829) (lf 954863183272247350))))))
set_option maxRecDepth 524288 in
private def p21971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b460c463986ea30a231bc081185d01c602f807080ef017c03b407380be01ca0a5c0830295077e03181de812f020404b4217810a085a0a6c0830299053e041814e865b019419640938102024a1a6c08706990cae032832a865f019419741e580c607920f1c06303c504ae030812a824f0184093412980c204a2092c06102490d2e043834a812b020404a40998102026210cc0850431189632886428c17194430545e18ca217822c2c65d0b0914e632485388ad719242b545e78cb23082299c6590a65172e32c85e68b93172c2e445b58b9616d22c5c5cb0b15188e31286228c1b189430646058c4a18122f2c6250bc91626312858885f318f417c462d8c7a18b22f1c63d0bc514fe330853e8c53198431445c18b8218ea30dc5c10c3517ee2e085fa8c33186431c45938c6e164a29bc65b0a6d173e32d85ce89cf191c27345cd8c8a139a29fc63f09cd0be62e682f8803314fc00c453b8a76006229cc539003114de29b80188a6714cc00c45e980c617a25e6c0f900c22f3262dc16b18b52e260468b8896c301b45b041ed80d607b210fc08d043d0cce0368332826701a4099409d811202725acc08b16b1055e0458156866b01b419a433780da0cda198c30306612d4e0358b5298b7020c07b815902953166243803697eb034c5fa4b7188f22dc262bc5f107490ce6036833898ab15cc2dd4c5388c611941e4842c98a3131429845bd8c3216f22f7c5c10bdd15ee32c857a989f022c0c58c48989b06040624c4b825a04322b0c25109a1078603181e0815315840544c4981de311e1c580c4988b165c04b456d8c6e15b2621c33f074531060428bf6987f174c2a24c3d84ce03125edc57d0ba92f6615782a4869f0bdc1a74bb997b202a22f4c2391771175e2ea855f8cb617a22adc0a917b6049a03ac0a90ab6157c32c86490a8a175c03a832a86bb023c1ae4ba581522e942ad4c3b80d6091c0624c3986820e82619c175010630ca03ac00900e930de23483a68e330ba438c4c358512167a619c0f905122fda618c4930ac530be01c8096985b124c26145638152158c615c6190c72130a614c05f067e0cb25dfcbbf015115962b280a885af147416b4c2780be049a1a7c49f069d30962358b64984715242fa4c218ab602a25ddcbbb03c1190632e864109cd306e02f8c1a983f15242d64c1d81a201e602f8078983700f40384c1981a208cc2cf4c1780be2f425f2c2e904c92f1623583a68b3f017c5f286190b3e077c009800717892f9602f854d0aee2f925eccbd903c530562b9857e979300640548bc90a6d169e30c85a68ba319242e845dd8b8217722cbc597015115762ae80a896cb02a41d38b650ab5304e2a4855498230ee4218841a981f10c44354215810a0852606c5fb0b821562605c64f0b892ede0548bb700e52e0e5c1846e8c231974308464f8ca2193a604c563015117fe32e85fe97532ea413f4c07875a1362602c5b50b96195c5ab4c0389662092600c39908c52ffe06e804a976b02bc05a8bb48b4719642d14bfd8366124c0f2459b8c92166a5fdc5910a9319242a44bf982b206725fac06317e92fde03080a917b604aa5f0cba90a29154e2a98be104c52fd601d807097e7196c2a945a58cb616925eccbd90b352fae0318bea97ab05ac0ad80a9012a165e2ad86590aa114f6066822704c5012e044804b013914d62cb859f0a6a14f42a285db17a92fc62af80a897ab2f5403a4bef8c92175a5f6c39108cd2fae0d981e097d30bdc1f4832e97cf02a42ad85350b52098a5f2c071000a04925f1c55317c3196c2d54bdf811e2f761c380c497af2f5c05445738c9215ca5edc57317b319242af4bd78ac22ddc09245af8a7a16ba5eac009065915be32c856e97a7018401e80d117a301c45e7c0a9176f2edc2a245818c6e16025e0cbc10b2d2f360b98124979719642cb457d8cb615f22e9c6590ba52f2632d855c978f16340cf4bbf977e158a2bac5750c6e16725e2c12500e22f0e2b78bc18cb215122b4c65b0ad12dd60478b74977f077c5dec53d0b3d18be32e862e9777167c054853d0ac52ee60d981de976f19642ad4bb580a202725d9c42f08f92d7e27c8b5e9763070c0e284f48cbf13e45d585438a86197a5d7c13105512eb627d8512975713e42914ba98c9a16c632e85b08a83193c2a085c505d5182630485438a86192c28b4ba784b60baa5d2c5350be20e8a5d1c50506520fb25d0c10f05012e7e2728280973b13e428b4b9b837a00da5ccc19b08dd2e5e23783b50c42180630083d6972b140c29145b78cc216da5c9c19b05d92e4613682808c87190c27346018ca21802307c6610c1d2e3e1f685fd171b198430445b38ca216ca5c5c0310066122a5c4c24d043d2e1e1ac8366970b11b45c1c64f0ca218825c0c3b507a92dfe047838f06060d725bec26316f7165c32c85a88b7319642dc4b798bb22dde31b8574837f02dc05e8036837b06f40df84f4866301b41c7833096eb0e441ae4b73873203125b8c38b16df061422f4b6d86e60e925b5c43308e1185e32c861696d302b405c81a896cf174c5b2c6590be12d8e1c4846180da0bec199445d88c2030422e4b6187120cc2313c65d0c4d2d7e28a85210c962d76330865e96b713f428b4b598216055a5abc4ff0a2d2d561e283c7006d2d4e0e0824d03d92d462188b4f877210625a6c3290685) (ReplayFast.packedGroup 6 0x22f40b680f500d623d405e80b90ab6090411c823f125a23fc48c852908c6104c15f8c391199352e033806d010e020c49388cd1a5f10943514ce9835a34ba618c40b063924965c18518923f102c341467786760cfc1ce839f017a02e403380250cee2434491891f1a8e117c23183e319d2146c0338069117601ac479805d010605cc32289170a5224941208c309a8f0f0c4f2c14107c1247e033833b00d20cfc45d8411028a05041f188db114205b407a81270ae2157c4f284131872232c212891f1a030bdc1a549e580ce01a445d816d00d623cc05e80b9004a118c4f28ce982ae232a4f2c0830c8a33a448b82410a522492444c17319d11a8e05c802502ad1a0e014801b063919de014801b0cee0c7233fc20d09b119de6a3833f073a0e7c1cd86830cf61464325867316ba083426c8677096a13ec28f867f095e131433c4683817202b40d483df015a006c04e80b900d601a4033805d004a1a0c6a482b50572055c351888110f6220c43f888901ea021411d816d05122f5a351c06b00d2019c02e80810082057c47188d1115e234c46c842501ea08ec0d981791a02237a341c067113221e40cd86b50d061a8c4f285189a93352443f815d118d35260af815910f9351e19d833f00ce24341ef806700d22da40a34c5d812a317408c4d459a82243a640c017000e32026a1c3b51745228603688a1067e0d0451648a180da019c451833b1141350619f8341166934fe2a285d3065534f619f8b409a77306c2a281dd0bcd34e60f285750255139e28284e7174518765c6861c9a6f127c10c4d358a96176419f832b001201ca168c16f05a134ce5e181289a6308cc6474d2f84662ee229ac53503c134b60d68d2b84820782694c3a1184330842fa45d18ba217aa0dfc1bf0665349e1cb83329a4b02cc058852909a1348e075847703513486286852c9a3f08dc0668bf09a3b0d3425f86190bd9346e20a814e85af05f412182d69a3305cc07c812a9a2f01840bd8c089a2b037c04e43cb8796344e18584f49a2308e40f24d0f82f204aa61cc17301f2056461c4cfd99fa12fa64ecc9d0a3134361e08cf58a1e13d2203c1310a1e101a26ec4dd09be33d2203c3c9084e32d42034d0b86b20db2684c2cb05d92cee59d8915067a2d0a683c8ef15f20cf457d4d0595de2bf424f8b0288e310bc2384d03844e266a680c2f7179133fe0478089005e007467f49e5845a19324ecc9e513b2056c4a04cff863a0db2602cc050501158e1bf856299fb18646044cfb811e02241d6836a99f3023c045844d085533de1db83d699eb0f5c303c2810b6b16d43034c6f811e0234637441b8866106a331c03900e6304c31b46258c4a198a679c4c509b113865e1812489b7136c27083ec845b16c4116828299e3071c0e484f48c3f2d4421886110c3e11ba677c08504623022676c47708c914ce03181ad0a6533ae1bf82f709260cba674c0f90ab5339e043837d0bcd339606680d710fd338e0758ce18306031266fc0eb19bb06140624cdb872e0cda66ccc9d16ad31fe63f832a852303b406f894a85170a2c26f8290941308cc11b8a0899af00e404a4cd5882a0d2a2c0c5810aae0252634c17318d1334e0398cd198460e8a667cbd50aa9333660980929997023412780c4999303d407c8934998f14dc2a34cc5807601c22adc0610ab5330e11181b30429330602c8036842f08c40d78221042d154e1138553012d32fe1ff8cbd830e04140994cbb87ee0e5419b4cb5871e32d265cc3c9085132de2c2861e996b0c0c1994cb3886611ba225c359089532c61e183e0995f143c1534cad886e11ba146c26d05960a32655c50f02620a9a654c359084d329e30f846c994b325431046018c02184a651c4cd0189328615a8428993f145c64ecc0b05d91b9608b81648d2b1b942598694993706ec10f4c99810602040b1c19b02c5325e6088613192b193c28b4c9387160ec40624c91876e1072647c0630bb62fbc5de8c8d97e2322e00781e09913021c1bf85e6990f022406f80c48b9b125c31685cc98d703b46354c85830a03b462342d1846a0ba41684c83846a0ba460485bd05a132061968c7f987e01ca63ecc7d11be03244be4c7d81a2032c4474b5988462d6262cc17905120492225c3c90896109a5dfc08300c608fc0ba8bbe860f122462c4305860e0c1427a4c7b899614aa63cc3b708312f060d68c1b1782077a63bc3770bcd31d6034818d018931ce01c834100e631c66098094978f15bc5e34c6f898a12aa626c069189931b6064803900e131ae23c81a898d303e40a54c67849206446244c6583222dca631c2f30655131e26380c498c3067c04a8bf30b1d317e17f831c96e7095c5b94405872a101419b4c5d8ad61552622cbfb033d310e1f4812a9873049c60a814c986718642604c2f895a12240ea4c2985f60ce2613c1bd03a930862a480729833179c62b4bfd8a1614aa5f4c52904ae0b9a5e2cbc50be5139e30684e697cb152403c4bd58a9201c25e9c2fb06390c065e1807085ff0c0417f84f4889f01c45e18bcc8557142c227852a85470a8c27682aa978b169410c4bbb810231125dcc063177519860318bb88cbb032c5ea465b81b6310a29ac0650a6919660b68bd28ca3035461c464986ee2f12323c23517c90d3e043834e8c8b08fc619464380ca2ff231fc37d17d118f60b68c268c77)) (q (ReplayFast.packedGroup 6 0xc746a08b3693bf2b2c19f8ac691532b4419f8ad28d8b05045a045e1881e1782352c20d165517863418141167115b656e833f15b10f062f086e107821b7c19484fb0d9a144c32685ff0d4a0cf4205856c8d4b0ef40a085e10dc21b7c27d85130c9a17fc1e083bd00d6019c4778493122a134c488833b121a0f7c2b6c3db0d890f061de856d11d60ef445485e10dc201b40358069028204f42058d41161e2bec53a8ac70d9a1a9426b84fd1646144c1e0863a91d70ef4036806711d522a61de83df0d050f0632685b117210ef62f088a900da019c45183c11472277c370866b068203540358a0300ba27dc20586cd077a1b6a4fbc6831141277e454806d078228e445089c78052006c4f643bd89fa144c326864b0c4e2e3426d83ed09220eec1de803d035a331c60d43c180da22a451d84750bc222a41cd86db0dbe1b8427d85130ca6192c2f18b8d06860c3418986c507c20ecc1e08ba30d9922a6454833d067e17844ef89f7138e290a4fbc06b09a602ec51389ff09261b7a4e3c33f144a275410689c71435277e454833d067e00a400d89df08ea28c44f6c40f0639277e5218a3308f627b41af89f713be1a8c21383dd0d0527de0688365129a056c57648a980ce22a444f8029003627dc4538c31114127de1f1806713d627ba4fac06700d6226c119820d113906de0db81b50a7d27be0a288989153019c4548029003627bc23a840f114e0c7445049ef8bc21ad636683290dbd178605e80b900da01ac034806700ba11a40ed85e10d6a229c451889f112e22a40a2889902da27bc208845f08260f0c1f0835f06ca229443c808706f60bdc1a580cb09ae134c2f7889d141215924f7c067114e0f8c4f5c06900ce225c0b6806b113601b4451805d09ae134c44e88ab1412035c1c1849313d20cbc00880150ab527a62ec8bef16ee2fc400681268d6b11a42f0806d00ce1ad4475c141121d1bbe10388ea8d6b076c2f0806b00ce050448888ef09a6245424986ee8bcb179432a467b8cf6066c35a49e3828224424ebc0830cb927462af85988c6b08fc61a45e18bc2050431a46ef96321bba375c5b10505178631a81db13a2275c58c86eb08da18842f0848f068527861b0894693af01b44fb49d18c6a076c19e80bb13a2275610389f893a316ac52189c780d6281c11980d3035a01a44e980b9028a27ac0b6863b183630d4142854514562f2c5f481e1092629122d5c20d143502ee26b84d300d6271c5008a35142a0e0c05d8a2f06c225140408b690b56089c10389f4817701ac500849304820e0c05d802705ee347424d849f043e283a4e3c4d706be0d944e345ab80d20174069823317ce098c2d58bf30c6e24dc0b68932938f02e4056806b00d201740d489c713c227f44e28a05127603440b68a09010e0dec01c8bbb0cba088c4eb82b913f5271e034805d138e275450e89ef1482253c069823302da021c1bd803917a1271e034806700ba0e0c4e38c7d13d2274450c894902da020401c8a0c938f124c1208383017601a402e8027010e0bdc68e849b093e087c4e3893d1416278c01c80c902da283603885491a3d18d60ed80bb00da01ac0138635144a28844ff833d143e0d7c2698a23144e0dec17b82410926347424d849f043e283231ac13d150a18d258ccb850a3118d620883df00ce01b40ed8b0f09a62cec05e84d7017201ac034805d04ca2cd459c8af914e62b141c1849308ca0904068816d0a36130c31a85c10b36322c2b2426580da01ac034805d067a00fc57d8a75158e2c8c12080d102da01c42a285470a9a32245f985af167a09941b0819b012a26c2587cb3f15430cf459b4a85881615b233bcd3100220cba2b6c0250036047a0edc06d00ce00a400d867703b6243c6a0856d144219ce1ef831c8adb076c0368677168201a453a806b15f60e7c07a856d0a8a151c2b78bf318b22cc433989bb1361249e1f184108ce7019c036890f007602e404a863702be05745638a9b057e348c58c8223164515b6033806d198a243a0edc67700da01a40a081db139e19cc54241db924e0e7c33b81db028205141ce839b017a02e4036856d1476279c22f841315422c3c00a800501f2276c2128a3706962cb65ea85ea961f01b44f38b0f183627de10389f6961f104c0b6806b00da280c05c805d0a8a15bc2bd8c59024a0534514828513b62fa42128a3d146e09046444aed8072333c04a4aa180da26ec4a3815b13b62a36212836a937702b400d809c8adb249c1cf867703b610441e98145068202e40368025007603d43398ad916960f7453e89bb0ada05645508363084e055a2b6c06b00da2c3c01d81190ada152c60d8bf515da07fc5964a7d82be3172339c9270cee05141cd80bd0172117c056801b013a01b41b5842506b219cc33cc679151a05744bd467982be05644b646738ce612bc33c492d8ade0492493c3e303b60d0433b839f00da01a4014801b0282102c18e88a114fa051401d80f515a20c0431e48ff89f2147a143c359094d076e33b806700da24ac6a5806b11ea01a445e839d073e02f405c805d0282051445188dd01ea05b447f83e30822117c23284130786146c1f08c3917ae2fc42ae8565050e0a242af85c1123214a449684c1098612140ed84e7077614e41a58041124e0d8c4464c3980d601b403388f5048208fc4968529123123fe033806d00d2) (q (ReplayFast.packedGroup 6 0x1a8c4dd8a8c911b13f4304c60907d9221e1f580190176034401d806d1132225c450809102be221c44686db153e01c42a2857b18d1228600c80bb01a200ec038854b0b2626ec1f58899112e006405d80d100da221c33c89b902da1b6c0cf489780320344036806b1376221c0b68897132608344d682b5046630d44da48998176043c0348067028d225e05d815f1376221c0b6801901a200ec036806b111a1b6c58682b9056a2c745a48239186922360b680d11139221e05d806d00d22a0c4ae866f8db6057c33746e1836e304c5fa45e581ea034401d85ab836e29f42aa83d30ae6249c31e43eb803202ec4dd84d701a200ec03680710a8a151c2a6857b17e616bc0db89ad0c8e26d415a8c5b12d9006603680670176243c0a288dd00320fac1d6892887d711a406c85e48033019c0368069117a02ec4878019028a23740b680f5024e15cc2c8857107d624a406c86db0b56067a36dc46b03b50fae033806d11ba0fac0208049111a0d9448e43eb97e6019c03683eb036f057c0db467b810a06cc29b43e5808206de0658094803300640db840f07c91796033806d00d222f40b680f500d623d42f2819f0b22163c2b9857d18b2246415a8c5b1199179603680670b57057c1f5c9bb11190f9634189bb06dd0ef60af8c60868f0104188c0cb14f906de1d6801980ce01b4487814511ba00641cd81b7068e178c32985190cf506de00c839b068e1b842f184fd0ca6144a00cc06700da24a405d890f00d222f40a288dd077a11ac1bb83e507d6036407a806b11ea1b8413280490a26192c0db866b00ba1b6c18883a50bf600621dec06d00ce0f8c05d810f017a02e449581db08be104437083c309fa0f8418682658a2617941a240bb80da019c1de80bb04ca16ac44381411145221e0348067028a050444b889907d227aa2d5c265017616ac1de806d00d601a4033805d121e23bc45c890d070205ec1f482f309a6135c59d890309260cbc2ee88a11376221a132c0bb0b5601b40338265121e243419d891084cb16ac05d8264938701b403388db11c20cec46e49c1867623da455c8910676222a453c90706762422452c20d11a922860408233019a1592132c14104c919a6034806711760cec460426580ce228445340bb80da01ac05d826515f6050450142658cd200fc05d83bd00da2294132847b115605c44e08a21004a006c207811e938311a40a0806d015a006c04e894700d2273c50280d1113a30d40ad8a29056a276a455c06d13ce0504563426581760994455806d028a05044f348ab817601b4510813d158d09964528669007e02ec1de806d00ba064c06881711156134c26b8071168609942a28385048219ac2f348ab82e20344036805d028228142698a3d070a01c42a28ce70bce28dc04089e0914b19a41a080bb00da2cfc0a08a38913f0a2431d489d988a01c236ac54500e119de11380968cd301b42d580bb166a050451640bb867e0cf41de83810b5601b4035806700ba1b540bd83e901762c3c57c84d309ae2cec590849301a619dc4fc40bb877a16ac19e833f0daa01ac0a08a010176103410686691429226e1068b28817702ec51846d580d229cc0a089cc8b57227c0a085aa8bc301a4033817102f622ba2d5c9cb0b56019c2f083ad114d178644f83bd0daa272c2d585e107d205ec1c0806b041a226c44e836506c6281c50d88a5147d2276035805d129624ec49f835f1292021c4fc489b870217840bd820d07d201ac02e80810192226c1af8207115627f44f9889d183634ec69948ab819200e4040806b00ba27e403889f10a8e089c5f98096913b017450c89f30c7e30fc60d489b913a286a2f0c06913a60d9423d8933138205c42f0820d139117860348067112e032401c806b138a01742f08207138516ae4e580670daa227c18683bd00d216ac1f488970176274a2d5c9cb077a1b541c0889f061a01ac034889b0176274c503817b0b56252c1b18a3f041a286c452c08700ba27e22d5c30d017616ac44ec0c9007201ac503805d0bc2275244dc067070201a4453889713de0d7c1b2817b114a21e4033806b1136017426984d7115622746758bef1a3d27be040808710f20d8c45249cb8daa0cfc44f83bd0702272c03389f500d2225c0bd805d028a226406c83a50be2339c2f388a501020d8c43c49cb913e1b54033833f077a11ac4f746d5913e0ef403686d5139628e44fd846b028a279a4fdc06d00ce228c5028069139e05ec1bb80d500ba27ec60c4a0580d601b45018233041a285a4fdc06d0102021c4a38363146d272e0a0889e8dab0ef4217889f00da05041af8a370d060f74213839b061a272c36a85190bca0d0a4e5c06d082a1a8c4ed489f8052006c18e89fb00ce0ef4036806b00d20f7c44f8a21139627fc26b840b0cd2284a4fdc06d00ce1a0c1ef889f14420cfc5124669870201740bd83e90cd227e606982330bce156c2a2800500e127de2498d2c93c706cc5dc48eb84722faa362c227199e18da2f0c233035a089c5dd8097064e15542cd81e0878313fc5f08b90877b0f041de80670bc21b1423a814112251b161de83c10bc21b144758141081e0cec0338683121923ae1de85e100ce278a362c5e111d5136e26d84948bc30f041de85e1067a0d04186806d13ee11d436249f780da050458745e187820ef403680290036178423a8141081e) (ReplayFast.packedGroup 6 0x22e445384d311c922e603384d31215229e0358067114e22ae26988fa9153019c269891a914f0a24168466581ea01ac033805d11e6236c4838917046605b406b82e90d4a06740af86648a7303d4035806700ba012429c88d111b231642b88537035a226e10388ce8a73012407a806b00ce017429c890511da31642b88537035a081c473453982da012407a810f017a02e4035806700ba035c29c88f105d208d444b86a507c60fa40d188f908d21044658845e8a73035c0b680f500ce01741198bf117ae14e414481ad040e23a244cc9bb06d9225e0b680d70ab521f60338d4900d6017446888d5118e339411981730acd1bbe0bd83e901ae08cc2ad46c5810602040428067137621f415c88828b570c8c00c80670b5602044dd88aa8b57006419185ab00ce1794453823307d605144e180d702da02ec07a805d0d061b14033805d12420bcc0248537035a1bba341c5710d061572362c019064616ac03385e5114e08cc1f581451386035c0b680bb01ea017419d83750db6225c17489170d8a067c0ac88cb057e23f40428c18912f08cc06b816d00ce01740d185910d4a15cc042808318b223f446582bf122d1b160b680f500ce01743528085010623f415f88ca8acf03d42ad85e707c6159c44c46a58b2216342b985e70d070c9409345e5841a0faa2d5c06b00ce27044794323937616ac05d803b07d60514035832312e2081c0648aa3041a1b14559432387d608342d585e507d6051400c80bb0d060c8c06480d312e90c8e1af81450d4a00ec07a805d12ea0c8c1038aa68d4b00ec07a8bf5046615142a685af04c61a944be8207010e0bdc299896e8d4b03d45fa85450ade31642a38bf3007601741918095044605741038aab154a0afc54346838b56006419e80bb00760fac0a280f500ba25e40648323040e2ab22d5c5e500320cf405d83eb00ba16ac46e86831376017446e833d0d4a135c45c89aa8d4b034401d8301017a0d7c02e88dd01ea02e4187863d18b20f8c1908325082207641ee86a508be10b426b82b513511a9626b89ae8d0705b4068803b01ea11a423a8683077a225c187820d135d1a0e068836506020c3c35245ab81a2179400c833d017600ec07a806b0b5611d42078683112e0c3c1b28b08912f0344180468388ea11a40b680bb01ea0064035868313222c240af8bc7061d16ae0b680d1007626ec44d835f02da034401d80f500d6134c26b88f5112e16ac4c6489780d622f4454889691eb0e0c1bd8b12917b02040438994915301ac11a823704622c141598af0913701ac02e899109a6135c04081b716162bd42a88383046e179a44cc8bd0231179600c80bb00760fac0a28899115203442f2889b00e20cfc19e806b160e03d405e80b90a8a15bc2e5830f0c7a2c541f18321064a0d8c22f8b1108260d2a44dc0d1067a0cfc01d805d11ba081c038889b00ba237419f803b01ea15142b7863d06420d8c1068b2f15ce021c29948dd82da034407a8bf5046615142a4856f179618f419483251919179610385e49173034401d88b88bcb03d42f280d1067e02f405c806b132e262460d85450ade2f2c187863d18b226f41f18329136e11946968529137d22e6038815f11710c8e040832291530cf419f803b01ea01b4035805d11522ae446e897f010203241038ab1064706b41918c1b0642331a46ec8dd040e2ac246ec06b157200ec02e81ad06c6083456d8ac3010e0bdc6638bf4864706b404080c9183615142b78bcb0a66049c19180a303c12266207833d067e2264106802900360c745944899881e051410380d3007601c42a28bcb0ade03d40358683067e0cf45838ad315d608cc31e81ad06520782332c36111150fae033866507d6244400c833b121a226434180b9015a233620781a883b3010404080f502da06dc06585550aa215cc29c85e703b20492332c66501a6032400c833f067a23345938b2106ca269a466c4d70cca032400c833f015a006c04e89b28ccb02ec01d80710a8a15bc00c833f017601a444c83eb14ee03d45b48477061e2d121f5c89908f62da2187c17b07d2049a00cc0b9015a01b400c830f07d619946a08b3f08f606a2332c0bb00da0fac00c830f0076233459f80d50daa0fac00c80bb00d201b453a80f500760c3c4668b3f01aa237423b8b4102f60ddc33280ad003615ec15a8a9b013a31a40ae89b091bb2da4187466580d201b453a806b15f601741518b31047e0a243328bd6919b01a40368a75017201741b284d313620d7c26b8b430102032459e8071164608dc1bf85450bce05ec6358b408cf3089c049456982f604921f5c145061f01b41f58ac7061e0834560430f817601b403483eb14b203d40358ab7158e00645fa82330a8a168c2b78c59159e0c3c4dd897b0cf20afc6618aba861f01b40348a5901ea01ac55b8bf50a8a151c2b48bf301a600ec08c83d3119a2b5c46e8ad1061e02544bd8207155e14cc043836115a923760368365012a25ea466c06d0052006c1cd8341063a22a236dc4690db522f61e98410917305b407a80d1007615142a3854b0ade15a42c9863d0232067c1f188a387a622862348410912f034401d805d17a1221e5fa8233179d0fae1f580bb00da02b400d888708fa228444b809d0cf1228600c80bb110e0fac23e846901a200ec0368069112e01c42a58593033e05b40b58a4a912f)))) (q (q (ReplayFast.packedGroup 6 0x66c30f488b86521252443c485096e12822e2cc950b8922161368117180922060bf80c482c3066c0b0487f833611cc65b8160835305fc0d443d7973e0f5a43ec64f0b0d21ee25787d28ddf035469446e186fe34720ecc0cb03b11b7e06a8d348cb70de432d45678112159a33bc0430ced1b6e0bb8d1a8d9b033c04a46c58492338a35ac18519d91a960678c728c930364324464781ae191a1a7c37b069d190e11e86428c7f019431f43eb86e60faa192c18b06491a8e0c585388d07038405c41b7808206da33dc25503d919e61658b948cdf06445f44637819218da335c18b16b119a624985348ccb0e541fb8c28855313cc1544535990214d232ec399032214a42314633836634422f2c4531971178602a811e8b7b1f5c41581170e390ef601c83bc8acf019c06e8b728aa706b411f81de8a870f0c21441db89f2076a28fc2fb16c10fae17a834a87cb07045c443bd819233340384325872210942314323890e0d5c25340bb982a053a05cc053013901762498d2a803705bc32f401980360fac00c80bb00d2019c0a280b9061a0cf4024866909a623141c189bb00ce01a403588b3041a22dc11988af01ae0ef402e887b06da057c32e83e5115a17843518425118502e61f58323028a01a4033801b003202ec05c88af11760c94460836506be21ec45f804102be0dec17b81b70aa215ec2e5834b08261a8c45680f702d6052a192c067003601a419289bb10f50c9633780ba81730514034803b067e02e41038a6514b6034460d854717e60c94034851f1376258228fc15f0cf102e601d806900d6051428f83650a8629444a8820d040e032452980b9149d150e1b2820d040e134c2a180d1007601ac03480710a8a151c5e58bf3036e25544fb89648a8700ec035806912a6297c3708a608a3f01a40a2806b14ae29a4068820d09a629bc540823317ea124c2a2854d179616bc5f5864714d60acc53c432380360fac00c80bb0646147c23a847b00d2150c2a9816b02de05c452682b514f5154e0348a5d02ee05f452382b514a9150e19e803b08ea11ec034806b00ba150c52b8a5114ba0d94106838112a2294c04080c904662f422a1c33d08ea01a406885430aa626ec4ad455380d201ac02e836506be25544b1895f041a0e04043888712b1150e068803b08d2057c44e451f80d2019c00d89bb0d8a21ec034806700360c8c00c83eb08f611d446185e1070222bc05d80410196057c1f2c06700d201ac459805d041a22dc119855d17e619e410388b0877b01a40338085010622d415c88ac8647006400d89c706450c961068a70864701a4334833d067e29fa188c3b707a9076e2a1851e83b301041de40b98466154a00dc0bb00320fac19183e5064a006c05c809107360daa05cc32300d6019c05c89bb110102e619289c7064a247c00c80bb07d60c8c19283e500360dd40a280f500ce02e446f808703b2076c1cf817b07d2156c11988a483b31ad400c40b9817600641f58323064a0f9400d86db0d9a0ca400c80bb07d60c8c19283e500361b6c36f401b828a019c014801b063a103c20581d9062216f449788e10172035c2b340b981ea019c05c8567841a242205cc16d05ee0dec04380bd0172019c02e8233112e1a0c1f4855f0ace24c22dec1450052006c18e840f0816076418880f5017a02e4033805d06ca223c43f808706f60bdc106816d110a035c11988970d060fa42af88930acf159c1a5431180d6019c47b83651101076600d8029063a0f4c07a806b00ce01040ec831111a10766020809101ea02f405c806700ba076447088df06f60bdc332820d11aa33942de817b02e605e447188c711b211942f2851b0a5218cc61688e48ccb08cc12088d509aa23922f2c06700ba19ec15f88d28b7b01740ec80410122020407a806717ae1a0c1448bf30cf6236404a88d3057e35220ecc041010203d40b680cb03b206da2d5c4750acf104c22f43e58bca0f920ecc55517e615cc3418127014e0c840ec43e5864a0d8c1af832307d60514033802900360f94040889110fe1b6c4f6866a87cb0c941b1835f06460fac0a280190176019c1f288e111aa21fc1ba80db0ace05ec0b988e31a5e231a2b3c04100ce01ac468823300ba2eec113889a87cb0c941b1835f06460fac0a280bb01ea006405c806b00ce0174012816d07ca2244440888506ea036436d8233112e1a941f4819f1126352429cc42502ad0f960b68323017603d400c806b00ce0174020815f01960f941de8bf30db61a0c47b823312110c9619183eb028a02ec07a801900d6019c02e85e50b561b1444c83250a7205b42de83610ace23cc483888b0466035c0af83e517e61a0a2b3c36102da03d4033805d05e601242b380a701420e0c3418bf3036e134c44a456786c205b4035806700ba199444088850466035c2b382b51a9119960b6806b00ce01740af80cb03b2159c4768237115516f60a286c50a7203d423484750b7a0bcc024816d00ce0d8433280a107020ef4449466580d6019c02e866511da0764442466582da03d4035806701ae0ef444086ef112516f60b6806b00ce23cc48389230466035c1f483810ab514e619280f500d6019c46888db11aa08cc024853908ea238c0bd838107d2156c1b08ce48a73019c269836111ca0e0c15a887c864b03d4033866505e614e40528383064a049c2bb85bd1152) (q (ReplayFast.packedGroup 6 0x1b7a2b3c1910acd19de06686768ac7021c2b148f380c22f5a478c16f190523a603089e891cb05b428148dd868200fc03948db8dbe0cfc5bb863d002a001463f488981062222026c04d17350596115822d02c92356228847c91a7132c65148c7889a11f2461c089011e0db2460c08b011e10b2455c57d0a8d22a641e84d890ef132443b84d8914b0e6c5a6488f86221daa445cb171a062b8243ac08f10e921fe1c5846487930f2467a487d98a610aa43bc245049612a2366c0450d9921d617e80368b7f13042e085be8a0703d40934467815e119a268c25709a10a36281828c90e70fa4444486d93be235a42fc03b00e521661f983f90379214e18887a8907b02c405984d090531eec3d884310f4d209603189f88ff30ee421f8ba28fef10bc0ed47f5877210721dec22707791fce17d83348fdb0b2c17547e3981a0e92233c0b308cd1f6616f84cd0a5915061db85408fab10fc3ce47ad86320f823b9c0d917491a5e3b987ac8a1f143c34b47c9896220923d6c7c1096221ca3d5cc0d07411e8e2e585508ee712cc25787c88c0b12cc302473d86260c4238ac39108bd1c461c988c306b91bce218846e8de30c1419c46eb81661192360c4fd192d1a5e1578bae8c2710bc297460789da14b220dc3b7083515b61d7836a8a6f0a8c28845178166117a27bc27904f600da241c245043d0ece061845e817b10c405e8b5083d70ecc27281ea87a310fc47f42f9872e0ce2158c43703b507ae5d083e082cb170c1774161845223120a0c3ed0c16184a08ac051013900a646a840f005204541a4816102ca050446041658a1631ec15841618052045447c88dd118213e448185170caa188c0b084b30f5a0524384416190be1ccc0a4c4331731050642984b30ee61eb4384888f0f45045646a840f11aa0f0c21481530052023c1a886c1028222e444588f1096a133427b850b018a04543f687f50fb21fcc3f1848111e504561e184290292237446085170c9a195432b85850b62188c2e48161120623a408a8585018e066c0b18b9308de0bbc239823502fa0ddc115869717750586140826d0ff2058438a414180522354360835507a2023c4608141063600dc3a581ab061a0f0c21481490692059446e890311d213e40cd85170c9a195c2c285c902c60bbc115869711490596414887710ea1cf437986f1107a066c28c864d0ca6195432b85850c4617240b0816308de11cc5c982ef02220454067817d06ee08d42ae840b0a6e216424183bb06420be20a0c8d500520f0c21481eb11820f84205813f027a050419881650fee1f5438887d90fc6066c21b856c82cb0f0c1f0836f021e05243d581490122181c37581650b0e193c5ce88da8f5720a439e883d033621fc6a088d683d700a446a83c308521b041a88153011e0ebc06281eb099a222a39dc4b30ee5181e39987090c0e1cea0f5c8d507860d7c1f0802908521b04047835102a60ebc062835507a2102c08e813f028204d401b81eb0a22309c5d88267042507ae0f582d905451bae41288730e6621f4436461f886622a2014c4af0052234a303c4f903a61baa014c02911c117961398d0c805312bc2f28028879710fc427402991aa0d242078607096223943d587b30f7a066c27d861f00521e7c1c9850b05630d7429782b10795181e46a840f0c0e13e425888e50f5622ac3d9487d82c221f45d645e5895e234c46a88c711c223941e18429029212bc25886910f0217943e188a5081e1eca2f2c88b0f7a12d42f2848509f623cc3cf48a5833613e428b864d0caa195c2c286230b9205840b1846f08e62e4c08a83770876033c45249178336342245dc05507c115061dc878a805314c401482c51176096c2a08514921712d4484c25b09b1241e5c28b9c920b09cc161490398061dca47ec4dd0e6523ee26e871a80530d7417e8029011e14c416f82e1018a0ebc26c80e106dd22b6456851291f321d425987ca8c0f12c43e143db8c0e0f6a479c32911e523de0a982e1085213ac29748f391e6145a47ac6290c9523ce329862d0929179628585e511e30ad429748e5895e2392476c26d0a0e14fa445c5310a5613ac65044b7890a12dc44548e7858a2e9a471c81909661d9a46ac8d50c1b183447184b3108d238e258860d8f221816257879487ab188c30686050a020ed421b83d491bf237c25788e691bf237c39948d591aa238c474c8e70e6522c64588b5691cf12cc38448e589621dba471c8d511c312bc46fc4b10e09235646788d509ba237643988db89661f2246ac8d111a923661d6847c91ab12bc469c4b10f81234626e88cf918e1d2e3a584b30fd9232e1348c3c918f12bc2588748918b09b413f48c38612344a460c86709661eda26ec11707af13741eb430b8616122a45fc19b0b8922ee1c3839309b10f461e88155085122e616e88b78a1a14ba1eccb9f07b122d621b8b96916710cc165865e916309b45d448af8a1613d2456c64d0c222d42375c6eb0a2d22ae219819b194a11ba454c4371099214e42f8733104a223c42948a785963362360c0190d8102f63088ca6805300a405e45218a060b2c29040bd817a0d72452c2cd177522760c3810502ad0f5e28b864d0b6217fc1eb489b8336059a375c6eb0c990f561ea83ed067611b22b6c56d11c52266219865e912b036c5d245c58b8a0bba449c4af103d22462858410911f) (ReplayFast.packedGroup 6 0x60449b80d1030e24d4041818f129a009c49d823f00c605a42698647129e27042d4443d804e24ec144823f0b5a113c49b80d1113e2f0421e4659840624e22d6c577177a009c49d828902d218d42a980d3087b24e414cc203127d009e378802704c3035c06981f993c624da013c94103f2009c4a1823510f219642a685af141a25342a4805f053207c449c897f0af615bc2d68937087a098433dc22103df2d4c49e402792fe15bc14c8169031a06244998cc903de049c4a780270cf510f60b4818102fe060c2278933126a33244a182c7024e020c0a7843d17e125fe2a28a1f0cb307dc0f9893f12fe24e214cc9cf12720a64378444f830205fc50d42998cb221e401e828501a601c42a2856f1442250414c8933089e2872510c18d0312286e50d8932939327244a14a0d832206145064a1587060e141bf8947129a10844a441ef83de060c50a8936943f196443c41ef8cb207bc0418a1d926a05fc506c5ad126d07be43c8943048616b449b817f030a24d44a68385143a00f449c81ef141a034c49f4a1d830a25341c2824300c205a45e880d30de1285632c8191129a0e140c48935010605a4060887901a2285411b86f094372f3449a45ad90f203444a18a17127e191c2d689cf0a92286660d8938942f07d44a04a0d810605a45068c16942b21cc4a380831112305c1f1803f142730a44a246d59772070e2f380070da900d606a8928804f070449e81b912720f8c01a802d004e0be44a383e9129a0e6463285290322070c35a89f901e1283e0c68132941b00f45004a0b846a090c49f894f01de0e3461d4a09824a05b40a28936940f0abc4a04a0581d631324b6c37305ea0d32378c1f7127d19660fc8940880724fc106894083cb05e4030828908062fc45fb859b00260792201c00d001e34e2200c0db045e094c127893b127a278449c88eb16f6098a150c22f048e092449d894303660a2414ec1e50aea346211ec3f71299071623481a28387039c43c803d01d624dc077894b018e02c40b68a051276070c1b98375080225244a381ed06620a141f18d3300e1070e06380e710f203bc4a580eb126e281449d816d007a021405980b1038a251c0e181ed050a01c432c8545047615bc4a18129053a0a841f186f0838b03ac49b80e710f205b4042805f01de252c06380b3015e0cfc46d83e912da0f8c4a685450a9e15242f385fb13f608f44a1894f0a5230dc23241c3818e039c43c80ef129603ac49b8a051276070c0e280350166100c19c440186e60dd41bb8949128e25342008330940b02140b682391782196431a828506ee0de44a1894d0cde253a10ac231044208524f6c3e307d227b2501c377184928064a081f11271081610289388bb717642ed8b77177a049c00981e093fb05bc11a85e693f7021411d8bf093f30e34294847508c927de1818b6093eb0bfc66049f3827224ca4e6c9e7127e036c01e80730a8a174c4e6894f07320e4c4a6894912460fa44f8c137126527be072829110f2279c01e89ea93db04cc49949278702249c4a649eb81aa01ca4f4c0db074d279e19f89e3828621e2131c22104c50c261c8830893930a544a045278662251a211c08513c506f602c816902e205bc0b6816b129a250c4998935071611d41fd806901160414232845f197a149c211829f037a27224f0c9d513bf036c120833f0cd1249e1bd83751292252c047892693b70d7c4a249d9810a020c49e82bf1269275643c8205840a250248fc54500f105d629486b48147028c4a1817502f224d448f893281470e4404f80a30a52134424d84a507462f1449e49d3939624ca4e6c93f046e036c19f8669127627344e7c1f11281273649f833f06ea036c49c803d00e6153c2fd892a83f707ec4a049cb827625024e4c2ff006d271e1088940938b124c1798383065d25be4b789d888070ff41fa84f4880310042018bb093870354610895493830e142f346638192198a4dfc051023d26f660683a29377156c4748601802a0caa1dbc3b70c021062447c4b30626223a4dac463016a031243ec08f01120daa05bc4ef136902d605b80b5011e022c43e49b9811a022c16e8904936f157c1a549b5811e023425649b182b6067a4d7c63f17b61b6a137c26f02220a024d6c0f502f6049a4d5c42516dd06d60d681b504fd26a661f8922932f2fcc0db4995890223b24c9cbf30129264606a88dc931b00a4213445988b231ea210c3f706610c26184842106b92626678821e92ff034c60d41a188d606824bdc05f01a608c4054496392c6306a47fc43311fd174617a834d0ba20c5a4b8cb81076a2e3a4b7c97b12de25c2214c227019a2df2081c0ff020610a24bec3ad06cd25ee0af89708cd30e0c3344979819201ca4bac389066d25c64bb815912d525be0ae8a8a92db00f4039432780ca0c9c2f3496981f2049a4b2c0f90299258e60f826092c30214041896892bf004400b8bb8851f0184031828e92bb0d64216495b889a10a24acc84b081e21aa4aac3730745254e02c81d48c4b1894291495189661c0a498c05910e924be0bf808b01da2f72495c0db074524a602f8bb6924f03a40338191188d248e1bd82f70655248607b816b0299247e08286a2923b05ec621491b898a12a2309c2c50c2524665c18b5a921f045c5c8419d81a206745fd807292072e0c5d648f991de124c48746df86ea))) (q (ReplayFast.packedGroup 6 0x24d45058947082610941a78948840b1664126893d010a08e4123893f04c2272c499806104a6250c0bc85650bde09544a780c3041625340e189351416251c10283e308ee133c5b7894908260d3a102c599048e24fc13089cb1266094c4a18179049a24f404282048b3300c450381ec82eb0e640ba44cf872226aa224c9db12910e1e012802b004e031c06080c50716252a102c2390409082e105829983f624ea105c299126e0e1c49f8a0b128e11244a78493139624cc11c8941099e034410544cf82f60fa40ff42998892253c1c3893f1416251c4e5893301e60a64124894305120b5c62a891c8533282c4a38449129e124c4e5893302f60fa40e189350472009414c80c1129624bc4a485db0c7d11261c3893f139624cc0bd8a0b128e0fa411c80f3049627042ad82a1838624d401982a08417082c43c42d198aa0b421c3c2610533272c499817b1416251c1f481c3126a08e401981ff0926253c14c82a1810a021c49e8949072612940aa835c8533272c499823902f6282c4a383e9040b03cc2ad41ff991e257c19741c383fe070c4a781fb1276272c49981730106282c4a3823901e6009401580270496270410280c501de252c1ba887311e625341428289043319bc4a142058386253c4e5893302e6020c505894700c208e41b8839307320e342b28949129a252c2ee820483ff070c4a789cb126605cc0418a0b128e018411c893f04c20a642b285dd03fe0e4c1cc838d129225344a5820585ee0fa4474832a83ff24fc13089cb126605cc11c808300c20a642b2861b0aba16940fd893b040a0a244a1828503fe070c4a780270cde2534150893d05ce07ec49d81b31416251c4e5893307d205cc11c80330a361124209841504322522150ca0b128e272c49980270386253c49f81ff040a0a140fd893b0512250c337894d07d200ac01280c504c205cc11c808300c20a642b2861b0aba15f407980330542146c2248413082a2524252835c854320f425286da8533272c49981fb127608141448943050a24fc0ff81c3129e282c4a380270702253429482e6840b24fc0ff81fb1276282c4a389cb126600940158027040a250c14c837106ea249c062829110f218ec49b4299927e08144a182610386253c4e5893302e6020c5058947047203cc012802b004e2fdc1f183e9129a0e64632852913f21ad44e380f0840b07fc13081fb127628845058947139624cc012802b004e0dc41ba80c5129603a41488879113e24da0ffc2610386253c0fd893b139624cc0b98a0b128e08e40798033004e030c12b8251128624f414489e91442053c1c0837b06ea104c4a6894912960d7426784751801070e0fd893b139624cc0b98a0b128e08e42498383038607fc49f8261144e0a2450f894283ff070c0618a0b128e07ec49d8493139624cc0b980f3004e0914124893d128606cc150828905320f8c3218a27129a1664060857d129616ac0a741c39416251c0fd893b0926272c49980f3004a00ac01381c3018e0304062894b07160e1c4a689af1291070e5058947070607ec49d89cb126605cc0418061047230245de81ff127e081402e81c310f107fe4e5893303f624ec4a08a0b128e0e0c0b98239010601846048bbd092607fc6968938944f282c4a38383139624cc0b98239010607ec49d84930cc128961c5847508bd288e29484669443272c499808302e603cc11c88f2943f0924127893f127a09842114a1b939624cc012802b004e286a505c03314160cca50ecb770a9601da50dcc6701de250c61d82891275286606083a2941b0afc49e4a0b939624cc11c80f306e20e541c78389129a25244a5817b010e03042ad803307c60cd2501c073000e077a4f9c395071e253420a894893d315fc2cd81b313c70a240ef420584c2124c674820492ff24d40b5897e9393279c334887884330d7424d8218938300940158027018e0304062838d129525fe09b8936847308bc018823903da08e450b893f046a272236dc6db129123a619f843c8b770f9416145ad87c630a44a34239927608e449e823f0566250a1b4cc2313d10b560b88a02853b151460d429984820fa4249829c83e3146c49b816d050a031c055893f004e01bc0788941052a250c50582e905aa16ec2a481f1143107e6474832a831b2ef431941698bf61922060c0d501b207e2013c027128e0a640608333196a0bec1b440278532252c2d68933030224dc06c8187126a020c0b480271276018c0c68943047e063c4a6897f10f20cfc501497f8b5a27ca322c33b18c516b614c894b06ea009c49d81690b5a24dc06c864507d225340c8818b128624d4664823f0512020c47946458532252c2d6893706ea036446d843c8b5b0a644a58375004e24ec0a1817f030a060c43c8935129a250c06a83e90c890a6614c843d938e21e214cc0271276018c0b4843d1286060c0c68189032224dc49989351992253406880830b5a251c227829916ee18f44a083e3041a147c49f89450466196601f8bd0853310f44a18191129a06240c1893701a216b44a3844f126a020c013893b00c605a42a58c1b12720a64054444f870a0df44a7844f12910a66013893b04660a622d6c43d1286062449a8083030624dc0688191129a06344998cc9004e24ec0b4838107d20c3c4128b77127e152c60d8658887b10f4201444f8606349a21ec43d1266) (q (ReplayFast.packedGroup 6 0xb600483ff128d004e060894b00d200244a3840303f624ec11989c710f209840098945007e0d04494808700d5004e0348009128e100c0fd893b0466271c43c826100be0bec0098bf10012251c0438949071e1182009c009128e0ccc2cd8009128e0cd44e3887900be100c130806903f624ec1198009128e0e3c4a480870aba15f4061810b127a009c01689430246146c1738285057e077c49a801313e6053a091c40303f624ec1198261138e21e402f80690012251c1c78949010e15942e08397129e030c085893d0982126c1fa83fd131100b620181fb127608cc13089c710f2017c0048947071e25241ca894d19ce16a4323802c821703044a580690012251c20181fb127608cc4e3887904c2017c04281b319de2fc42d385491322251417d8cb51a4e252469b894e8183134c0048947138e21e4201826116c6251401f8b2d0012251c1c4833305e203044a4894f004e01b4091810b199624f424f80690699048e20181fb127608cc13080c11292021c4e3887900be01a4004894716c619644a2410b928605e40be8933080a2532060c00900eb32d44a340698012251c034844f129901ae65a894880d328544a78009128e0fdc66d40098216005c013807500120a14034893302660fec09b806b129901a60918074801307ec49d8069129603044e38879080608cc0f18bcb0a8a16842e085dd00ea0984269894f0a6a0cf44a28bc100e224e400481bd065e24dc1f18137126605ec4a6838b0d6a146c26140c189260302085c37b129201a44a589c710f2042c19e89da821701a44a5840303f624ec11989c710f2098433480c189a6253a03ac40303f624ec11989c710f2098402f8075129e124c1c186950da901d603484d3129501a618f840303f624ec11989c710f2098401389df00ea0cfc1ba894f018224f40468251018a01a449981230cce042a091c1790256250a060c1fb1276271c43c840313be253c18f80750182250c12b8123025624cc63a808b12fd04ae0b982b51269048e0fd893b010a0dd44e38879067e100c11982610217017c08540c183f624ec0428375138e21e419f84030466098402f80c10217179c48f40c182f2274a05dc33f13d5029e1a089c2814708dc5f84075928e24ec051893900ea253c4ef843c814708cc03280c106e2005c01389e1129e0e4c1cc8949129a021c17b88e9014230242f38bf1177a15145f7832b13da0a1450189d4814305c40bd89f1126d01d6119825b072625241cc894d11d2021c0608371138e21e401e89cd125201ae0b88936805f0bec693402d926e05144a0402b82e2339a00ec87901420294053801d00d624ec01589430cde0a142cf402b8142029403580258c6a24ea00ec01d004e00941258c48803b005c016801d005e023c4a4837b037e251a012c93710f224fc0128371004e031403a893b0056042c0f88c93050a02941b8802708ca118c05183e30826332449a80bb0251042e4a182e910f2028405389cf127219ec4b140a386e2009c0858464805724dc43c8371004e009429480a308ca00ac085c32512920dec1fb89468057009c664802b1269028e0138c9280eb18ec44f8285043100ae29480a506e2119432e83e3082602ec31e402584aa095c49d889f1285005e0198a0b128e070c49a81090216005c1b8838307020dec1ba894f129a25244a5842506ba128c27a852508ea0c9200bc1c3126a272c499823901e60094015802704162534091812b02ea253c1508399018a005c4a58291189e24dc44b893e802f04ac105894d02ea253c15083870246272c499823901e6005c49b816d0ab5005e095820b129a0e1c50589470286279c43c80170bba153c03c40179416251c4f38175129e082c4a6814310f2272c499823900c2048c0958387054201d4491832b1292005c05141758256082c4a68025038624d40ba893f189e252c5058947038a24ec24983870246272c499823903fe05b449b8143139105d65058947038a24ec249820b129a04ac1c38123139624cc11c8025005607fc0b689370286321443c89df129504ae09181c51276282c4a389cb126608e40958175129e124c0f289430492093c49f893d080223ac4a585a10bba33ac4e284488257030c09181c51276082c4a68a0b128e272c49980f3013e0304130894b127e286c12582450256253c49e8577092606320bac123038a24ec4e58933047203cc12b8251128624f40bc82891881048e0e2893b041625345058947004e0f8c09180c104c20e1c4a5893f018611d450d824b048a117c4a7893d092618cc4e8834e8247282c4a389cb12660f8c0e2893b041625340e1893501e60094015820502da05e409189371286050c23b817510f2133c4a7894909260bdc1238c85129618e42ec8b7714122502123c477016206a2102c247054208144a74247939624cc12389431416251c030823917e2152412681c51276070c49a823908462832126c32900f210f2123ca0b128e272c49981c51276018411c8289048e253c1508bf10a92166c12683290aa6280c4ea8938849b08e40e286611275091e0e2893b1416251c11c84930cc208165058947038a24ec2498694838b082c4a68599049a24f412a894f010a08e4123893f04c2272c499806104a6250c0bc85650bde0d3c2f3858d018603cc0138205126e0ba42ad817907c6071422f434f8386) (ReplayFast.packedGroup 6 0xafc4ad44e1907212cc3c34447888e07ee25981fa89b70c6c016443d803225740a98ca906b225f45c383af087a030410d84aa899f00644ae815519520d6415f81e1095631941d784a381360daa213c44d09de13a421384a3098d00b600c895d02aa00b2183c019060d131e226852a88e311c462844c380d6129a260c2f30629119607c8464893f0dd419544658826053200cc0190d7a12cc344409f813e01ca22cc61319b1114e1628c50889f0a1c2778ca888930b0427a4447906e12c43c0443d87560ebc4da443985ba030a110c08b110107e61108982802326ec00881f888470dcc1d08c0d012d10165aa83e088070de41d3426387621362038c263115601c2200c15705850f2e1e5886a816f02dc46043f586f22252038c03b01a201c21f6c08504622fc21dbc0850102267a1cbc2990bae248a1c9c36b01c202e61b580b906cd0e1e1dc843109cd09de13b8c4a86e3045c67b434f8b6a33da098c131055e32ba192c67717c614f218fc52f0c4610bc5cc419983322f22173c2ed18162e72169ca9515122a44524863b11910b463f4870f03361f4a11fc893104108ee11f823b15dd0ad642584dd0e6d0aa60838a0e854f102c19a42a5877210fc1f6411d89fa0ee421886088237046c08e803684a305ac12842a1810a25ea14dc37912550a661bd8d0085270dd43224291807225e2131c15912410986285845880cf02044b0404d80ce013212bc45711ed094e198851f06d501ae212806a84a3032c4d8424f82e625a2126c5dd0a9e01c2125c251094a326a123c4eb055109166a28b3e847b04b40a341bd865206f211cc4810929086618e805306d50856257873a803705c400d420b80ae19ca102c21d039507fe12981ec83f712bc3c241f182b233da0f7c27319550796229840683c70dd41d14027804e13bc4ae41e1860e12b20e2cadf15d20a2453141c386ea236a0e0c16d033d06fe1ce8439120d06f62828b8d0c52136a0dcc0910446222a0d9c05318bd06361be8cd482eb02ec1ba8d3e829f03fc0ab412b81fe05fc0ab4123898a142c296410b8912009a078c0450196056c2c0814c8187131429640c18992131a056c31b07c1029e42684b30f35028e1b7836b05fa0d72050c08f0722337203ac117076d01ae0c5871480d313ac27982a6805b00dc244821d004f0d64256402581c6027200ec4f109d20a9200bc37702fa179a007c25719c1003606b80a28013036463b400780a621d2002c29912820014119820d127d00160048005001a251c003800f0521001e00289c7002e002407880071292003403a4007939624cc4e3837f06fa001a00bc005001203bc4a5800d128e003e1bb8cbb129900364e589330012271c1ba83830702252c1488007929e00744a64005800a009c2a285a3139624cc0b98935001a001c49d89d9002e24fc15f893d140206bc10a4005801a001c49d89d9139624cc00480c7138e21e402f8bd1000a00f44798939050a003a003c025127e00344e589330012271c43c89d9000e05cc0bd816d126a253449b8291004e15142a78bcb0bf600b44a389df129e19bc14285e9141900b600489cb126605b449b8291143200244e5893302da24dc148817b129a271c43c83410cca2512013c009139624cc0b68937052205ec4a680c7138e21e446e8079128a279c3328946800f009449f89cb1266002406380b3138e21e402f85e717e22f4441285450b36001c1f1807903c20ca419b8946804b00344ec8017939624cc00480eb126e05b4077894b018e02cc4e3887900be179c5e88545000a00fc03c855b128a0cfc2d6400d939624cc00480c7138e21e44a18179004a1bc400480c7138e21e44e58933128605e40128027138e21e4006803d1272003e0dc8009016207b2006c9cb1266250c0bc89c710f2017c00480c717a2250c4e589330006003c0068939002e15145e589e3139e24ea00bc009018e271c0388878801b021c4a4800d139624cc4a18009002e24dc016893b0512154c2ce8bcb16ee151468789ef07c6149a016c027010a07ba00bc9c710f2020c49a8087129200344e5893302f20024063801705d2306c2a2854b0d4616e42b78593129a18f40d1843705a5009e4e58933128605e400480c7015a271c43c8017050a009c49d802d010a021c006893d129207040348945126201ac49c406d88ee133a035c1251786306a034c02d001a000c14289cb126605e400480c7138e21e4034893f01de252c1a084e100e501a6016800d050a272c4998179001201a4148893705a20492034c285139624cc49689c710f215144c8402d850a272c49981790012031c4e3887900be179c2a28069005a26444a240698012031c4e3887900be252c14880ef126e23c449f402d939624cc0bc89c710f2017c00480c70bce151405980ad0156005c1cd8a1701e22504149829b005a24e44f78461128d00b60dc89f4804f272c499894302f2002406389c70c6a21e2009c46b088d002600489470026009c1ca80a11299009e0048947080607ec49d8013005a24cc0bc8943004e01b4665893d04660984034854d0b5e098c4a08207127100b601680c1129600244a3840303f624ec11989c710f2005c0138133050a01a42a28bcb03be001c1988c291292029c4a24069805a03044a58009128e271c43c8991142500b60098009128e00b4499817b0479))))) (q (q (q (ReplayFast.packedGroup 6 0x9b411a82c9008e12340e7840b0c821e243d38b9908e60eec21a85ee829308640de81a7096610f428a86570b92098c32a86230c9616dc5ae864d0b62052418883c1116209b41378047091a073c29f828f03320a3433c87ed0596342429082e702f60e1411b80d70c7506663b587650d0a1db447f8cb3077e06fc44c8243003606620a4c75b0dee1d440a4875884c71cfc13186f4887b044405a83c30d12121c26d843c86231be438188b30e01098e3a089170e8d086610c81bd034e145432b85c90caa188c32686110bfe12cc131869106221d9c3c789170df90c4629383110596223a188c3130e7a223c33982e70e01098e088835904c62e1c1b58053063a121c1e7868884c7098c0884305885e113a131c35909a60a1c25584ef057225720dec4f909fe1a4a0d3c40f034e0eb428a864b0cae2d742e484b30ea61e241828764834f04440de81a7043312cc35a874e834f2e743258b8d0ca6178c32685ff096633ec088840d035a12d40ed842f034e23620d6ccfb075a0c8c26c8643066a09a4107824501720c342998353062216640d681370b4906f61d6844b06b22e1c1b580b90432014c1348d1504c6121c1e7847d096a1a2421785190c9612cc0de45bb89fa13fc2dd45258f6a1d6c3ce85250f511ad638684dd0f311a4e25987628d231bdc3ad875503e21d62347c3c30d130a1c65484b50fed0b9e0cd82e684f309e410242ab898a0aaa33fc1170506123c1ec422d845a059a102c489040904361e2810c85ab036416a40f182d603c221cc50d0871108e06784228cf7079c102431186222e043ef84dd0e4906f63d387c7037a1e22339c8530f1d19be18688a48cd30dac23e835308a203120d2c451034a11f2214c18b0189069e0d281a7018106b63c5878d0ef21e4c5a683b917460e6c5d9405d835a10a402e439f873e1eda28bc0af0a2d199e65a8d27095519861a980c48bd321a439a819b104d114e5cc819b085e114c17643cd8e061bfc5a8870085b71314637859d05b50956010809c83ff0f342f441ed83da07fc12a4659830614ba05dc4c509b20d84253403d807a02ea322c0c109510d6e0fb84d883c300dc1ad81e0804b00941b34643875a19fa31fc4b30df118ee3478be68c7310bc25a844e8c6b1c9c19487308c53235c3148ac48c67044434b4629867a2b1a30fcc0f10c5184e3d784b310c1169e2d388ee8c1300d449480c91365169e57d833f15fd14ce02b831c896f00ec01c8004888f03440d14245848a111c550891088b3140425b44479a820cec486439f895e1eca1cecd3d16890cce47a851485e707ec3ed425584aa14b2088c1110b4d0a7611582ee822313fc28a864d0b6204443a5829d05e61ccc487840f108d0bce27f85150c9a16c42598709121e103c3ca429d82220ccc3a584ff11620a7439987bf10ce08a445f429d89fe145432585b704da0a3c25986990f6e1c241ce878480b701ec02d41118666044427f85150caa188c20684af096223843d9819b114e1f0c285819b08b22e62088c5ab081e0a7408842db8b32136214ec4af0962238422386930f661a441ce423f875a2422088c11109fe145432685b1095e1f4c38d890f1031044620782f310f613fc289864d0b622e44257823f10361c6c40a81110d6213fc289864d0b6223145c880470ca618b42f1864b10460b6c242832911da0c3424c83bb06860994299839f053917be1cf8bc885e721ec25788fb103105d617981748bd32e2c45745db832623622ebc1fb10590b6e3e98823090a0b6a2ddc4b30ead0b6e32685b10c9607ac47642ad85b60ab2201c0db08050a9628082a480270ddc00941a181b206820e1c0d1038516e60fd883a85530a7c15443c5878a1eb2214c23308510fd611b83f482eb0cfc0ba41b984b606e22dac0d713f900260b88008802705c400941a182e206822d7c7ff0f9e137438943cb8c3e0f2a22dc45b17f901c620a80708b5b23f442345ab91be234430645a78b4e1d74257875e8b4f12c4259880e899b015401b43db822e0f6a1cecb570cae172432a862309fe2e4c0cd82c705921714239839f073a2f9a1d9c0bf07650b8e17184cd1a4116960d28146825f04bc16d82a288c7055423145a1886e2e622cfc391017116761d783ab0189166e25a8d2089cf1d2426e879087970f2c42d4471815e1baa16cc2d905b603120d9c36703660daa20dc4af0e450cce10a8332880b0644062400f834e003a199c7c90edd005e11a8016860b148448587ec83e3106c0f88cb2855b09cc0c7818b0b760ab212cc305066507ee0fd84e083d307a412c41fb8b3a101427384b303f61bec207877f0f06066c26284fb175a22fc32a865704b6188c2e484d917260e6c162847089cf101438e8781096220dc20788330336102c273842f0b35167640a84b30ec9166e4198919105d14961dc8994821b04340568036880b149441584b30ef1006600c840484430064110411b8032046a2ccc0191195078600c81e08143006405040c1803203022c0c01917bd001e00c8006801f0064007457d803224ba2bbc01911a513de00c84f68aa7006466f454d80321b1229ec019190d031600c80c4806f006401b453580322d52292c4e10a4a12cc293c6fb09ba1d0a292c7d709ba1c72101c20309b1139e2628c510a560b142868cd90ff9109e262844d098e109c62884eb1236) (q (ReplayFast.packedGroup 6 0x2b7a005c00b0207153c2fd801301c62bfc1bb83688017037447780e300162bfa001c0e315fe2c041bb8003082a2bf4081898f01ba23bc21185f50a92002e1b1800a82072c040718aff06ee040c2ac85fb0845040e5808003082a2bf418180ab05fa23bc07380e515e62ad411b823116062bbc2528b7f0cee06dc56f89ff020606ec26644618a920a4220ac0e315fe0ddc00984230bea17cc2a4855f082a2bcc07080e70b76263a20ac0e315fe08d41188af715de10542308af8882b0fac20a8533857e2a4a230c0b308c1002e4c88af88007038c57f8b0106ee002c4c780dd01be108c4778ab501c62bfc00980c700be17d42f885490012000c03944238026038c57f8369818e0e9a005c0e315fe2c041bb8013018e02040058a6700c205ec5b2400b81c62bfc58083770026031c05980b10156002c55a80e5140a23bc579803906d201ca1bcc8ef05fb00e40718aff06ee004c377400b8102038c57f8b0106ee004c05882fd07c60de42e5800900be000400588ef01ce2bcc1988afd08460d34113822309362b7c64d8aee86f3004c0718aff018e0de217ecb0102e202040718aff06ee004c06382fd16c90de62f883a085fb004c1ff86b881db27fc0748afc802703b40718aff01660bf40178cdb15f20f8c1ff83f70ad232d45338b0101ce03740728afd117a0184579898f156a03bc2a885cb0c2e00244b680130462126c28d856115dd0bf607680b3160614cc17e8b0101c62bfc1bc80c7068223bc07380dd01ca2bcc4c78ab501de11ac3f142fd81c62bfc1bc80ed018e19942108af915fa0d0404388ef0286039c06e8139156a2bcc4c78a6701de08dc030816d0b2d03b60718aff018e169c57d80e701ba0394032837506762bcc4c78ab515f202040778bf301da2c0c11b855d042f05b42c340ed81ce2bcc03280e315fe0dd40728ab501ba263c04080ef0aa216d457b85590bf6172c0638539160203b457e8299082619742348b6c81db039c57980e5156a03744c780810b6a2bdc17e835d15de085c07645878272299a29cc0e715e603744c780e315fe039455a80ef0ab217ec1ba80c708d60e921aec4a51a49085e02185a30102038c57f80b30462085c4eb800909362a4c580842506b903be33b80ed84122b7a074c15b152603fc29c40e381c6134c58140e381d223bc071898f0072031c2c485871a0e01cc2c38afb070603bc579823701d223bc02f80e3131e02040768ab5018e15142d285e702d62a4a2c3c587160203bc579823701d223bc02f80e3131e00e40768ab507ee0cc457e837f13ae2a4c2d28c6c8b0f03bc579823701d223bc071898f007202040768ab5018e161a2ddc29111dd16962a38bf30a8a03bc57980e911de017c071898f007202040768ab5018e16942da8af7012e088c15f8aee8b4b0e0c1bf8afb196a2bf22c4c58915f60e0c0778af3046e03a447780e3131e00e404080c70b4a16ec60b45bf810223bc01c8c168b7703b455a817102de05ac0b68b0115ee2a4c5338475197a0b7423845a581da2ad42d2817102da2c042d9c3fb14cd16962c48afb070603bc579823701d223bc071898f007202040638c168b1303bc579823701d223bc071898f007202040768ab5018e19945808587870a05c460b456991de2bfc2d383410a67118457c416782ca059c267c5870b1216cc2e384cf050507860aa81e08a4f1f14259886e8a4b1c5c08b88008a3b0bd40c687a3012910161c58404867f2d1c48a833f1685136e1078915092607dc47742d784860e1416b851d0b7d133e11482ee896f17fc2d8867e895320bc259877a891b03d42b44487896e01ca22dc4f70585113e2088d4708b9112e06c83a6887b0194043837b17e10f2e3d9819b0edd0ea61d483cb10ad07560dd81d4882f0cc44ba87f306cd0f760e987d0879b0dcc32843bf8b960faa1c0c56f0ba60fa41c08601061d0eee01f80731322034455c43a98796187a034c0c5189a060c034417982f224a21cec39d12250cd657d8381160108f611e80368473119c11c432383aa254c45d43118b7210cc41842e78e6e1fc408b884a85cb0c3468542ab8f2e045c385428d83f6205a137c0b306a60ea405c421986260ca42828b8112e2180c217862d043214aa129c33104a60db2012c02506d9086e32280c104361984253426382b23042130c349017108e65f680b8843312d411c420584e619ea101c2e50b3904b609682770352051a0e7c4c519e6030c29581910b3901e66118078837f07540dd8c2e837b0c8c254821d006d069e17783f516d506661e283c3015a00b20c0c5210c7219e20a4c1110292060425981ad033216ec28a4199822207ec0d381ad0cae172432a86230c9a18443258111033214940de84530e021bdc38383cd0dfe120447684170d8106f63a8876b0ee21da41368481070d06b6262812304c2116c16f82da834f195c2e486550c461d0437a84530e8d066663784c5050e13bc27484cf018506060a48111033213141d684d903ee0aac1918c6f03f60cd4101864304d2083c13380b9048a0d4c1b1831b05b619a427b83df07ba06041108205021906660a48111055616ec21384b3098a0aac0fd85130c9a194c32585ff0bc62e340d64149837a069c28a864d0caa195c2d886230b9208640a484b30f761c343bb874f0ec61a7c35088bf1726066c13783c11162) (ReplayFast.packedGroup 6 0xba40d082590b1900460b882a907c6111430d8595033d00360718aff000e2c0406f8ab508d603740638a67038216442a4818c800f000c00980e315fe031c00880ab156a041c0038af9009e23bc1dd803f0a8a151c2a5857b17e6164c0228a93001a1b340ce819f131e11a4070851715e6104c174814d15ee03e4077400d800e2be400980e30156013c47783bb0a9e17ec2a585930006004455a810715fe031c074898f01c22bcc006851708d2100c0d18b0305d2288c57b400d81d2263c0558ab5008a2a4c0ac89ff000604040038af9009e003400980e311de0eec2a285cb15fe104c1f58afd06060a9c4df4045800e2be400980e30156013c47783bb0a8a172c0018aff015e04240ab86a3008903a60038af90026038c055804f11de0eec2a285cb156a000c57f80af02b603a45498afd0212055c20983ea809f02ac55a80dd131e04cc0af804e8267001c57c80e315fe03744c780e715e6000c00880ab156a041c00986cd0aa215642bd85fb05362c0c09982a9057a288c5338465152504ce07380ab002604ca003c00700fa23ba099caf3156a1c6457b410782de05b457b80ef8552299a074c15f01d1001e0558ab5020e299c0b6806f00be000c0718aff018e199457d837506ba038457980ef0a920fb457781c70266021c0418afd152604240034133800601bc0558ab50cca2bec1ae80e115e6017c0838a6702da038c57f8375018e03bc2a483ed15de04cc15d8af6826701bc0558ab50cca2bec1ae80e115e6038c57f837500be16d42a2818c820f01bc02f80ab156a0044001801301c62bfc06380af0552041c0998af704ea04d44ff803b0cca01cc57d854506ea0d74070800715e62bf404385b4815705d457c80ab016602c42a98af3015e14f44c780e511de004c148854717e6000c27684f30cee2b7c02c8c2682eb02ac05980b10aa62bcc057853d131e0394477800309da13cc00980e315fe05d454986a50cc6057411389ff15be01546134175815e02c4059853d131e038c57f80ab0aa62bcc07288ef002203b431b85510b9611dc28b806b008b104c02240ed800613c427684f30446082a022c3eb15f900460ba801107ee2bea008c01115f203744c7804501c62bfc1f182930baa157c5f980ec82eb0f8c0088af901c62bfc47783f715f600fc0ba401181c62bfc00883750cca2bea105c44915dd063647780ef80263072008c3e30006038c57f80ef07ee0fec57d8a67002223bc36f8b77049e0af4549401195f6000c00980c701ce03945798ab502da0044118817985762bba077caf7015602cc05880ef156a154c5798235031a263c07288ef0072020400980c707f605e453340ef95ee0f8c00980c702de03bc47780e715e608d41fb83fb15f6004453340ef81c603bc57f418d81c62bfc06e80df11de2ad4077c3f705aa2bea074c0e913fd03b606e898f01ca2ad40db89ff018e02bc04a80ed02b6104c026c14f1525000e001824b15f60bf44c7818d009a2be40718aff01ce2bcc009820b16060a6c2f98bf301dd082e03280e315fe0dd417f8af70026031c105865d144611a41f183a116ce0a4a17fc0e5156a039c57980810026038c57f80c7046a05bc5d2420b8026104c17f8a93084a2bf41cb83e304150bfe0728ab501e203dc027404d831a039c57982fd131e038c57f824b15f60dd400980c7009a2b7c4de8676809b063417e898f04962bec0018013016602bc055804d041707ec0728ab501c62bfc1ba8013018e11c423483a10be62fcc0db804f827e27fa026c04f07f20fec1f9885905fe01340fd8c5f04161024231810c831b0bf44c780e315fe092c57d8375031a23ba1aec98f11de00e40718aff06ea004c063805305aa15542f585f5074211a428b841301db031c05781b7012a0a6407642fd8026037406f88ef156a30740718aff04962bec1ba8013018e334216ac3e307f6070c533425985d21abc2da400d81ba23bc57d8013018e00fc03985450a9e15242fd80e315fe174c14983e301be2ad40708af306ea019400980c712aa0e9c57e846900d62a4c041816b0b6a00341f68af716060d74577424b9976000e0718aff016602bc0588b0106ee000c2358ab501ca14f4477818d131d06ee1fe8258831b004c0718aff018e3344148403d960200f457e80af016202cc0718aff08d62ad429e898f01020394477805f01d62bcc1bb8013031a089c1118adf15de092c64d8b03093608dc1fa865b087630cc2fc418d815e02c405980e315fe11ac55a853d131e039447780130cc500f60718aff08d62ad40758af3015e02c4059853d131e0394477837700260bdc01e86370aaa15445f785cb124610c41a5403d802602c4113822315be2bbc64d849b069a002e23085ea80072c040018afb0016263c01e8ab5020703941bc403d810201940718aff00260b5401e80e315fe0ddc17e88ef01ce2bcc11a823115ee2bbc21185f30abe2fcc0818afd05ee063429941038162129433b8c9b15bd00f6581803d15e6039c47780eb156a004c0718aff0c9217d4029c01308c100f6040806501c62bfc009823708060b542fa8ab50a9203942dd400b80062bec580800b01ba23bc0718aff1602004c029803d15f1014e1bb803f0ddd00f657e808701be2ad40708af300ca038c57f8013007a2bbc11882d4807b014c06e80e315fe040c0ea88ef007a))) (q (ReplayFast.packedGroup 6 0x27fc00a8af90092025a036c015028601b41988d0680db001c00a89ff00da2a4c0ae814311de2be4024801680db020400389ff026e299c07a806d160205ec03c857d045e0cc457d833507d2156c06480cd013323bc1078af280f304dc533806d1602001c4ff80f5002a2be457f8079012b0cc457d407986760dd402bc30f07d215e42ee8c62802b001c4ff8363131e00541988afb06be2bfc02080cf02be057455a8a93028623bc2d384870a8a04dc533838100da2c02020caff019e001c4ff804100ae01e41f18143156a04e4533809511c9025e1fb8b0100aa02564c985708127050c55a407980ae001c4ff8143156a04e453380f502da0764451834680af001c4ff804111de005c57f88ef0d4a2be406785a70cca2c0466b85550ae61fcc02ac00713fe0f8c1ff89ad14cd014e4778adf077a2bca00accb5002a0d7c57f401580a60054477405395f6014c067800713fe0104039854f0bf6078a00ac363131e014c57d837507c6001c4ff814302722ad453381b702da00542a8405387360f8c00389ff0b4e0d8c0a1898f156a04e40db8a670aaa15cc472404f8102001c4ff800101ea05ec2ad8503045e15c41108bf3036e2ad2026c00713fe057c0208a6701ea05b402683e3009e15ac08c83d311420762027c00713fe15540db404d800e27fc47289970ae1010e00389ff06920d7c1b0803f15f2263c2aa855717e6020406585730b2601345498043027227dc53383e311c9013600389ff073603dc12880f1017a093c2c34043800e27fc021818b084a28941f183fb008b2394533404395f6019400389ff00022c0419a817100721574281822f14ce061c2c0403f800e27fc1b0803d836e263a01cc3e90b0d00460a188ee8013264461183cc800f00240038af900ae0f7c5e94007800e04fc4778011131e00e40648469007a2bfc23d8475156a2c040b8803f15fa0df417a804315260134223804f008a17aa027cafd06960d34209814f03122bdc1748af309aa0ae4682404d8b2201162a48c6c8087056c28e403f800e00242068330807b002409f88ef007a0ddc1b98b0108422bf2008c001022900362108b008013001c09f88ef08d22bec0048aff0b4e0dd406a83a1002217d2004cafb000e04fc23d8475156a2c040068af9026a299c1f48008801b001c23d8ab508ea2c0409f88ef01a22bec19e803f00e615141c0800c807b001c23489911846194201acb03046e2bca00bc291019231c200ac5d30ade0cac00a81268027036403c401197ca23ba003c01315f2001c208813d07c604fc09a8ab511de299c068803f002201cc00b85450ade18f407985e1091e2b7a008c007027a2ad409a8a6702da04fc208801315f200446838aff07120fdc26984d703762c045818af302020e1411b88ef01a226fc2df898e802f00fc06883e300e615142a3856f0b9e18f400a83168027004c0038410802704fc1f1801315f623bc00b8aff026a299c004813d156900264778365131e0d7c57e800906f60bdc06488bd006a0cbc636816d0a8a0c9c2b785cb0c7a04a41a680fb01fa141c24284b90b9900d647780c90072093200bc3e300262bec09e8ab503860032009c05717a6001e0038aff07be2be400883d3081604fc477803f1322151c2e784c1062a2bec17a833115f900461a0813f11dd003609a8a66801326a4148400787be2be409f88ef07a604f42058ab5000e25d4683400781a200fc03985450a8e15bc2e784c1062a2bec178801507120ce41f183ff0c7a299a001c13714cd000600082fd131d00060038b0100062ad40718aff08d60ddc00980c701020e842f985f10bee2fcc2c9800d0342025400080430072002456f88ef04022bcc12e8098801b00444ff8003156a0034057815b009900460718aff000e2c040018ab508d60ddc00980c70082057c3d580948007001c58080b3015e02c429e80eb131e2bcc00189ff002215fc00b80ed152605dc0ae80f70295005e0088555015e02c4059853d131e03944778039018e025a008c0af016202cc29e898f01ca014c4774003801a001c580812b152605dc00180af016202cc29e898f01020394477803901d62bcc0718aff000e2c041bb80130c1208d4118817915ed0036209800d00222a4c00b898f02b6057455a89ff01ca03ac01a8055042500d60018413001a00445498017131e05744ff8101000e150c08f4017800e000c20980110a862a4c00680df156a05644ff8101137d00460718aff000e2c041bb8003057a2bdc160817d15de00444c780dd01c2037c4778af3156a0a8423582e90b26111a008c003057a2bdc1608aef000e2c040be80e315fe0ddc063801115e6039c477805f00a627ea008c00305822bbc04282bd15ee08ec0038b0102fa038c57f80c7002e23bc0728ab508d6004417481a2802f038c57f800716020ddc0098039006900360718aff000e2c0400980c7001a263c0408045156a039407588ef15e6017c01c804f007a04dc53380e912ca2a4c07680ab01262bdc00b855081d311842bf40ab857a000a01ec007007a2bec580800302ee05ec0be8a9314ce2bdc14f8cbe809f011455a800d131e001c0818b00808b001c580817101c62bfc23580c7033e00460038b0101c62bfc00981690b2900360718aff000e2c041bb80030026031c06e80e101be23bc5798ab500be11ac006801115ee) (q (ReplayFast.packedGroup 6 0xe240018afd005e2c0c1bf801111de003455a8017160211e40004017802223bc064800713fe00ec0bd804f0a062a4c2b8815d1325002e0068ab5026e00440054013873214a4268400b94ce2bec0018afd000e27fc477803b0016005c0098922802f002c00b88ef14ce000c57e8afb06f6003455a85a708f600060068ab500020d9400a898f019222240d48a928017005c4778a6700062bf457d837b001a2ad41f183e91602061423b800b0b4e0ca45b8887f0826146c269801505322c0c61585ec8017001c4ff803b00062bf457d837b00162bfc06a8cd280172bec0068ab500062bf45b8841306ca0a64005898e802f001c4ff88ef0076299c07a800315fa2bec1bd800d156a2be46838057002e2c041f1801f15fe2dc420982990bd6152403b401f80062bf44c880d50a9e17ec4aa40178092318c009c5d90bba2ddc2a7809f0a050046049800d803e00340088aff08d603640018afd06fa05c40438c190022005c4c7801315f2008c533802b007200d458182370d062bca01cc01115f600e409c85a68073000c57e82f70a922fbc0088aff01b2001c4ff849f007e217c477403585f60ffc17c402b8022003457f846b01b2000c57e85f516d9008e00389ff01ea004c57c8011001a2bfc23580d900062bf41be83a50bea15cc472830f07c61fcc57d40138022000c186836680230054006817100062bf400389ff008600444c780cb036e07642aa8551086215cc01588e50025004600a8011001a05c40018afd000e27fc0118afb008210f402285730072341a011c01500062bf40088af905ea001c4ff8049001a0df40b880870002008c1f183ff00aa299c2b88b7700c203d42af80a90a76225c0688af311de099c01a4045802a001c4ff801115f20124006817100062bf4020843d17de1524025404380062bf40088af905ea001c4ff800d06fa01144c7804715f626dc021404b80e6248c01f88ee808f000c57e837d0002008c02a89b70ae1011617a81b70f460d2a021c01500062bf4006837d02e2021c03280410ab9008e5b08023013900e609c80390089010606880d7013100fe01c800c806b06ac0018afd04022b7c0d78aef043e126c1a6401589ae134c01a4011802204e447780151526061c04580d1000e27fc01d800315fa00341be8171010e000460b822f018a0e34581823709ae2bca01ec3ff0a3d0056477800713fe000c57e8071001b2c040018afd010e001c4ff8cbb15f601941bd82f7001a005457f80170b4e03644c78217041e082409c8af315be299c02380f5007a2bdc2b38b03046e23cc44b8bc90a120ca41f38271036218942b1403d80062bf404386470b6a16a200ac00d1602000c57e8cbb15f60dec0328087000e27fc00080151a0e085c26b84d315e62c0c06b82370aba2fcc0db804b131d0056580800315fa32ec57d82f706f6001c4ff8365131e057c0db85510b960d3400a81390099005600184d709a6014c682805903a90036580800713fe003400a88ef00760344039854717e600fc1b2803c807f2c0457f8cbb15f6001c4ff801511de00ec06880730a9e17ec0018afd06f60e8a00ac015002e2ffc4c74017800e27fc0af8040802b003409c801186ca010a006c00315fa32ec57d82f706f60054196803f001a034406b8af309aa136a006c03f0716000c57e8cbb15f60dec17b800d15f2005c008858f0ae2151c00389ff00920194043800100e623bc10b855d045e04e453380f5024a017c04480c5080a062c57b8a93058e2fe202fc00d000e27fc57c804900062bf465d8afb06f60bdc00b80110a8e01cc4778139008701344c7403f80062bf465d8afb06f60bdc0068017002217cc57f80d912a9005e001847506cd0056006800315fa32ec57d82f706f617545f785f5002211a423a844b15fd00462af800315fa0d2c20981fb08b9003665d8afb00062bf400389ff07c60fec491809114cd000e001803f0019000e008898f00062ad400389ff02be010400a8af90092010c00b88ee807f000c55a8011131e001c4ff815f00820cc402a857117e600fa008c36115fe000c55a805f160211ac1bb80d9002201e462b40118022025202fc01108422bea00fc0610027017c533813911dd00460018ab506c22bfc00a8af900262a4c041816b003e0044036808f000208bc062819115ee090c11d8b03094a095410f401f86760dd403287728027000400886a3003e0272008c36115fe005457c833b06ea000c55a80d9160211ac1d085f500262fbc00888ee80db0d8457f801515f20cec1ba8003156a036400389ff07220d44580806d02e211ac0cf83a102b217c45498381113a299a048cb7911c901b62c68079012a005457c85910a9226444778bef1602004601c8292800701b44c7836115fe004404a800306ea0044048801515f2050c47789910a8a15bc2a480d500be00041878b0108ee01ac0508a93045e020c0b98bf08123001c4ff80f50005004600a8af900f215144c8801080f30f8c00a8af90ba615bc1498afb07ee0154580406d828601b41f180910102001c4ff800111de032403c815d1526025c1c7830307ee0ffc1108b0114ce08bc07a817b0ab60e146938b02812f23bc1f1801515f2001c4ff8afb1a0e121c2a285d30ade318c05283350a0616ca03cc8ef0192001c4ff801515f2012403c80179a0e005a03cc06d000e) (ReplayFast.packedGroup 6 0x222c0dc822515c900961c584288013212443087ef007a2042002c04b000a193428c400580a6001434084b30d4d001602c8057010202140028009063606fc0ea8363040e266a004c0590b6200140e68283021e09fc2728cb10011001602c80570b62001418d81eb004a0d64004c6110106021c00440258b620c6c0f586110106021c1b680511962002602f84b3083a1a32002c05900ae00141ab83190049001603f85b100b20184308862700ae126c0418087010200e427184e504da002410e853500620064186802d008e001413e8491130e259c36984a5057e107c4c582d71309011e03f80570012087400c8083010e0ae41b189dd04fa2a3a018c07f00c2002403f8057043a046a004c26d09c601fc0188049008e019c07f8009006d012602b807f0106021c0428a99095a03fc183404780ae01fc1a98049001200dc07f809d176a0b0c058804680930154025403189c601fc018804906c6002400c405582921aaa024c087010a2b8c13e8a1080630204042898104fa0012004c04b00ae01fc0188279091206f40eb8695096a002201cc0590c962d7402b807f009213bc1e38535037a087425a803900ae015402581490d56148448d86ec809301642d88281021e01fc030805707c2019410e806d06c6012415c8072809301540418087153a345415f8683009101b6041808100da0ae44b5407382760432036c585055e015402581490cea103c64c86dc80cb01642d88281021e0f84325806500ae0204043808513420d4c2d880550502043c1f0807f00c232d4016835f00ce266c0368307006e055c0e5818902fe07d44ce897305d22662036c0850102019c44e8957076e268c4cd815100da05144b9406d810a02044cd806d07c60fa44d28071881e117a036c081010a070c108888280cb015c025807f0106021c042836306ca2a642568b1f1a2a11fc1838abd0d2a199c08284fb16362ffc536853f12020f9c0e1406189e609ac140810f078a02b427b405f8106021c20e86d280b3017c02c805f09661a04041858501021b94336405f8c22020c04386c91922004c369405989661a2a02bc057095e015c259869880af1ba402580570c62193c28c405780ae1a540438085110e1bb202bc69500a61934317804b0222021c04286e9090a0b742cd84a080ab1ac4259868480a71464025404f896600d2026c43116a20ee428283290281012e35b867d009a1b8c64c85830c1e004c02586d6809b013400986d6809b19f40418081009a18542c5840f0d961b94354404d8106021c64886cb08121fd4368404b8106021c6088c910da2102c365404996662b241748b24808f01fc0628285010602140338a970a7a03740708297052a0b4a01dcb9d086e192c5c682b10cbe090c152803b0ff2011619086e08087114432c88d4808315dc062852d0492136200ac003002a1bf201fc2630de5006e27e85130caa188c65682b1086e006c25e84bb0ee611b201ec34f172100ee27e88ac807312241024035807220ac3c085b9002600d44188839173a076c32684b10b6217fc3088c790fae16f41bf828307b207442e840358b72004c4188311087e00d44194039907220542dc86bb0d7e13e45ce864b0caa195c5ae86230b92004c4188039106623fc1888523059e069c0cd871c8073004c41885b9173a192c5ae864d0c220eb420484a907a210fc25a8b4f09b20d241c94035881a12a2017c0c311ce073a015c74709661fa2014c4dd0005003e12b802b001e231c67c8028801f00ac007802e8057109c226802b098d003e67c84cb001d00be213844d0a5e00ae275898c802f005c3b04029876215da013c5250fa1007e1c1849319f900560cd87668027005400f80128043181c161401f86b202dc013810b095607840a984c9018216742514013802a004c3198273003e095c16e82e30a1a22dc4dc89051a4216740d9866b02aa15dc1b583670632026c01b8bb117b1007e00f83ad07560ebc26b84d3016a0b64482815303d2167200fc36b01720384454401787ba2042009c015011e0d441aa8029084a007c00b80210026116a00fc029011e13b416180138322166400984d9075e0b643194017861600a418484f504e618ca00ac01506b20d540148309056e005c27a8cf10915005e00a835906a200a418482b3002e0adc00f80238a1a18ca00fc4e906a20d642b084d9075a007c1e48632803f0d7c1f2887f0a22063c22782a2802f0f9404684830b3208346788457031e115429b401585660ae421683c3079e00541b5836d075a0eac18e8021002d005615c82b3002a027405c8021075a0eac00bc4d3085a13bc275842b050e14b410f80bf18a5005615c842d078613ac15b83af036500460cd8c9d0a320b1418f8654801b0b74139840080170b8c26c82031a41002627d8333092d001e47c891480071e3c259884280030044477800b00062bf4043800713fe000457c800907c60034580837d002e0d0457f83ff14ce03d40bd801509ae156c0698af2802f00345808009000e27fc00888ef0076002c50e8054801b00241fb800a8013002c19b800115f20044477800b00062bf41c4839515fe2c041a08991001212a42a28431077d0006005800107c61fca000c00713fe0044477803b0016000457f80d5001a1994580830100a900363f9800a8003002c000803d14cd00060058365131e)))) (q (q (ReplayFast.packedGroup 6 0x17e3938117107d016e219801e802b192c5ae864d0c22005421f8b4f093a0f42029cb9d0caa188c32686110bfe07c2023c5190c962e34329862d050a0ca45d1849509320fc412081df0aea123200cc8c30031008e28c864b16ba2d7c5d58899096a008a00ac64b171a2d74326861107a210fc02282431755003e00785190c9a192c3088b5d008e004400a840d00260eb400f84b30f321e2c2a083d1087e106425a83490726301a00ac00f008e004447181490a32195c2e486550c4609cc2598053002a1bf43cc8b93195a0b14098878a808f0034023840b081e126c00984b3006a146432a86230c962e345ae864d0c22016c02f87bb0e1a2e643bb405f803e016c5d581db0486011437f876917321e72022c3b9054a2e8c0228b4e80b7007c41484330fa9012e025836e80ab0ebc03e824480972ffc1224047808e004c207801f0a32195431184b3073e085446f84af001a066c65987ca808f1814007c5190c9a17fc009800e805310342058047006214643268585032600a42178407003e01540258057086600ac001872f022e08b202bc2b50fe1015628c864d0bfe12cc02984330e1a1d3c1b8879880a712cc28c864d0bfe16c401580030cfe1c0a014c193081600a2025c4e70e0900a6492802b00522544039404788160042011c305003d003e00f873d0069002641387ef0046064c0078009002601544248735003e0eb446c842f081a01d4233826080471cd402a8849022e011a007c73500aa212408b87c110d217a4027400980a61cd43f7800f003e0154424811700460eb467b80090bfa22e4139860f085e012c0d94055881e014e00987ef104e21a439a85e900a6212408b804f0f81014e00f88690bd200d4205885508620ee423786210c162e8c293404f82ca133c44d404782ce1f0201fc2e5003d00f6009801e8073206c2598768806305240068007006a204c018880316b6192c5c68013003e1fe440640318816001c2d7401f803e184a017c3130069007e0178031003d00be207802f103a12cc3b5402f805e216c25987a8805f184c00f802f006300c438084dd008d00c6259803d008d00be0068031005e1cac2598700805f146432a8623033632b420580a6803f00e43a2401b9672244c19e8b40801b004400d850d08720b7445b82ad137234842bb84cb05c609cc009859d01461c4404d8367063201c44dc827303fe179400681c9006d006e00381110292004c40384c50d5a06b4401880d006a0ca41dc811d111a2024217826f075a301c298854d08f9001e1428149000e006c40d871b0d6604443e9888511c6007c40f8b5b0782193432a810f0c22188c01f81991039007e142800702921c6c3e98885081e238a00dc007050a05243e9871b09ba102c4714007850a044427f804f0a2a195c2e480070a1631bc09182df005d001e27f82850292044402785150cae172432a86230022001c3878453081e00aa003c04f00220a14088801b0782043c20b80351162073427f85150c9616dc136828f0cae172400384d718de007c27487d9005d007e63784c51236129c05d821d06be016c00c400798de131424d8cf306b6096c107820d04ce09a400082eb05de001c19f802f03ba0b14164828901a2007c274821b0a62063c53a404f850a052402787370f862d5c32686570b6217243f888c5121e08a4177819b12b1006e02782850292044427f85150c9a1954308862300a60f0408786e70e6221c4008840b0332006c42e803f081e2192029c28502921faa027c2850222126c27f82cb009e14545af865f193e192c32b838502e216dc2e482eb046e035c25f85c10c32015402f80630515013e142804f059613fc32f8c9f085e176a027c149059613fc08885150cbe192c32b8b5d0b92013c48b843303021caa027c4ff0a2a195c2e482cb16be12ec25e872f1a120bac0cb81950db213fc28a864d0b6200ac0b08052809308cc1924043846e0c9201ac04f0df6138402780430a32012432680350e8612dc20787788093138427c85190cae172432a86230c962d74343877f0eca1bec5c988bf0336004c167877d11fe01945b5404383f6138438f80350a32193417984b70bae102c14686570b921954311840f095213f4361883503362e4c5cc88bf08e605f421a823501b6015a008c0770a3219342d885ff00ce004402180490cfe1d2a024c4af00cd010e008806700ee044428c864d0bfe008c257873903f61cf410c804903ca1ca2008c06700ee106c02188e30006008c008406780ce1c8403687dc80cf01dc03c88e10086008c26e806680f316b43a54077808606b42084073805600a4397406d8086008c01484dd0022238a033c02b0e1e00443e940438046010c28c86570b920b8c67d806711c600bc306406799f6010c033802311be0b8c28c86570b9200bc31f871a80cf010c01182e319f6146432b85c909ba233c017874109661f4a021c023022233fc020c26f098a0eb4603804304d20102011c023112213a426284a7075a0d4c43b81a505b500b6445802d03f2269a005c4d709a6002a00dc7a109662142002c0050035007e002801e80cb00141fa4061800a306202fc0051a2d016600288f280af00145d24055800a1592029c00517cd014618d853480970d2463c4049895e1cb2023c78d0966210201ec4dd0e5500e625987e680631ec42598862805b) (q (ReplayFast.packedGroup 5 0x60018005006a00c41578001000e084c20584d7081e105c0068013025e004411c839c800f000c005831b063200040038031055e146432985e3006a003c0f3840b007e046c11e400b800600c41578001006a102c46184170096103c00580130022117400d4001800600c4157807b027e04e400083e1002a0062000c139000600c4157813f081e102c5ff806f000e000428c86530bc600d4007830d068a18d44b783cb17fe001401881fd041e0a8c15f802c800f050c001800500620abc003821304d204bc46640078006001401882af0052001c18d8d1504a60c6428c86530bc600d400781e703ee00fc08d840f00a200dc0118277075e15b4035839d0023003c0068010800f105c00188c300620abc01a8055009623341d5813d017e01a41f040018006001401882af006a2aa42058417158e001c025862909a6135c5ff81fd159a2afc4bb805d0001001e0028aa9006a00744368bff03fa083c003401d800a2aa426984d706ca2b3455f804312ed001e4bb8abf00920002002c0050062073410381f3006a003c00180070e5e238400680130e6e007c01d840b0e4d001e28c864d0cae172402280010b62003c001801d04fe06d427184e504d6137c01c800710ca102c023884e8073003c3de80470a1e1e7a003c5190c9a16c40da86570b9219543118585000e000c00780531046102c023803880a72e4c45f819b173208ac12f847306ee2efc0b1401d8a32195c2e486550c46003c00187d305a200ac3f588cf05da240c22982c50fe20074347805a808b16c42c2800f05061c3c3e9874905a200ac14e889a807f230c367887d0cde1b9a011c2af0426079c0968036802b079c123401180260ea2002c40f000700c400a800f1032004442587910d8e1464326864b0c222d745c6803f000618342588023058a0b3442282730026007c47f8433055e32ac41f8045000900fe00780150022212c28c82730c962e3440c8013055e211400f803f058a32ac41f843f07722e8c01a403f8a32195c2e48b5f05d612d411f4015802a0044007803f00ae014c08b85ab0ce21cbc01882af00460b14398806303de017a01fc053002a003c08b871b001e005408b801105ce2e74382810f006a00c43258b8d09f2044c2068727076a00fc02c812107de10fc01e4059801e1c9c1da82af050a2e743258b8d09f2051c0c987310c6a171464f8d4307e2097c11a82cf0882016201fc00f0e4e2e743258b8d0ca618b427c806f17fe1cc431a84590ff2099401f873280a70f5c00ac065001e1f74387803500a6003c28c8013003e005420687e080a700ac029803c80cb004400787f080c7146432a83d50009) (ReplayFast.packedGroup 4 0xc5c885b10b8600fc01480150032245c00d402b807e00e2012c273000e102c01f8029003a0064157840d0036004465582c505da170c25b800080430d1401a401f868600d200bc3290069001e01f80068027045c45a40118052066c00c40038026005c001852900220b7c170859d09b21664134859e8007005c00f852b09d2000c159891a803f13140014017802e31440014017802e000c02084c5018613a4253820d008a0d7c6794017804a007c02380410006131406180430246008427584e91122087401d84a706460d241c8845f031e00d400084810056005c0e2800f009a00c2015c02b009a00b200bc001002e074c136801b070e002a012c02500821314061812309d2130a012c18b02ae09ec019808b00822dd40ff83b30a2e009405c40478872000a022c89109d62792008c00109660042021cb53123613a424481ec8083000c26283ad008213a4253887706a60b6c22888d5030614c2020cc6f008100fe25980008013066c027400180020022013c001004d005e000801680770004293403980020aaa01bc0010d3500c60008804805b00043f2402980021c2a011c0010ff500760008796803700043dc401980021dd200ac0010f990046000869c801f0004405400d80021d82005c0010f49001e000874c800b000438b40038d2e))) (q (ReplayFast.packedGroup 2 0x16004846900060004259801d006e005401780050052002c003850107b612dc27185df0c5600ec00b89710932125400f80210882110c12080d500c1002600180010966007400a801b000a002c00084b3005200440098006800b10342058007004a00ac0138005001e008c004800c8057001c205802b000e) (q (ReplayFast.packedGroup 1 0xc01e80070002001401f80150036168430e82a4800b00142058008801b103c002400b89660062004c4b30015001e0028001081612cc00580170075) (ReplayFast.packedGroup 0 0x800b000600fc0144003801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21971 : (runProg 6 (evenMask 217) (s21971,get4 s21971 0) p21971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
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
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h94 h102 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s21971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5471 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1008 84),Z7099,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2226,Z3710⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z6718,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7271,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u57 Z2509 57),(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R u65 Z421 65),Z6823,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),(R Z7594 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3030 57),(R (R Z4929 u78 78) u86 86)⟩,⟨⟨(R u71 Z736 71),Z6947,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1995 7),Z3446,(R (R (R Z5252 u86 86) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z5634 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z7130 u28 28),Z1077,Z1077⟩,Z2332,Z3760⟩,⟨⟨(R u7 Z306 7),Z6740,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1385,Z7380,Z1385,Z1385⟩,(R Z2745 u61 61),(R Z4251 u86 86)⟩,⟨⟨Z493,Z6858,Z493,Z493⟩,⟨Z1767,(R Z7689 u28 28),Z1767,Z1767⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5015 u78 78) u114 114)⟩,⟨⟨Z782,Z6976,Z782,Z782⟩,(R Z2052 u38 38),Z3506,(R (R Z5280 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5762 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),Z7162,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2418,Z3835⟩,⟨⟨(R u71 Z331 71),Z6759,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1490 93),Z7437,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2849 u56 56),(R Z4498 u100 100)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z6891 u28 28),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1831,(R Z7751 u28 28),Z1831,Z1831⟩,Z3333,(R (R (R Z5195 u86 86) u90 90) u96 96)⟩,⟨⟨(R u65 Z849 65),Z7038,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2112 121),Z3613,(R (R (R Z5301 u86 86) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5826 u114 114) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),Z7204,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2450,Z3881⟩,⟨⟨(R u71 Z363 71),Z6788,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1595 93),(R Z7502 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u57 Z2945 57),(R Z4666 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6912,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u102 Z1954 102),Z3386,(R (R Z5220 u86 86) u124 124)⟩,⟨⟨(R Z940 u20 20),Z7069,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R Z2187 u110 110) u122 122),Z3654,(R (R Z5384 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5488 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z7106,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u108 Z2269 108),Z3716⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6722,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z7295,Z1358,Z1358⟩,(R u121 Z2551 121),(R (R Z4206 u86 86) u100 100)⟩,⟨⟨(R u65 Z430 65),Z6834,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1703 65),Z7609,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3034 57),(R (R Z4933 u78 78) u86 86)⟩,⟨⟨(R u71 Z745 71),Z6954,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2010 71),Z3456,(R (R Z5257 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5649 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 Z1089 54),Z7138,(R u54 Z1089 54),(R u54 Z1089 54)⟩,(R (R Z2344 u110 110) u125 125),Z3784⟩,⟨⟨(R u7 Z317 7),Z6745,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,(R Z7401 u28 28),Z1391,Z1391⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R Z518 u12 12),Z6864,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1773,Z7707,Z1773,Z1773⟩,Z3257,(R Z5025 u78 78)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z6983,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,(R u102 Z2058 102),Z3545,(R Z5285 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5777 u114 114) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),Z7176,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2427,Z3854⟩,⟨⟨(R u7 Z335 7),Z6767,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1559,(R Z7447 u28 28),Z1559,Z1559⟩,(R u120 Z2855 120),(R Z4567 u114 114)⟩,⟨⟨Z599,Z6895,Z599,Z599⟩,⟨Z1871,Z7777,Z1871,Z1871⟩,Z3353,(R (R (R Z5202 u86 86) u90 90) u114 114)⟩,⟨⟨(R u65 Z856 65),Z7042,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2121 121),Z3619,(R (R Z5308 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5841 u114 114) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z7219,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,Z2454,Z3939⟩,⟨⟨(R u71 Z367 71),Z6797,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1614,(R Z7522 u28 28),Z1614,Z1614⟩,(R u121 Z2955 121),(R Z4679 u114 114)⟩,⟨⟨Z705,Z6920,Z705,Z705⟩,(R (R u102 Z1973 102) u118 118),Z3413,(R (R Z5238 u86 86) u96 96)⟩,⟨⟨(R u84 Z948 84),Z7076,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2207,Z3663,(R (R Z5397 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5497 u114 114) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z7112,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3735⟩,⟨⟨Z247,Z6726,Z247,Z247⟩,⟨(R Z1366 u28 28),Z7320,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4229 u86 86) u114 114)⟩,⟨⟨Z446,(R Z6843 u28 28),Z446,Z446⟩,⟨Z1715,Z7618,Z1715,Z1715⟩,(R (R Z3069 u115 115) u124 124),(R (R Z4948 u78 78) u90 90)⟩,⟨⟨(R u71 Z751 71),Z6963,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2018 71),Z3471,(R (R Z5271 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5681 u100 100) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z7147,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2402,Z3805⟩,⟨⟨(R u71 Z321 71),Z6750,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u93 Z1474 93) 94),Z7406,(R u94 (R u93 Z1474 93) 94),(R u94 (R u93 Z1474 93) 94)⟩,(R u62 (R u54 Z2781 54) 62),(R (R Z4447 u96 96) u114 114)⟩,⟨⟨(R u76 Z529 76),Z6875,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1813 u100 100),(R Z7734 u28 28),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z5042 u78 78) u114 114) u115 115)⟩,⟨⟨(R u1 Z821 1),(R Z6994 u28 28),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u120 Z2076 120),Z3564,(R Z5291 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5802 u114 114) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z7189,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2437,Z3861⟩,⟨⟨(R u7 Z339 7),Z6780,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1574 u29 29),Z7461,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2877 u115 115),(R Z4615 u124 124)⟩,⟨⟨(R u93 Z637 93),Z6902,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u102 Z1899 102),Z3372,(R (R Z5209 u86 86) u96 96)⟩,⟨⟨Z881,Z7047,Z881,Z881⟩,(R u121 Z2128 121),Z3635,(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5856 u114 114) u115 115),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u57 Z1250 57),Z7243,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4097 u78 78) u114 114)⟩,⟨⟨Z386,Z6809,Z386,Z386⟩,⟨Z1659,Z7577,Z1659,Z1659⟩,(R u121 Z2962 121),Z4717⟩,⟨⟨(R u7 Z714 7),Z6933,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1977,Z3424,(R (R (R Z5242 u86 86) u96 96) u115 115)⟩,⟨⟨(R u84 Z998 84),Z7082,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z2213 u44 44),Z3689,(R (R Z5407 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5611 u96 96) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u29 29),Z7122,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R (R Z2316 u46 46) u61 61),Z3756⟩,⟨⟨(R Z271 u38 38),Z6733,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1375,Z7337,Z1375,Z1375⟩,(R Z2637 u52 52),(R Z4239 u86 86)⟩,⟨⟨(R Z462 u12 12),Z6849,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u102 Z1743 102),(R Z7645 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R Z4979 u78 78) u96 96) u100 100)⟩,⟨⟨Z773,Z6971,Z773,Z773⟩,(R u71 Z2023 71),Z3500,(R Z5276 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z7153,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2409,Z3824⟩,⟨⟨(R u71 Z327 71),(R Z6754 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 (R u93 Z1481 93) 94),Z7418,(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,Z2838,(R Z4477 u100 100)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z6887,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1817 u115 115),(R Z7745 u28 28),(R Z1817 u115 115),(R Z1817 u115 115)⟩,Z3321,(R (R Z5047 u78 78) u115 115)⟩,⟨⟨(R u65 Z840 65),Z7017,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2095 57),Z3606,(R (R Z5296 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,Z7195,Z1177,Z1177⟩,Z2444,Z3866⟩,⟨⟨(R u7 Z343 7),Z6784,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1590 93),Z7471,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4649 u114 114)⟩,⟨⟨Z653,Z6906,Z653,Z653⟩,(R u102 Z1905 102),Z3380,(R Z5214 u86 86)⟩,⟨⟨Z928,(R Z7058 u28 28),Z928,Z928⟩,(R (R Z2161 u46 46) u58 58),Z3647,(R (R Z5359 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z6713,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7257,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2489,(R Z4106 u78 78)⟩,⟨⟨(R u1 Z398 1),Z6815,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1680,(R Z7589 u28 28),Z1680,Z1680⟩,(R u57 Z3019 57),(R (R (R Z4924 u78 78) u86 86) u96 96)⟩,⟨⟨(R u7 Z722 7),Z6938,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1987 7),Z3430,(R (R Z5248 u86 86) u100 100)⟩,⟨⟨(R u84 Z1004 84),Z7090,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 Z2221 108),Z3694,(R Z5439 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5475 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z7100,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2232,Z3712⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z6719,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7273,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u57 Z2515 57),(R (R Z4202 u86 86) u96 96)⟩,⟨⟨(R u65 Z422 65),(R Z6829 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),(R Z7596 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3031 57),(R (R Z4930 u78 78) u86 86)⟩,⟨⟨(R u71 Z739 71),(R Z6949 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1996 7),Z3451,(R (R (R Z5253 u86 86) u100 100) u115 115)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z7131 u28 28),Z1079,Z1079⟩,Z2334,Z3762⟩,⟨⟨(R u7 Z314 7),Z6741,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1388,Z7398,Z1388,Z1388⟩,Z2757,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z512,Z6860,Z512,Z512⟩,⟨Z1768,(R Z7690 u28 28),Z1768,Z1768⟩,(R (R Z3234 u61 61) u64 64),(R Z5017 u78 78)⟩,⟨⟨(R Z783 u12 12),Z6977,(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z2053 u38 38) u56 56),Z3517,(R Z5281 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5768 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z7164,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2420,Z3837⟩,⟨⟨(R u71 Z332 71),Z6761,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7439,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2850 u56 56),(R Z4509 u100 100)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6892,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7753 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3341,(R (R (R Z5196 u86 86) u90 90) u100 100)⟩,⟨⟨(R u65 Z851 65),Z7039,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2115 121),Z3615,(R (R Z5302 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5827 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z7205 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2451,Z3883⟩,⟨⟨(R u71 Z364 71),Z6790,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1597,Z7506,Z1597,Z1597⟩,(R u57 Z2946 57),(R Z4667 u124 124)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6914,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u102 Z1957 102),Z3388,(R Z5221 u86 86)⟩,⟨⟨(R Z942 u20 20),Z7070,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2189,Z3656,(R Z5386 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5492 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1013 84),Z7107,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u108 (R u76 Z2272 76) 108),Z3719⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6723,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1362 u28 28),(R Z7297 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2556 u114 114) u115 115),(R Z4215 u86 86)⟩,⟨⟨(R u65 Z431 65),Z6838,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),Z7611,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3056 121),(R (R (R Z4935 u78 78) u86 86) u124 124)⟩,⟨⟨(R u71 Z746 71),Z6958,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2012 71),Z3458,(R Z5268 u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5666 u100 100) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u54 Z1092 54),Z7140,(R u54 Z1092 54),(R u54 Z1092 54)⟩,(R (R Z2345 u110 110) u125 125),Z3786⟩,⟨⟨(R u71 Z318 71),Z6747,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z7402,Z1392,Z1392⟩,(R (R Z2769 u118 118) u125 125),(R Z4347 u114 114)⟩,⟨⟨Z519,Z6866,Z519,Z519⟩,⟨Z1787,Z7709,Z1787,Z1787⟩,(R (R Z3258 u125 125) u128 128),(R (R Z5030 u78 78) u114 114)⟩,⟨⟨Z811,Z6984,Z811,Z811⟩,(R u120 (R u102 Z2059 102) 120),Z3546,(R (R Z5286 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5778 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z7181,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2428,Z3858⟩,⟨⟨(R u7 Z336 7),Z6771,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1560,(R Z7448 u28 28),Z1560,Z1560⟩,(R u120 Z2859 120),(R Z4583 u124 124)⟩,⟨⟨(R Z620 u29 29),Z6896,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1893 u38 38),Z7800,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3355,(R (R Z5204 u86 86) u90 90)⟩,⟨⟨Z859,(R Z7043 u28 28),Z859,Z859⟩,(R u121 Z2123 121),Z3620,(R Z5309 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5842 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z7230,Z1235,Z1235⟩,Z2463,Z3947⟩,⟨⟨(R u71 Z368 71),Z6801,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7541,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2956 121),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z6922 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),Z3415,(R (R Z5239 u86 86) u96 96)⟩,⟨⟨Z954,Z7077,Z954,Z954⟩,Z2208,Z3665,(R (R (R Z5403 u90 90) u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5498 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),(R Z7118 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2295,Z3737⟩,⟨⟨Z268,Z6728,Z268,Z268⟩,⟨Z1369,(R Z7322 u28 28),Z1369,Z1369⟩,Z2632,(R (R Z4231 u86 86) u114 114)⟩,⟨⟨Z450,(R Z6845 u28 28),Z450,Z450⟩,⟨Z1726,Z7622,Z1726,Z1726⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4960 u78 78) u114 114)⟩,⟨⟨Z758,Z6964,Z758,Z758⟩,(R u71 Z2019 71),Z3472,(R (R Z5272 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5687 u100 100) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z7149,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2404,Z3820⟩,⟨⟨(R u71 Z322 71),Z6751,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 (R u93 Z1475 93) 94),Z7412,(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4448 u96 96) u114 114)⟩,⟨⟨Z545,Z6884,Z545,Z545⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7735 u28 28),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3317,(R (R Z5043 u78 78) u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z6996 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2083,Z3566,(R (R Z5292 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5803 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z7191,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2439,Z3862⟩,⟨⟨(R u7 Z340 7),Z6781,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1577 u29 29),Z7463,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4627 u114 114)⟩,⟨⟨(R u93 Z641 93),Z6903,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u102 Z1900 102),Z3373,(R (R Z5210 u86 86) u100 100)⟩,⟨⟨Z882,Z7048,Z882,Z882⟩,Z2136,Z3642,(R (R (R Z5346 u90 90) u96 96) u114 114)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5858 u114 114) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7249 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4098 u78 78) u114 114)⟩,⟨⟨Z387,Z6810,Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z7578 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),Z4719⟩,⟨⟨(R u7 Z716 7),Z6934,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1981 7),Z3425,(R (R Z5243 u86 86) u96 96)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z7084,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u108 Z2216 108),Z3690,(R (R Z5408 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5619 u96 96) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1064 93),Z7123,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R (R Z2318 u46 46) u61 61),Z3757⟩,⟨⟨(R u102 Z286 102),Z6735,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1376,(R Z7355 u28 28),Z1376,Z1376⟩,Z2719,(R (R Z4245 u86 86) u124 124)⟩,⟨⟨(R u76 Z470 76),Z6855,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u102 Z1756 102),Z7667,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z3211,(R (R (R Z4985 u78 78) u96 96) u114 114)⟩,⟨⟨Z774,(R Z6972 u28 28),Z774,Z774⟩,Z2030,Z3501,(R Z5277 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5697 u100 100) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z7155,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2411,Z3825⟩,⟨⟨(R u71 Z328 71),Z6756,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1484 93),Z7427,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2842,(R (R Z4489 u100 100) u114 114)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z6888,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1819,(R Z7747 u28 28),Z1819,Z1819⟩,Z3323,(R (R Z5052 u78 78) u124 124)⟩,⟨⟨(R u65 Z843 65),Z7019,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2097 57),Z3609,(R Z5297 u86 86)⟩⟩,⟨⟨⟨Z87,(R Z5817 u114 114),Z87,Z87⟩,⟨Z1182,Z7197,Z1182,Z1182⟩,Z2446,Z3868⟩,⟨⟨(R u7 Z344 7),Z6785,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1591 93),Z7474,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u57 Z2939 57),(R Z4650 u114 114)⟩,⟨⟨Z654,Z6909,Z654,Z654⟩,Z1914,Z3382,(R Z5215 u86 86)⟩,⟨⟨Z932,Z7061,Z932,Z932⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3649,(R (R Z5362 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z6714,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7262,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u108 Z2498 108),(R (R Z4114 u78 78) u124 124)⟩,⟨⟨(R u1 Z401 1),Z6817,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1689 65),(R Z7590 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3020 57),(R (R (R Z4925 u78 78) u86 86) u100 100)⟩,⟨⟨(R u7 Z723 7),Z6939,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1990 7),Z3441,(R (R Z5249 u86 86) u100 100)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z7095,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u108 Z2222 108),Z3696,(R (R Z5441 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5479 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),Z7101,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2233,Z3713⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6720,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z7275,Z1341,Z1341⟩,(R u57 Z2518 57),(R (R Z4203 u86 86) u96 96)⟩,⟨⟨(R u65 Z424 65),Z6830,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z7604,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3032 57),(R (R (R Z4931 u78 78) u86 86) u114 114)⟩,⟨⟨(R u71 Z740 71),Z6950,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1997 7),Z3452,(R (R Z5254 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5639 u96 96) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R Z7132 u28 28),Z1082,Z1082⟩,Z2336,Z3763⟩,⟨⟨(R u7 Z315 7),Z6742,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1389,Z7399,Z1389,Z1389⟩,Z2761,(R Z4286 u90 90)⟩,⟨⟨(R Z514 u12 12),Z6862,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1770,(R Z7691 u28 28),Z1770,Z1770⟩,Z3254,(R Z5021 u78 78)⟩,⟨⟨(R u76 Z791 76),Z6979,(R u76 Z791 76),(R u76 Z791 76)⟩,(R (R Z2054 u38 38) u56 56),Z3519,(R (R Z5283 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5774 u114 114) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),Z7166,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2423,Z3839⟩,⟨⟨(R u71 Z333 71),Z6763,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1553,(R Z7445 u28 28),Z1553,Z1553⟩,(R u120 Z2853 120),Z4562⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z6893,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z7760 u28 28),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3351,(R (R Z5200 u86 86) u90 90)⟩,⟨⟨(R u65 Z853 65),Z7040,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2117 121),Z3616,(R (R (R Z5305 u86 86) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5838 u114 114) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z7210,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2452,Z3915⟩,⟨⟨(R u71 Z365 71),Z6792,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1598,(R Z7512 u28 28),Z1598,Z1598⟩,(R u57 Z2947 57),(R (R Z4675 u114 114) u115 115)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6916,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u102 Z1963 102),Z3390,(R (R (R Z5235 u86 86) u96 96) u100 100)⟩,⟨⟨Z943,(R Z7072 u28 28),Z943,Z943⟩,Z2202,Z3658,(R (R Z5388 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5494 u114 114) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z7108 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u108 (R u76 Z2275 76) 108),Z3722⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6724,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1364 u28 28),Z7300,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u54 Z2567 54),(R Z4223 u86 86)⟩,⟨⟨Z436,(R Z6840 u28 28),Z436,Z436⟩,⟨Z1712,Z7613,Z1712,Z1712⟩,(R u121 Z3057 121),(R (R Z4936 u78 78) u86 86)⟩,⟨⟨(R u71 Z748 71),Z6960,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2013 71),Z3469,(R Z5269 u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5671 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u54 Z1095 54),Z7145,(R u54 Z1095 54),(R u54 Z1095 54)⟩,(R (R Z2346 u110 110) u125 125),Z3789⟩,⟨⟨(R u71 Z319 71),Z6748,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,Z7403,Z1393,Z1393⟩,(R (R Z2770 u118 118) u125 125),(R Z4348 u114 114)⟩,⟨⟨(R u76 Z522 76),Z6868,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1788,Z7715,Z1788,Z1788⟩,(R (R Z3259 u125 125) u128 128),(R Z5032 u78 78)⟩,⟨⟨(R u1 Z814 1),Z6985,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u120 (R u102 Z2070 102) 120),Z3547,(R Z5288 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5790 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z7185,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2430,Z3859⟩,⟨⟨(R u7 Z337 7),Z6772,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1562,(R Z7452 u28 28),Z1562,Z1562⟩,(R u120 Z2860 120),Z4594⟩,⟨⟨Z621,Z6898,Z621,Z621⟩,(R Z1894 u38 38),Z3357,(R (R (R Z5206 u86 86) u90 90) u124 124)⟩,⟨⟨Z864,Z7045,Z864,Z864⟩,(R u121 Z2125 121),Z3627,(R (R Z5312 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5853 u114 114) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),Z7232,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4055 u78 78) u86 86)⟩,⟨⟨(R u71 Z369 71),Z6807,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7549,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),(R Z4691 u114 114)⟩,⟨⟨(R u7 Z710 7),Z6925,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3417,(R (R Z5240 u86 86) u96 96)⟩,⟨⟨(R Z969 u115 115),Z7079,(R Z969 u115 115),(R Z969 u115 115)⟩,(R Z2210 u44 44),Z3668,(R (R Z5404 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5592 u96 96) u100 100) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u29 29),Z7120,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2310,Z3741⟩,⟨⟨(R Z269 u38 38),Z6730,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1372,Z7332,Z1372,Z1372⟩,(R Z2634 u52 52),(R (R Z4235 u86 86) u115 115)⟩,⟨⟨Z457,(R Z6847 u28 28),Z457,Z457⟩,⟨(R Z1734 u38 38),Z7624,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4962 u78 78)⟩,⟨⟨Z761,Z6965,Z761,Z761⟩,(R u71 Z2021 71),Z3475,(R Z5273 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5692 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z7151,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2406,Z3821⟩,⟨⟨(R u71 Z324 71),Z6752,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R Z7413 u28 28),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,Z2825,(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z6885,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z7741 u28 28),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,Z3318,(R (R (R Z5045 u78 78) u114 114) u124 124)⟩,⟨⟨(R u1 Z825 1),Z7002,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u57 Z2086 57),Z3570,(R (R Z5293 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5805 u114 114) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),Z7193,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2440,Z3863⟩,⟨⟨(R u7 Z341 7),Z6782,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1578,Z7468,Z1578,Z1578⟩,(R u120 Z2914 120),(R Z4642 u124 124)⟩,⟨⟨(R u93 Z644 93),Z6904,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u102 Z1902 102),Z3375,(R Z5212 u86 86)⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z7052,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3644,(R (R Z5348 u90 90) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5859 u114 114),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1276 121),(R Z7250 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2485 108),(R (R Z4099 u78 78) u114 114)⟩,⟨⟨(R u1 Z389 1),Z6811,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1666 1),Z7580,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨(R u7 Z719 7),Z6935,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1984 7),Z3427,(R (R (R Z5245 u86 86) u96 96) u124 124)⟩,⟨⟨(R u84 Z1001 84),Z7087,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 Z2217 108),Z3691,(R (R Z5413 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5626 u96 96) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1067 93),Z7127,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R (R Z2320 u46 46) u61 61),Z3758⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6737,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1378,(R Z7356 u28 28),Z1378,Z1378⟩,(R u54 Z2722 54),(R (R Z4248 u86 86) u124 124)⟩,⟨⟨(R u76 Z481 76),Z6856,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7668,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z3231,(R (R (R Z4996 u78 78) u100 100) u114 114)⟩,⟨⟨(R Z779 u12 12),Z6973,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2035,Z3503,(R Z5278 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5704 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z7157,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2412,Z3830⟩,⟨⟨(R u71 Z329 71),Z6757,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1485 93),Z7428,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2843,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z6889,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1822,(R Z7748 u28 28),Z1822,Z1822⟩,Z3326,(R Z5053 u78 78)⟩,⟨⟨(R u65 Z845 65),Z7028,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2099 57),Z3611,(R (R (R Z5298 u86 86) u114 114) u115 115)⟩⟩,⟨⟨⟨Z88,(R (R Z5823 u114 114) u115 115),Z88,Z88⟩,⟨Z1184,Z7199,Z1184,Z1184⟩,Z2448,Z3875⟩,⟨⟨(R u71 Z361 71),Z6786,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1592 93),Z7480,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u57 Z2940 57),(R Z4651 u114 114)⟩,⟨⟨Z657,Z6910,Z657,Z657⟩,Z1923,Z3384,(R (R Z5216 u86 86) u114 114)⟩,⟨⟨Z935,Z7062,Z935,Z935⟩,(R u108 Z2164 108),Z3651,(R (R Z5376 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z6715,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1296,Z7265,Z1296,Z1296⟩,(R (R Z2504 u110 110) u128 128),(R (R Z4115 u78 78) u124 124)⟩,⟨⟨(R u1 Z402 1),Z6821,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1692 65),(R Z7591 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3021 57),(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R u7 Z725 7),Z6940,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1992 7),Z3443,(R (R Z5250 u86 86) u100 100)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z7096,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u108 Z2223 108),Z3707,(R (R Z5448 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5482 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z7102,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2241,Z3715⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6721 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1355,Z7293,Z1355,Z1355⟩,(R u121 Z2550 121),(R (R Z4205 u86 86) u100 100)⟩,⟨⟨(R u65 Z427 65),Z6831,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),Z7607,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3033 57),(R (R (R Z4932 u78 78) u86 86) u115 115)⟩,⟨⟨(R u71 Z742 71),Z6953,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2007 71),Z3454,(R (R (R Z5256 u86 86) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5641 u96 96) u114 114) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z7136 u28 28),Z1088,Z1088⟩,(R (R Z2342 u110 110) u125 125),Z3776⟩,⟨⟨(R u7 Z316 7),Z6743,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,Z7400,Z1390,Z1390⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R Z515 u12 12),Z6863,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1771,(R Z7692 u28 28),Z1771,Z1771⟩,Z3256,(R (R Z5023 u78 78) u114 114)⟩,⟨⟨(R u76 Z802 76),(R Z6982 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,(R Z2055 u56 56),Z3524,(R Z5284 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5775 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),Z7173,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2426,Z3840⟩,⟨⟨Z334,Z6764,Z334,Z334⟩,⟨Z1558,(R Z7446 u28 28),Z1558,Z1558⟩,(R u120 Z2854 120),(R Z4565 u114 114)⟩,⟨⟨(R u76 Z593 76),Z6894,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7762 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3352,(R (R Z5201 u86 86) u90 90)⟩,⟨⟨(R u65 Z854 65),Z7041,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2119 121),Z3618,(R (R Z5306 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5839 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z7217 u28 28),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,Z2453,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z366 71),Z6795,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1604 u96 96),Z7517,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4676 u114 114) u115 115)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6918,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),Z3412,(R (R Z5237 u86 86) u96 96)⟩,⟨⟨(R u84 Z945 84),Z7075,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2204,Z3661,(R (R Z5391 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5495 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z7110,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u108 (R u76 Z2281 76) 108),Z3733⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6725,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1365 u28 28),Z7314,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u54 Z2579 54),(R Z4227 u86 86)⟩,⟨⟨Z440,(R Z6841 u28 28),Z440,Z440⟩,⟨Z1714,Z7615,Z1714,Z1714⟩,(R u121 Z3060 121),(R (R (R Z4946 u78 78) u90 90) u114 114)⟩,⟨⟨(R u71 Z749 71),(R Z6961 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2016 71),Z3470,(R Z5270 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5674 u100 100) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z7146,Z1129,Z1129⟩,Z2401,Z3803⟩,⟨⟨(R u71 Z320 71),Z6749,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7404,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u62 (R u54 Z2777 54) 62),(R (R Z4423 u96 96) u100 100)⟩,⟨⟨(R u76 Z525 76),Z6869,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1791,Z7718,Z1791,Z1791⟩,(R (R Z3260 u125 125) u128 128),(R (R Z5036 u78 78) u114 114)⟩,⟨⟨(R u1 Z817 1),Z6989,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u120 (R u102 Z2072 102) 120),Z3550,(R (R Z5290 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5796 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z7188,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2433,Z3860⟩,⟨⟨(R u7 Z338 7),Z6779,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1563,Z7454,Z1563,Z1563⟩,Z2866,(R Z4600 u114 114)⟩,⟨⟨(R Z625 u29 29),Z6900,(R Z625 u29 29),(R Z625 u29 29)⟩,Z1897,Z3359,(R (R Z5207 u86 86) u90 90)⟩,⟨⟨Z873,Z7046,Z873,Z873⟩,(R u121 Z2126 121),Z3633,(R (R Z5321 u90 90) u114 114)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5855 u114 114) u115 115) u124 124),Z141,Z141⟩,⟨(R u57 Z1245 57),Z7240,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4094 u78 78)⟩,⟨⟨(R u71 Z370 71),(R Z6808 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7568 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2961 121),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u7 Z713 7),Z6932,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),Z3422,(R (R (R Z5241 u86 86) u96 96) u114 114)⟩,⟨⟨(R u84 Z997 84),Z7081,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2212 u44 44),Z3670,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5597 u96 96) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,Z7121,Z1046,Z1046⟩,Z2313,Z3750⟩,⟨⟨(R Z270 u38 38),Z6731,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1373,(R Z7333 u28 28),Z1373,Z1373⟩,(R Z2635 u52 52),(R Z4237 u86 86)⟩,⟨⟨Z459,Z6848,Z459,Z459⟩,⟨(R Z1735 u38 38),(R Z7633 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4964 u78 78) u124 124)⟩,⟨⟨Z772,Z6966,Z772,Z772⟩,(R u71 Z2022 71),Z3498,(R (R Z5275 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5694 u100 100) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),Z7152,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2407,Z3823⟩,⟨⟨(R u71 Z326 71),Z6753,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 (R u93 Z1478 93) 94),Z7416,(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,Z2836,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6886,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z7743 u28 28),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3319,(R (R Z5046 u78 78) u114 114)⟩,⟨⟨(R u1 Z827 1),Z7004,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u57 Z2089 57),Z3572,(R Z5294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5806 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),Z7194,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2443,Z3864⟩,⟨⟨(R u7 Z342 7),(R Z6783 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1579 u29 29),Z7469,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4643 u124 124)⟩,⟨⟨(R Z647 u78 78),Z6905,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u102 Z1903 102),Z3376,(R Z5213 u86 86)⟩,⟨⟨Z917,Z7055,Z917,Z917⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3645,(R (R (R Z5357 u90 90) u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5871 u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u121 Z1277 121),(R Z7252 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2487 108),(R (R Z4102 u78 78) u115 115)⟩,⟨⟨(R u1 Z392 1),Z6813,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),(R Z7588 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3018,(R (R Z4922 u78 78) u86 86)⟩,⟨⟨(R u7 Z720 7),(R Z6936 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1986 7),Z3428,(R (R Z5246 u86 86) u96 96)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z7088,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u108 Z2220 108),Z3692,(R Z5414 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5632 u96 96) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u86 86),(R Z7129 u28 28),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R Z2321 u61 61),Z3759⟩,⟨⟨(R u7 Z304 7),(R Z6738 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1379,Z7378,Z1379,Z1379⟩,Z2735,(R Z4249 u86 86)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z6857,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1765,Z7673,Z1765,Z1765⟩,(R (R Z3232 u61 61) u64 64),(R (R Z5001 u78 78) u100 100)⟩,⟨⟨(R Z780 u12 12),Z6975,(R Z780 u12 12),(R Z780 u12 12)⟩,Z2048,Z3505,(R (R Z5279 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5755 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z7158,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2413,Z3833⟩,⟨⟨(R u71 Z330 71),Z6758,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1487 93),(R Z7434 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2848 u56 56),(R (R Z4491 u100 100) u114 114)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z6890,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1825,(R Z7749 u28 28),Z1825,Z1825⟩,Z3327,(R (R Z5193 u86 86) u90 90)⟩,⟨⟨(R u65 Z847 65),Z7030,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2100 57),Z3612,(R (R Z5299 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5824 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1196,Z7202,Z1196,Z1196⟩,Z2449,Z3880⟩,⟨⟨(R u71 Z362 71),Z6787,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1594 93),(R Z7491 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u57 Z2941 57),(R Z4654 u115 115)⟩,⟨⟨Z663,Z6911,Z663,Z663⟩,(R u102 Z1951 102),Z3385,(R Z5218 u86 86)⟩,⟨⟨(R Z938 u20 20),Z7065,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 Z2177 108),Z3653,(R Z5382 u90 90)⟩⟩,⟨⟨⟨Z194,Z6716,Z194,Z194⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7267,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2507,(R Z4118 u78 78)⟩,⟨⟨(R u65 Z418 65),Z6822,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),(R Z7592 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3022 57),(R (R Z4928 u78 78) u86 86)⟩,⟨⟨(R u71 Z733 71),Z6941,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u7 Z1993 7),Z3445,(R (R Z5251 u86 86) u100 100)⟩,⟨⟨(R u84 Z1007 84),(R Z7097 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u108 Z2224 108),Z3708,(R Z5467 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21971 ok21971)
