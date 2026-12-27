import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s32613 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 86322065875085) (lf 1116987274916986924) (lf 86322065875085) (lf 86322065875085)) (node (lf 17181425840) (lf 9150620974244193681436) (lf 17181425840) (lf 17181425840)) (node (lf 122059885199514) (lf 8781442887394336833544) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 15235113123) (lf 1053944576715079738) (lf 15235113123) (lf 15235113123)) (node (lf 15638077637) (lf 7822338320538517733428) (lf 15638077637) (lf 15638077637)) (node (lf 15504007331) (lf 8781541968785162420236) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 3506539) (lf 1204243) (lf 1204243)) (node (lf 26941055131661) (lf 1080990361923141643) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 9150620990736868098106) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962027) (lf 8560145016600784257046) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 18143619768341) (lf 1008889885857349643) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 9150539907251877609496) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038389123694614) (lf 936845487368699952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958563) (lf 7969786164642314584102) (lf 958563) (lf 958563)))) (node (node (node (lf 1138823) (lf 3211535) (lf 1138823) (lf 1138823)) (node (lf 4228112407) (lf 1008905281637974068) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1008900880973873196) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 5903624713299868942348) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582794) (lf 3227975) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005338427555) (lf 1117004866834595916) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829174317131) (lf 9150593965840568942644) (lf 58829174317131) (lf 58829174317131)) (node (lf 56631493189671) (lf 6125039689778361270292) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 96768634421388) (lf 6862891440528599253016) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178595533) (lf 8634040113371674230868) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211047) (lf 7305631313796454940698) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 810733704162213916) (lf 5972959257) (lf 5972959257)) (node (lf 450613) (lf 7822194192156302082076) (lf 450613) (lf 450613)) (node (lf 9076770979996205891734) (lf 6124985639985762959368) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958549) (lf 8560199068592405823526) (lf 958549) (lf 958549)))) (node (node (node (lf 9463472261) (lf 3277083) (lf 9463472261) (lf 9463472261)) (node (lf 53328528777241) (lf 112159246352438) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295801989) (lf 9150503889449974857772) (lf 14295801989) (lf 14295801989)) (node (lf 53332690051161) (lf 7674521151578461880332) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1302667) (lf 3391829) (lf 1302667) (lf 1302667)) (node (lf 401445) (lf 1117009264881107028) (lf 401445) (lf 401445)) (node (lf 44535388921869) (lf 1117004865827602486) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 8560145015501272629268) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 11745452199) (lf 7896017195049270280216) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 9150639020528540401750) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913600174) (lf 7969741125347505913888) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 972865490711117960) (lf 1035913685531148316) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576115739) (lf 1008892084880850972) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622509781) (lf 8559982879317617229832) (lf 123709622509781) (lf 123709622509781)) (node (lf 136356019618006) (lf 8781541988576371720240) (lf 136356019618006) (lf 136356019618006)))) (node (node (node (lf 1368199) (lf 3309863) (lf 1368199) (lf 1368199)) (node (lf 15100813465) (lf 128652189450294) (lf 15100813465) (lf 15100813465)) (node (lf 14430101703) (lf 837768490630168628) (lf 14430101703) (lf 14430101703)) (node (lf 9445746397716005191888) (lf 8560027917512914272268) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 3288473609) (lf 3342687) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267570048622602) (lf 1117010364661170262) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936861435992506508) (lf 1117019159478976566) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905372803303) (lf 8781370837496880168982) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 47832446984211) (lf 810731505138958360) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686289) (lf 7822257240352062128152) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217476) (lf 855760902866583564) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312605488242360368) (lf 8191102056431446442020) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 18143888236565) (lf 837764098019508268) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124061) (lf 7896161312436369653788) (lf 4094124061) (lf 4094124061)) (node (lf 16711950553) (lf 7010510420318724866056) (lf 16711950553) (lf 16711950553)) (node (lf 2097372) (lf 8560289158177139441734) (lf 2097372) (lf 2097372))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 990879889489084564) (lf 98965375074356) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 810742494550982700) (lf 1597507) (lf 1597507)) (node (lf 6510321693) (lf 8191246156226359771144) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000833945388945089052676) (lf 3506491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185315) (lf 1116994970222805003) (lf 11611185315) (lf 11611185315)) (node (lf 15637979273) (lf 7896161325630509187124) (lf 15637979273) (lf 15637979273)) (node (lf 15638225061) (lf 5682272796012252938260) (lf 15638225061) (lf 15638225061))) (node (node (lf 3422740499) (lf 3342703) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 1117019160754192486) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972619) (lf 8265096220299510841420) (lf 14966972619) (lf 14966972619)) (node (lf 130857656139946) (lf 8560181045397803286550) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 18143619768329) (lf 1035911486507892760) (lf 18143619768329) (lf 18143619768329)) (node (lf 93091568025196665124454420) (lf 9150548914451132366872) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653084887) (lf 999907976779907142) (lf 135804653084887) (lf 135804653084887)) (node (lf 811091) (lf 7305766428382346068006) (lf 811091) (lf 811091)))) (node (node (node (lf 1335435) (lf 3326223) (lf 1335435) (lf 1335435)) (node (lf 10805829783) (lf 1035926879670681652) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1116987273641377836) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 6493920523659648335884) (lf 6510338127) (lf 6510338127))) (node (node (lf 647185) (lf 3244363) (lf 647185) (lf 647185)) (node (lf 126455515504774) (lf 963886877818667092) (lf 126455515504774) (lf 126455515504774)) (node (lf 12175328513094792527882) (lf 8855491096656953032756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108203214782563847118798886) (lf 7453205263087864905748) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 9150287705672744402968) (lf 4228259887) (lf 4228259887)) (node (lf 16174948557) (lf 8634085149367948017748) (lf 16174948557) (lf 16174948557)) (node (lf 7449960527) (lf 7969759136447480545306) (lf 7449960527) (lf 7449960527))) (node (node (lf 119307280507029) (lf 837755301926486044) (lf 119307280507029) (lf 119307280507029)) (node (lf 991287) (lf 6862999529118679597084) (lf 991287) (lf 991287)) (node (lf 53332287348821) (lf 8559955857719852957704) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 8781587019075087368230) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 10000375941) (lf 10000375941)) (node (lf 10625756950164884619280) (lf 116553870131211) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931077) (lf 9150539918246993887276) (lf 13758931077) (lf 13758931077)) (node (lf 53332287299617) (lf 6272586616372495335436) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (node (lf 860197) (lf 1008923973604081750) (lf 860197) (lf 860197)) (node (lf 44535388872717) (lf 1053958868151468086) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 7674755343157132083220) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 8855247886883911794712) (lf 16040452263) (lf 16040452263)) (node (lf 1761491) (lf 9150621011627589025888) (lf 1761491) (lf 1761491)) (node (lf 62129856946281) (lf 7674638256163890004000) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10404224882845061103626) (lf 1080949681536499740) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11584834534455804051482) (lf 1116978477548355612) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272279) (lf 7969714090555602108424) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 8781623053369664536624) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 10268778629) (lf 3260715) (lf 10268778629) (lf 10268778629)) (node (lf 2885984291) (lf 136347495350279) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 1008905279020384308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445746397715736690848) (lf 8191102043237306908684) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 5436219409) (lf 3473761) (lf 5436219409) (lf 5436219409)) (node (lf 129204361732267) (lf 1053965467167572064) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 7822338323837052616762) (lf 1695823) (lf 1695823)) (node (lf 1974505) (lf 7453232285785140805654) (lf 1974505) (lf 1974505))) (node (node (lf 84023517546408279848181766) (lf 837753097467133959) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1080961229026328720) (lf 8633913979596758794264) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990910679573102740) (lf 936830094205911060) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303419363537) (lf 8560081973902582349860) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 18143888187405) (lf 963864884028997643) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8855392004271011168284) (lf 1564735) (lf 1564735)) (node (lf 9150593986187843240088) (lf 7674593206973476683784) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 210014640521278) (lf 8560262142076933308496) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 918833285130780683) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 8264952087519248678956) (lf 6644359235) (lf 6644359235)) (node (lf 1843421) (lf 8191291192222633558024) (lf 1843421) (lf 1843421))) (node (node (lf 112710479126669) (lf 3309887) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185285) (lf 963882479772155980) (lf 11611185285) (lf 11611185285)) (node (lf 15638143113) (lf 8855392017465150701620) (lf 15638143113) (lf 15638143113)) (node (lf 15571108004) (lf 6051225691885624573972) (lf 15571108004) (lf 15571108004))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 90673421238059478307602444) (lf 1117021359509012586) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845519) (lf 9150593979034708475980) (lf 16040845519) (lf 16040845519)) (node (lf 7315742797) (lf 8560262110191096102934) (lf 7315742797) (lf 7315742797))) (node (node (lf 48929945346057) (lf 1080947480969019403) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517749035156) (lf 8634112137980363456536) (lf 99517749035156) (lf 99517749035156)) (node (lf 122609976631495) (lf 1071971068376105040) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 8560145025396877279270) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 12819095707) (lf 1080962874132037643) (lf 12819095707) (lf 12819095707)) (node (lf 1614019) (lf 8486340038001930223660) (lf 1614019) (lf 1614019)) (node (lf 15101321423) (lf 7453151215494289850380) (lf 15101321423) (lf 15101321423))) (node (node (lf 647199) (lf 3457357) (lf 647199) (lf 647199)) (node (lf 2617548809) (lf 1035944469373550603) (lf 2617548809) (lf 2617548809)) (node (lf 129206375243971) (lf 1053944574500094006) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726957799) (lf 7969741118750436147220) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 7822194189957278826520) (lf 7449468971) (lf 7449468971)) (node (lf 16175079633) (lf 8855473099850629562452) (lf 16175079633) (lf 16175079633)) (node (lf 132507192090799) (lf 8191246166121964421146) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88520954912905) (lf 954848892238331932) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120606745) (lf 8486313007608072929308) (lf 8120606745) (lf 8120606745)) (node (lf 53332287348761) (lf 6493929528659879837704) (lf 53332287348761) (lf 53332287348761)) (node (lf 974935) (lf 8560289140584953397286) (lf 974935) (lf 974935)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 13221666949) (lf 13221666949)) (node (lf 10805829785) (lf 117657073008694) (lf 10805829785) (lf 10805829785)) (node (lf 12027664488512300269574) (lf 8855446056262632734764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 12986944728738332016672) (lf 7969687071156861091852) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1695919) (lf 3490135) (lf 1695919) (lf 1695919)) (node (lf 7046832137) (lf 1053959969609433174) (lf 7046832137) (lf 7046832137)) (node (lf 100344827939107644646129676) (lf 1035945568885194806) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 8781623037976501747732) (lf 1908841) (lf 1908841))) (node (node (lf 7822122132367603810436) (lf 126452897726475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7583703087) (lf 954846689523843096) (lf 7583703087) (lf 7583703087)) (node (lf 1728659) (lf 8855491124144743727206) (lf 1728659) (lf 1728659)) (node (lf 62129856913457) (lf 8560145022098342395936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 102814874558611) (lf 1116978477548142603) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 8264979100320919928860) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384921) (lf 6125057697579801018376) (lf 14564384921) (lf 14564384921)) (node (lf 136905708339416) (lf 7674737355146901635140) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 106507) (lf 3457325) (lf 106507) (lf 106507)) (node (lf 11208532131) (lf 918836583665713163) (lf 11208532131) (lf 11208532131)) (node (lf 13356277897) (lf 1116991671687888948) (lf 13356277897) (lf 13356277897)) (node (lf 6913024067) (lf 7453250294686092181516) (lf 6913024067) (lf 6913024067))) (node (node (lf 14026940557) (lf 3359079) (lf 14026940557) (lf 14026940557)) (node (lf 129205167055019) (lf 1080987065200279648) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 7896161328929044070458) (lf 7449747535) (lf 7449747535)) (node (lf 59930564976683) (lf 8781397859094644441110) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 118208171548823) (lf 918817891967762443) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 7896125281440327368728) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 747685506925772832) (lf 52232775721031) (lf 52232775721031)) (node (lf 132506789224625) (lf 6494019617145101828134) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85837127537679366701088780) (lf 1035922479140667403) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325103) (lf 8855401011470265925660) (lf 12819325103) (lf 12819325103)) (node (lf 14832722075) (lf 8781397851398063046664) (lf 14832722075) (lf 14832722075)) (node (lf 2105593) (lf 8781695128555888640080) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1138821) (lf 1138821)) (node (lf 6375612447) (lf 954862086377865268) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 837764092583657516) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 8560289124092278980616) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552966797) (lf 3195205) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691372583) (lf 1053954470104891403) (lf 3691372583) (lf 3691372583)) (node (lf 1044953874094915720) (lf 9150548929844295155764) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1892455) (lf 7305604288900155785236) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (node (lf 97318390243469) (lf 1117024657037197323) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540220432) (lf 8855491109851092566092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7315497005) (lf 6051252716781923729434) (lf 7315497005) (lf 7315497005))) (node (node (lf 48929945329673) (lf 774704900767711243) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691307031) (lf 9150666008041444212760) (lf 3691307031) (lf 3691307031)) (node (lf 135804116066455) (lf 6493884492663606050824) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630585349) (lf 3293463) (lf 4630585349) (lf 4630585349)) (node (lf 14966841503) (lf 1116991672963498036) (lf 14966841503) (lf 14966841503)) (node (lf 14295867589) (lf 8265060173910305767468) (lf 14295867589) (lf 14295867589)) (node (lf 14967038159) (lf 8559955859918876213260) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (node (lf 7046832167) (lf 1053958870366240852) (lf 7046832167) (lf 7046832167)) (node (lf 1679437) (lf 1008918473160097846) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 7969786154746709934100) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 810731499434704920) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 9150666041026793046100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 131407411994799) (lf 8191291202118238208026) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 720660063086346376) (lf 1008892084880637963) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638710399019) (lf 837755296490635292) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426865689) (lf 8559964864919107715080) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 8560199070791429079082) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 319495) (lf 3277089) (lf 319495) (lf 319495)) (node (lf 10805813393) (lf 126452897726518) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 9150620983040286703660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179345) (lf 6272613637970259607564) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2214731789) (lf 3244383) (lf 2214731789) (lf 2214731789)) (node (lf 32438613270563) (lf 1080981565829988363) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 1080987063388209206) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121098345) (lf 7674566193072293806102) (lf 8121098345) (lf 8121098345))) (node (node (lf 7822230220957885309060) (lf 774702708119928856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124826914795126800) (lf 1053925882802389016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 102762974726248130400632852) (lf 999873891919446024) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 8560262115688654241824) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550660251) (lf 94567060127788) (lf 12550660251) (lf 12550660251)) (node (lf 102816283967642) (lf 9150422815860589019164) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622493337) (lf 8560027915313891016712) (lf 123709622493337) (lf 123709622493337)) (node (lf 892989) (lf 8781560015069509140550) (lf 892989) (lf 892989)))) (node (node (node (lf 1155211) (lf 3424565) (lf 1155211) (lf 1155211)) (node (lf 11476983971) (lf 963872584167505978) (lf 11476983971) (lf 11476983971)) (node (lf 15638143175) (lf 8486340042399976734772) (lf 15638143175) (lf 15638143175)) (node (lf 1859779) (lf 7453340366678639755276) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3359083) (lf 11879587985) (lf 11879587985)) (node (lf 8633913990596238000266) (lf 1053968765702455398) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 9150548933142830039098) (lf 6375989319) (lf 6375989319)) (node (lf 13355938164705535279146) (lf 8560081966206000955414) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 963853893275631750) (lf 963853892201398296) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550840499) (lf 9150503878454858579992) (lf 12550840499) (lf 12550840499)) (node (lf 47834326425623) (lf 936839989810561062) (lf 47834326425623) (lf 47834326425623)) (node (lf 1085498367650955440) (lf 7231916401692590342182) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85837127663781805736230924) (lf 1080958476085461003) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248542897) (lf 8855446047466539712540) (lf 17248542897) (lf 17248542897)) (node (lf 122060556353738) (lf 7305703361494888349704) (lf 122060556353738) (lf 122060556353738)) (node (lf 3162371) (lf 8781695136252470034526) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 88521223348365) (lf 98959670804487) (lf 88521223348365) (lf 88521223348365)) (node (lf 17181425824) (lf 8855491083462813499420) (lf 17181425824) (lf 17181425824)) (node (lf 1810525) (lf 8560145008904202862600) (lf 1810525) (lf 1810525))) (node (node (lf 42333143932933) (lf 3391803) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351717) (lf 1080966172666970123) (lf 1351717) (lf 1351717)) (node (lf 14027366537) (lf 8265060178308352278580) (lf 14027366537) (lf 14027366537)) (node (lf 15772442819) (lf 8191291194421656813580) (lf 15772442819) (lf 15772442819))) (node (node (lf 1543675923) (lf 3539307) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 1080990363735162982) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 8855491099955487916090) (lf 14966989007) (lf 14966989007)) (node (lf 131407411765419) (lf 8781505945485701529622) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 13745439023113) (lf 1008889888743620632) (lf 13745439023113) (lf 13745439023113)) (node (lf 837768498751226002) (lf 8265105198911463276568) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110882003) (lf 999895882152001584) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 8191147093527231856678) (lf 958515) (lf 958515)))) (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 1008905281906409524) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1035922479140749356) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 6051198665889813790732) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980775231620) (lf 3260743) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95668720124038) (lf 1117004865827602443) (lf 95668720124038) (lf 95668720124038)) (node (lf 12175202411205714526218) (lf 8634112153373526245428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808136231) (lf 6272613642368306118676) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46731190509587) (lf 3408249) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 7822122132363240767512) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 8855401042256591503444) (lf 15101206735) (lf 15101206735)) (node (lf 7584211023) (lf 7453205266386399789082) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893705) (lf 85770967105564) (lf 5972893705) (lf 5972893705)) (node (lf 3691421721) (lf 8486276978811053899804) (lf 3691421721) (lf 3691421721)) (node (lf 9076798002144061472918) (lf 6493920521460625080328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958517) (lf 8781559997477323096102) (lf 958517) (lf 958517)))) (node (node (node (lf 10000343173) (lf 3293467) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777233) (lf 112155286749195) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613957) (lf 8265096202707324796972) (lf 1613957) (lf 1613957)) (node (lf 53332690018385) (lf 8559964867118130970636) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433739) (lf 3424597) (lf 1433739) (lf 1433739)) (node (lf 3288637449) (lf 1117009263874179083) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 963886874261880886) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 7453367392674450538516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226795) (lf 8264952076524132401176) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 9150666042126304673878) (lf 1745107) (lf 1745107)) (node (lf 1080995317645164718) (lf 8191102054232423186464) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 1053928083772227612) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1035913683047727132) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 6125039683181291503624) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 7969930285327948841008) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 3408169) (lf 1630343) (lf 1630343)) (node (lf 8264866511433774596240) (lf 131950455947318) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15503843527) (lf 918833285130797108) (lf 15503843527) (lf 15503843527)) (node (lf 8302034753247350751392) (lf 6494001588452941152268) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5435957257) (lf 3375457) (lf 5435957257) (lf 5435957257)) (node (lf 90068884532267569981440010) (lf 1035951068658057312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769868) (lf 1080992560946430006) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175145191) (lf 8560027923010472411158) (lf 16175145191) (lf 16175145191))) (node (node (lf 84022336846697872777953286) (lf 83571943850008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686381) (lf 7896044216647034552344) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573217428) (lf 936825696159399948) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312604388730732592) (lf 8560036937906308562980) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 18143888236557) (lf 918828887084204043) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094074925) (lf 8265096193911231774748) (lf 4094074925) (lf 4094074925)) (node (lf 15101272217) (lf 7231871349203642138632) (lf 15101272217) (lf 15101272217)) (node (lf 7449862207) (lf 8781650087062056714310) (lf 7449862207) (lf 7449862207))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 990879889489084556) (lf 837768490630152203) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 6862999537914772619308) (lf 4765294659) (lf 4765294659)) (node (lf 6241820749) (lf 8560181037701221892104) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056227) (lf 1116994971498381370) (lf 12148056227) (lf 12148056227)) (node (lf 15638143185) (lf 8265096207105371308084) (lf 15638143185) (lf 15638143185)) (node (lf 15235326117) (lf 5903633724897170210836) (lf 15235326117) (lf 15235326117))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421184014633310388236) (lf 1080992562489983082) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040714443) (lf 8486457149184428113996) (lf 16040714443) (lf 16040714443)) (node (lf 130857655943338) (lf 7674755344256643710998) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 2214797335) (lf 1053925882802143243) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 8486511163792654336024) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 936859781019861066) (lf 122610110881943) (lf 122610110881943)) (node (lf 811059) (lf 7453340380972290916390) (lf 811059) (lf 811059)))) (node (node (node (lf 1597579) (lf 3424531) (lf 1597579) (lf 1597579)) (node (lf 12819112095) (lf 1053941277911760948) (lf 12819112095) (lf 12819112095)) (node (lf 1459208065340948484) (lf 7822257251347178405932) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 6510338079) (lf 7010429357724455305228) (lf 6510338079) (lf 6510338079))) (node (node (lf 253963) (lf 3342667) (lf 253963) (lf 253963)) (node (lf 1035923583015338118) (lf 1008922873824018516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893214411) (lf 9150639001836842729524) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118569510) (lf 7969714097152671875092) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 6641602569237720039448) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 8855446078252865290324) (lf 14027432081) (lf 14027432081)) (node (lf 110620845065368920025317422) (lf 8560081968405024210970) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88520954929289) (lf 918820090991050763) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120623129) (lf 7527082315773431414812) (lf 8120623129) (lf 8120623129)) (node (lf 66526426882133) (lf 8781316786604770230280) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 8191327237512327004198) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 11074117765) (lf 11074117765)) (node (lf 10625756950164750401552) (lf 116557561364534) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14295801989) (lf 8265105209906579554348) (lf 14295801989) (lf 14295801989)) (node (lf 12986944728738600517712) (lf 7010456379322219577356) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1695879) (lf 3359063) (lf 1695879) (lf 1695879)) (node (lf 7046733833) (lf 1035945571099918422) (lf 7046733833) (lf 7046733833)) (node (lf 59928820162573) (lf 1080980466318344246) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076843046387410583718) (lf 8560199058696801173524) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 9150395792063801491480) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 8855491120846208843872) (lf 14430134467) (lf 14430134467)) (node (lf 62129856946257) (lf 7969786161343779700768) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421711769747) (lf 1080949679992307723) (lf 87421711769747) (lf 87421711769747)) (node (lf 11584825526706189451290) (lf 7527109337371195686940) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136904298930391) (lf 8191075019440519381000) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 8560289146082511536176) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 10268844169) (lf 3309867) (lf 10268844169) (lf 10268844169)) (node (lf 2886000675) (lf 136348502523958) (lf 2886000675) (lf 2886000675)) (node (lf 14027382981) (lf 1035926877187260468) (lf 14027382981) (lf 14027382981)) (node (lf 9445746396616225063072) (lf 8560036924712169029644) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 1053965465221333003) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 7896125300132025040954) (lf 5436465227) (lf 5436465227)) (node (lf 2040041) (lf 7969741119849947774998) (lf 2040041) (lf 2040041))) (node (node (lf 84023517546408279781031942) (lf 837753102634795032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 8855274908481676066840) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 936831193717538838) (lf 1761367) (lf 1761367)) (node (lf 141303419363505) (lf 8781442902787499622436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 33537319477261) (lf 963864887586111532) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228341815) (lf 9150539909450900865052) (lf 4228341815) (lf 4228341815)) (node (lf 14967087307) (lf 7969741112153366380552) (lf 14967087307) (lf 14967087307)) (node (lf 210014103650366) (lf 8781623070961850581072) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 918833289358835764) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 8486313016404165951532) (lf 5570650179) (lf 5570650179)) (node (lf 1810645) (lf 8560226073697495678984) (lf 1810645) (lf 1810645))) (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056197) (lf 1008918476045942860) (lf 12148056197) (lf 12148056197)) (node (lf 1044953874766020804) (lf 9150539922645040398388) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 127558517031076) (lf 6125012668180596998164) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 1117021358502264843) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8634112166567665778764) (lf 1712209) (lf 1712209)) (node (lf 7315742765) (lf 8560289131788860375062) (lf 7315742765) (lf 7315742765))) (node (node (lf 5972893719) (lf 1116976279532273688) (lf 5972893719) (lf 5972893719)) (node (lf 12148048020) (lf 8855473066865280729112) (lf 12148048020) (lf 12148048020)) (node (lf 122609976631447) (lf 1071978764957499486) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 8781505954281794551846) (lf 2023635) (lf 2023635)))) (node (node (node (lf 7158066364012550996100) (lf 3211543) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14966579355) (lf 1080962875944468532) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 9150422824656682041388) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321375) (lf 7674512144379207122956) (lf 15101321375) (lf 15101321375))) (node (node (lf 647215) (lf 3490125) (lf 647215) (lf 647215)) (node (lf 7046750245) (lf 1035944471856726100) (lf 7046750245) (lf 7046750245)) (node (lf 15772262603) (lf 1116994970222805046) (lf 15772262603) (lf 15772262603)) (node (lf 131407277777095) (lf 8560036929110215540756) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 7895981166252251250712) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 9150621005030519259220) (lf 15101206673) (lf 15101206673)) (node (lf 132507192058063) (lf 7674755346455666966554) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119307817394325) (lf 963856091224653852) (lf 119307817394325) (lf 119307817394325)) (node (lf 991257) (lf 8633886960198017777692) (lf 991257) (lf 991257)) (node (lf 66526426882073) (lf 7674521149379438624776) (lf 66526426882073) (lf 66526426882073)) (node (lf 974903) (lf 8781650069469870669862) (lf 974903) (lf 974903)))) (node (node (node (lf 13221798021) (lf 3178785) (lf 13221798021) (lf 13221798021)) (node (lf 15100813471) (lf 123154362794038) (lf 15100813471) (lf 15100813471)) (node (lf 12027736546106338197510) (lf 9150593961442522431532) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944727638820388896) (lf 8781343810401557757964) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7600842271574581133446) (lf 3277145) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 860169) (lf 1053959967663112203) (lf 860169) (lf 860169)) (node (lf 100344827939109294114897932) (lf 1080981565829988406) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642343) (lf 8781650059574266019860) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230220957885309074) (lf 702645113813434392) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7583703085) (lf 963853888912801816) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369477) (lf 9150639029324633423974) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856716849) (lf 8560181050895361425440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537361555) (lf 1116978478823964700) (lf 10537361555) (lf 10537361555)) (node (lf 104466155454634) (lf 8486340029205837201436) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043033) (lf 6493992579054663139336) (lf 136903762043033) (lf 136903762043033)) (node (lf 140754200363224) (lf 8781695121958818873412) (lf 140754200363224) (lf 140754200363224)))) (node (node (node (lf 221195) (lf 3506477) (lf 221195) (lf 221195)) (node (lf 11476967587) (lf 954865381221548043) (lf 11476967587) (lf 11476967587)) (node (lf 14564335815) (lf 7822257255745224917044) (lf 14564335815) (lf 14564335815)) (node (lf 6913024035) (lf 7969759128750899150860) (lf 6913024035) (lf 6913024035))) (node (node (lf 10805715081) (lf 3408231) (lf 10805715081) (lf 10805715081)) (node (lf 129205167022243) (lf 1117015861950873696) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 8265096210403906191418) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 7010528442413815775254) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 118208171532435) (lf 954846692946640920) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691405347) (lf 8265060162915189489688) (lf 3691405347) (lf 3691405347)) (node (lf 52232775720983) (lf 792721503199559712) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419117745) (lf 7010528451209908797478) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85837127663781805736280084) (lf 1035922481624170540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325087) (lf 9150548916650155622428) (lf 12819325087) (lf 12819325087)) (node (lf 14967005339) (lf 8560054936911655288840) (lf 14967005339) (lf 14967005339)) (node (lf 17248952545) (lf 8560289168072744091736) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1204357) (lf 1204357)) (node (lf 2080595991) (lf 963869285364187188) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 918828887084285996) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 8781695088973470040072) (lf 15101305037) (lf 15101305037))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6912598055) (lf 1053954472319729740) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874766020744) (lf 8486511179185817124916) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 61029942616135) (lf 7453178241490100633620) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013756563) (lf 3424627) (lf 12013756563) (lf 12013756563)) (node (lf 96768634470564) (lf 1117024658312331376) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396716473473078771728) (lf 9150639015030982262860) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1957999) (lf 6125039693076896153626) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 774704907143184412) (lf 5972893717) (lf 5972893717)) (node (lf 30239992635415) (lf 6641602571436743295004) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 8559919828922833928200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1409392645) (lf 3326231) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 102263641554998) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1679557) (lf 8486421102795223040044) (lf 1679557) (lf 1679557)) (node (lf 14967038111) (lf 8781316788803793485836) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302673) (lf 3260753) (lf 1302673) (lf 1302673)) (node (lf 319497) (lf 1080980467862077524) (lf 319497) (lf 319497)) (node (lf 44535388921925) (lf 1035940071326974006) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 8560081965106489327636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 86321931657349) (lf 3506557) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702695) (lf 6862999526919656341528) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796814) (lf 8560262112390119358490) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 972865490711134356) (lf 1008892087766876188) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 33539064487979) (lf 918820090991263772) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769369) (lf 8781325793804024987656) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 8560262121186212380714) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 581639) (lf 3211559) (lf 581639) (lf 581639)) (node (lf 15100813469) (lf 126450682740747) (lf 15100813469) (lf 15100813469)) (node (lf 13893165251) (lf 8855491092258906521644) (lf 13893165251) (lf 13893165251)) (node (lf 123710025179297) (lf 7010483400919983849484) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3288473613) (lf 3277151) (lf 3288473613) (lf 3288473613)) (node (lf 58827831877675) (lf 1080981567642140758) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 1117015860944044086) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145191) (lf 7969714098252183502870) (lf 16175145191) (lf 16175145191))) (node (node (lf 1237015) (lf 810731499300257799) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 1080947480969265176) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 666609718516678668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510992464) (lf 8781695102167609573408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627475) (lf 94561624227851) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 7822338307344378200092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 8781388844198808289288) (lf 16711885013) (lf 16711885013)) (node (lf 761917) (lf 8191291226307494019142) (lf 761917) (lf 761917)))) (node (node (node (lf 1269899) (lf 3506485) (lf 1269899) (lf 1269899)) (node (lf 12013854883) (lf 1035930175722176523) (lf 12013854883) (lf 12013854883)) (node (lf 14564253833) (lf 8633913994989921583156) (lf 14564253833) (lf 14564253833)) (node (lf 1859747) (lf 8560145011103226118156) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 3391851) (lf 14027071633) (lf 14027071633)) (node (lf 8633913991695749628042) (lf 1053968763756265483) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 8486511182484352008250) (lf 7449731143) (lf 7449731143)) (node (lf 13355929156955920744490) (lf 7453340372176197894166) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 963857191877664902) (lf 963853888912556043) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170915) (lf 7896161310237346398232) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 999890384593862694) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153054011731607728) (lf 7305703377987562766374) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 88521223397525) (lf 1116987273641295879) (lf 88521223397525) (lf 88521223397525)) (node (lf 17248542881) (lf 9150593952646429409308) (lf 17248542881) (lf 17248542881)) (node (lf 122060556353690) (lf 7969786148149640167432) (lf 122060556353690) (lf 122060556353690)) (lf 3195139))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 121506840682645) (lf 98965106638900) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750240481440) (lf 9150638988642703196188) (lf 140750240481440) (lf 140750240481440)) (node (lf 6510321749) (lf 7674737322161552801800) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217805837) (lf 3440955) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557138469) (lf 1080966174479351866) (lf 3557138469) (lf 3557138469)) (node (lf 15638143173) (lf 8633995059783214399540) (lf 15638143173) (lf 15638143173)) (node (lf 15772442787) (lf 8560262104693537964044) (lf 15772442787) (lf 15772442787))) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 1117019160485757030) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 9150639005135377612858) (lf 16040730831) (lf 16040730831)) (node (lf 129207851638955) (lf 7674737329858134196246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1677910037) (lf 1035911486239457304) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 8486466127796380549144) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 936853183950094398) (lf 119311441748167) (lf 119311441748167)) (node (lf 974947) (lf 8560081975002093977638) (lf 974947) (lf 974947)))) (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 1035926879402246196) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1053936877918666796) (lf 15235375299) (lf 15235375299)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911))) (node (node (lf 139275) (lf 3342663) (lf 139275) (lf 139275)) (node (lf 1035923583015338118) (lf 1117004867103031372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 8855473082258443518004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 65427854647335) (lf 7010483405318030360596) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 7895909108658213191704) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 9150548947436481200212) (lf 16174948559) (lf 16174948559)) (node (lf 7584210991) (lf 8191102050933888303130) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520954929301) (lf 85771235541020) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120623157) (lf 9150359765465805717532) (lf 8120623157) (lf 8120623157)) (node (lf 9076798001593970114710) (lf 7674512142180183867400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8191291208715307974694) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3326235) (lf 11074084997) (lf 11074084997)) (node (lf 10625473221738958618640) (lf 112159514787894) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14295867589) (lf 8634031084182186917932) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018337) (lf 6051225687487578062860) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695883) (lf 3473749) (lf 1695883) (lf 1695883)) (node (lf 7046832165) (lf 1117009265149542484) (lf 7046832165) (lf 7046832165)) (node (lf 59928551710733) (lf 1008922871206674486) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266394310) (lf 7674728321559367811092) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 8486313005409049673752) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 8634112177562782056544) (lf 14295916739) (lf 14295916739)) (node (lf 1076488969238724782) (lf 8560036935707285307424) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85231410240267290920763402) (lf 1053928081825431563) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 1053928081825644572) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043093) (lf 6493974564656153624584) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121032793) (lf 8560226095687728234544) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1122313) (lf 3424553) (lf 1122313) (lf 1122313)) (node (lf 1335331) (lf 131948911968267) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 954862082686631988) (lf 15503909063) (lf 15503909063)) (node (lf 9445746397716005191840) (lf 7010510422517748121612) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 3288604689) (lf 3408225) (lf 3288604689) (lf 3288604689)) (node (lf 96218878664867) (lf 1035951066443415563) (lf 96218878664867) (lf 96218878664867)) (node (lf 990904631520952460) (lf 1117021358502264886) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712016103) (lf 6494001593950499291158) (lf 16712016103) (lf 16712016103))) (node (node (lf 84023517438318590189256710) (lf 83566507786251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 8264979098121896673304) (lf 132503030833297) (lf 132503030833297)) (node (lf 972894631594852500) (lf 999876090942701580) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363561) (lf 8781397866791225835556) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 33537319477275) (lf 954857684640038923) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094074909) (lf 8486457122796149047324) (lf 4094074909) (lf 4094074909)) (node (lf 136904298930329) (lf 7305658325498614562824) (lf 136904298930329) (lf 136904298930329)) (node (lf 210014640652382) (lf 8781695123058330501190) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 990878240020267148) (lf 837768496066019380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 7527082324569524437036) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 8781541966586139164680) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3244351) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517413499013) (lf 954875276826345483) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335753) (lf 8486457135990288580660) (lf 14564335753) (lf 14564335753)) (node (lf 15637979301) (lf 7674521155976508391444) (lf 15637979301) (lf 15637979301))) (node (node (lf 10134659219) (lf 3408241) (lf 10134659219) (lf 10134659219)) (node (lf 90673421238059478307651596) (lf 1080992560946429963) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972615) (lf 8634031101774372962380) (lf 14966972615) (lf 14966972615)) (node (lf 129207784521898) (lf 8191291199919214952470) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 48930482233367) (lf 1053925885017407512) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148162724) (lf 8855446045267516456984) (lf 12148162724) (lf 12148162724)) (node (lf 119311441649815) (lf 999910175803162698) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 7969849215037097885734) (lf 679987) (lf 679987)))) (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 14966595743) (lf 1053941278180196404) (lf 14966595743) (lf 14966595743)) (node (lf 13758931139) (lf 7896044227642150830124) (lf 13758931139) (lf 13758931139)) (node (lf 12913153249393488019486) (lf 7231790286609372577804) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385035) (lf 3375437) (lf 385035) (lf 385035)) (node (lf 3288653861) (lf 1008922874092453972) (lf 3288653861) (lf 3288653861)) (node (lf 129206509478091) (lf 9150666023434607001652) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407277777123) (lf 8781370836397368541204) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 774702702415675416) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 9150593983432754987092) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090855) (lf 7453340374375221149722) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 119307817394327) (lf 918820095219302428) (lf 119307817394327) (lf 119307817394327)) (node (lf 434201) (lf 7822230220953321111580) (lf 434201) (lf 434201)) (node (lf 48934106603545) (lf 5903633718300100444168) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147447) (lf 8560262118987189125158) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 13221601413) (lf 13221601413)) (node (lf 88521357631641) (lf 117656804573238) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 9150548925446248644652) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 7305604284502109274124) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (node (lf 401417) (lf 1035945568885194763) (lf 401417) (lf 401417)) (node (lf 100344827939109294114947140) (lf 1117009263874179126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266164902) (lf 8191327227616722354196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283269) (lf 9328574471) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715651750) (lf 837753097467379736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 9150639026026098540640) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 8560081971703559094304) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008792731) (lf 1080949681804935196) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834533905444192282) (lf 7822257242551085383708) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509721) (lf 8560009900915381501960) (lf 123709622509721) (lf 123709622509721)) (node (lf 140754200477928) (lf 8781695110963702595632) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 684626317392527492) (lf 3375405) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3422871587) (lf 136347495350283) (lf 3422871587) (lf 3422871587)) (node (lf 14564253893) (lf 1053941275965177908) (lf 14564253893) (lf 14564253893)) (node (lf 1859683) (lf 8781397853597086302220) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 129204227498147) (lf 1080987064931844192) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8265060181606887161914) (lf 5436465223) (lf 5436465223)) (node (lf 16712081641) (lf 8191102048734865047574) (lf 16712081641) (lf 16712081641))) (node (node (lf 87421443301523) (lf 837753097467133963) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 9150422813661565763608) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721043) (lf 855768599447978010) (lf 52232775721043) (lf 52232775721043)) (node (lf 132507191877809) (lf 8560145024297365651492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 51129505521677) (lf 1008900880973791243) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341791) (lf 8265105201110486532124) (lf 4228341791) (lf 4228341791)) (node (lf 14967087259) (lf 8191102041038283653128) (lf 14967087259) (lf 14967087259)) (node (lf 17249018097) (lf 8560289163674697580624) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 954862086109429812) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8633886968994110799916) (lf 13356277955) (lf 13356277955)) (node (lf 1810637) (lf 8191327221019652587528) (lf 1810637) (lf 1810637))) (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (node (lf 810742502000967812) (lf 1035940071326973963) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 972891882010476680) (lf 8265105214304626065460) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15168209060) (lf 6272586620770541846548) (lf 15168209060) (lf 15168209060))) (node (node (lf 10403111059) (lf 3506545) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 1117021359777448042) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 8855473095452583051340) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 8781650060673777647638) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797333) (lf 1116976278524854283) (lf 2214797333) (lf 2214797333)) (node (lf 4228309031) (lf 9150620972045170425880) (lf 4228309031) (lf 4228309031)) (node (lf 122609976533143) (lf 5460866824533992112136) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 8560172046994641551398) (lf 2023603) (lf 2023603)))) (node (node (node (lf 872488965) (lf 3227927) (lf 872488965) (lf 872488965)) (node (lf 12819095703) (lf 1116991672695062580) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 7822338316140471222316) (lf 13758931139) (lf 13758931139)) (node (lf 123710025162959) (lf 7969660049559096819724) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 81605370723245044590002182) (lf 3178833) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 401447) (lf 1053958870097805396) (lf 401447) (lf 401447)) (node (lf 15772246211) (lf 954875276826345526) (lf 15772246211) (lf 15772246211)) (node (lf 131407277777063) (lf 8781397857995132813332) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 8264916047727113371672) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 8855491114249139077204) (lf 16174948497) (lf 16174948497)) (node (lf 132507192058031) (lf 7969903251635556663322) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280490633) (lf 963856091493089308) (lf 119307280490633) (lf 119307280490633)) (node (lf 1405189058061565976) (lf 8855247889082935050268) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 66526963769429) (lf 7969669054559328321544) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 8781695105466144456742) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 88521223381137) (lf 123151745204235) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504384708614) (lf 8634112148975479734316) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025212113) (lf 6051252709085342334988) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187857) (lf 3342681) (lf 1187857) (lf 1187857)) (node (lf 10920940892388130586632) (lf 1053959969877868630) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 114912724082885) (lf 1117010363385823286) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161895) (lf 8781695095570539806740) (lf 7584161895) (lf 7584161895))) (node (node (lf 7822230218758660702340) (lf 702645106632753163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695672337) (lf 1008889885857595416) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 9150666050922397696102) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695761) (lf 8560226086891635212320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550643867) (lf 810742494416699403) (lf 12550643867) (lf 12550643867)) (node (lf 104466155454618) (lf 8633913981795782049820) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272277) (lf 7674584199774221926408) (lf 15101272277) (lf 15101272277)) (node (lf 958525) (lf 7674755370644922777670) (lf 958525) (lf 958525)))) (node (node (node (lf 352267) (lf 3522861) (lf 352267) (lf 352267)) (node (lf 12013838499) (lf 954865384912748602) (lf 12013838499) (lf 12013838499)) (node (lf 15638077639) (lf 7896044232040197341236) (lf 15638077639) (lf 15638077639)) (node (lf 1892579) (lf 8560054939110678544396) (lf 1892579) (lf 1892579))) (node (node (lf 11879456905) (lf 3424615) (lf 11879456905) (lf 11879456905)) (node (lf 6862972516324592599178) (lf 1117015860944044043) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8855392020763685584954) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475786) (lf 7674611229068567592982) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 711652314142883974) (lf 954846689523597323) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840803) (lf 8486421091800106762264) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 936836691275677728) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731804368) (lf 8560054953404329705510) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663781805736280076) (lf 1053936877918584843) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015844126878) (lf 8486511165991677591580) (lf 105015844126878) (lf 105015844126878)) (node (lf 14966939803) (lf 7010555456314998652936) (lf 14966939803) (lf 14966939803)) (node (lf 2105585) (lf 8781650096957661364312) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 4228112411) (lf 963869282075574283) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 954857684640120876) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989))) (node (node (lf 7526974222789667537028) (lf 3162439) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6912663591) (lf 1080976068271767563) (lf 6912663591) (lf 6912663591)) (node (lf 1044953874766004360) (lf 8634085131775761973300) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61029942616103) (lf 8781343814799604269076) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161240211) (lf 3473779) (lf 14161240211) (lf 14161240211)) (node (lf 96768634470540) (lf 6346382606463792283672) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716473473078755344) (lf 9150666036628746534988) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929895) (lf 6272613645666841002010) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214797321) (lf 810733703893778460) (lf 2214797321) (lf 2214797321)) (node (lf 34638307581975) (lf 774704901438930972) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 5534689829625983565832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135255098540210) (lf 8560181054193896308774) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 4630683653) (lf 3195163) (lf 4630683653) (lf 4630683653)) (node (lf 1318945) (lf 102258474139659) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 8633995055385167888428) (lf 13758931077) (lf 13758931077)) (node (lf 1008928926440472734) (lf 6124994649384040972300) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1433745) (lf 3342673) (lf 1433745) (lf 1433745)) (node (lf 860199) (lf 1080980466318344203) (lf 860199) (lf 860199)) (node (lf 51132727140427) (lf 1053954470104891446) (lf 51132727140427) (lf 51132727140427)) (node (lf 127008828350631) (lf 7453340371076686266388) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 7527082313574408159256) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 8781623041275036631066) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 972861642219094152) (lf 1035913685262712860) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064422427) (lf 954848888547098652) (lf 33539064422427) (lf 33539064422427)) (node (lf 12691792317210438565912) (lf 7010456377123196321800) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712130775) (lf 8560145030894435418160) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1122439) (lf 3227943) (lf 1122439) (lf 1122439)) (node (lf 10805780625) (lf 126453166161974) (lf 10805780625) (lf 10805780625)) (node (lf 14430036163) (lf 9150638997438796218412) (lf 14430036163) (lf 14430036163)) (node (lf 123710025113761) (lf 7305631306099873546252) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5435957261) (lf 3293535) (lf 5435957261) (lf 5435957261)) (node (lf 90067113590792198824411146) (lf 1117010364392734806) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301325) (lf 1053968763756265526) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016103) (lf 8191075027137100775446) (lf 16712016103) (lf 16712016103))) (node (node (lf 47832447000599) (lf 810731504870522904) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 1116976278525100056) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 720652914045222924) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488510992432) (lf 6494001601647080685604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6862900449933387776138) (lf 94567328563244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094124085) (lf 8265060165114212745244) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 6272640657369000624136) (lf 14564368537) (lf 14564368537)) (node (lf 1711431637323710524) (lf 8560226107782356140102) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1400971) (lf 3424567) (lf 1400971) (lf 1400971)) (node (lf 15235080355) (lf 1035930178205564986) (lf 15235080355) (lf 15235080355)) (node (lf 15637995657) (lf 8855274923874838855732) (lf 15637995657) (lf 15637995657)) (node (lf 15772475619) (lf 7674737324360576057356) (lf 15772475619) (lf 15772475619))) (node (node (lf 14027202705) (lf 3441003) (lf 14027202705) (lf 14027202705)) (node (lf 1417261) (lf 1053968765970890854) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8634085135074296856634) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164155175485482) (lf 7969849206241004863510) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 963857191810515078) (lf 963853892469833752) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170899) (lf 8265096191712208519192) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1044926380867649574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011328954544) (lf 7453277330577507614758) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 88521223397517) (lf 1116987274648551468) (lf 88521223397517) (lf 88521223397517)) (node (lf 17248428193) (lf 8634112140179386712092) (lf 17248428193) (lf 17248428193)) (node (lf 122060556288154) (lf 8191147077034557440008) (lf 122060556288154) (lf 122060556288154)) (lf 3227907))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 720662262378037388) (lf 98959670804491) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17181311136) (lf 9150666010240467468316) (lf 17181311136) (lf 17181311136)) (node (lf 6510321741) (lf 7969885227341442498568) (lf 6510321741) (lf 6510321741))) (node (node (lf 80999653353768227677749252) (lf 3473723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517413499043) (lf 1116994971229945914) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564237449) (lf 9150503893848021368884) (lf 14564237449) (lf 14564237449)) (node (lf 15638225093) (lf 8781695091172493295628) (lf 15638225093) (lf 15638225093))) (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (node (lf 90671650296583557193433100) (lf 1117019159478976523) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198023) (lf 9150666026733141884986) (lf 13893198023) (lf 13893198023)) (node (lf 130857656139978) (lf 8191246163922941165590) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 48929945346069) (lf 1035911484024225803) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074901) (lf 8634040080386325397528) (lf 4094074901) (lf 4094074901)) (node (lf 122610110881991) (lf 936857581996605510) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 8781442903887011250214) (lf 974931) (lf 974931)))) (node (node (node (lf 1204363) (lf 3293455) (lf 1204363) (lf 1204363)) (node (lf 10805829787) (lf 1035926877187244043) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1080958476085542956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338135) (lf 6272559594774731063308) (lf 6510338135) (lf 6510338135))) (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (node (lf 126455045701766) (lf 963886877550231636) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175328513094859710474) (lf 9150620987438333214772) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 108203214782563847118798918) (lf 7305631310497920057364) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 8264843990133075312664) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 8486511196778003169364) (lf 15101206733) (lf 15101206733)) (node (lf 7449960551) (lf 8560036932408750424090) (lf 7449960551) (lf 7449960551))) (node (node (lf 84122774184073) (lf 837755296490422283) (lf 84122774184073) (lf 84122774184073)) (node (lf 450585) (lf 810733698457960476) (lf 450585) (lf 450585)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 8560226090190170095654) (lf 991351) (lf 991351)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 13221568645) (lf 13221568645)) (node (lf 87046200935750735069642768) (lf 116557292929078) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 8855392013067104190508) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332689952801) (lf 6125012663782550487052) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (node (lf 303113) (lf 1008923973335646294) (lf 303113) (lf 303113)) (node (lf 59928820162629) (lf 1035944469373550646) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266394278) (lf 7969885233938512265236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 8633886957998994522136) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 8855473106447699329120) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 8781397864592202580000) (lf 1974385) (lf 1974385))) (node (node (lf 10404098780955983101962) (lf 1053928084040663068) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11584834534455804051498) (lf 1080949679992520732) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764505) (lf 7674566185375712411656) (lf 119311441764505) (lf 119311441764505)) (node (lf 13872496543863466164312) (lf 8560262124484747264048) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 9739988966106397196292) (lf 3195179) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2617548835) (lf 131950724382774) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 963869282075590708) (lf 127008023044291) (lf 127008023044291)) (node (lf 9445746397716005126304) (lf 7969741114352389636108) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5436088337) (lf 3440993) (lf 5436088337) (lf 5436088337)) (node (lf 102816082665643) (lf 1035951068926492768) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989720716) (lf 1117024657037197366) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712081641) (lf 7010510428015306260502) (lf 16712081641) (lf 16712081641))) (node (node (lf 84023517546404981246148614) (lf 83572212285464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16174686353) (lf 8486340027006813945880) (lf 16174686353) (lf 16174686353)) (node (lf 990909030104334484) (lf 855765300913094676) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192074417) (lf 8560054952304818077732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944730714125) (lf 954857688331354156) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 8634031075386093895708) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 7453232278088559411208) (lf 16711884953) (lf 16711884953)) (node (lf 210014640652350) (lf 8781695125257353756746) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 990879889489035404) (lf 918833289090400308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 7822230229749414133804) (lf 5033746499) (lf 5033746499)) (node (lf 6241755165) (lf 8560199052099731406856) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293082253) (lf 3277119) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148121765) (lf 954875280517398604) (lf 12148121765) (lf 12148121765)) (node (lf 15638077577) (lf 8634031088580233429044) (lf 15638077577) (lf 15638077577)) (node (lf 15571108036) (lf 7969669061156398088212) (lf 15571108036) (lf 15571108036))) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238057828838834188) (lf 1080992562758418538) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 9150539935839179931724) (lf 16040714439) (lf 16040714439)) (node (lf 7584194667) (lf 8191327228716233981974) (lf 7584194667) (lf 7584194667))) (node (node (lf 1677910025) (lf 1080947482513244184) (lf 1677910025) (lf 1677910025)) (node (lf 12148162708) (lf 9150593950447406153752) (lf 12148162708) (lf 12148162708)) (node (lf 135804250415255) (lf 999913474338046032) (lf 135804250415255) (lf 135804250415255)) (node (lf 13651122103079349665842) (lf 8191210143922015158310) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 10671579287) (lf 1080962875676033076) (lf 10671579287) (lf 10671579287)) (node (lf 14295802051) (lf 8264979109117012951084) (lf 14295802051) (lf 14295802051)) (node (lf 15101321431) (lf 7305577262904345001996) (lf 15101321431) (lf 15101321431))) (node (node (lf 385031) (lf 3391821) (lf 385031) (lf 385031)) (node (lf 319525) (lf 1035944471588290644) (lf 319525) (lf 319525)) (node (lf 13758980291) (lf 1008908577555300406) (lf 13758980291) (lf 13758980291)) (node (lf 128108608643271) (lf 6494001592850987663380) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 7527046284777389129752) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 8634112170965712289876) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090831) (lf 7674737332057157451802) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119307280507017) (lf 954848891969896476) (lf 119307280507017) (lf 119307280507017)) (node (lf 991285) (lf 8264952078723155656732) (lf 991285) (lf 991285)) (node (lf 66526963769431) (lf 6124994647185017716744) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 8781623047872106397734) (lf 974951) (lf 974951)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 11074183301) (lf 11074183301)) (node (lf 10805829789) (lf 117653515976715) (lf 10805829789) (lf 10805829789)) (node (lf 56630687883331) (lf 8634085127377715462188) (lf 56630687883331) (lf 56630687883331)) (node (lf 12986944728738600452128) (lf 7453178237092054122508) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (node (lf 860209) (lf 1035945571368353878) (lf 860209) (lf 860209)) (node (lf 100344827939109294114947084) (lf 1008923970718318646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870067985174806694) (lf 8560262109091584475156) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6641530511650192507012) (lf 117656804573195) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 918817891968008216) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 8781442900588476366880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671595675) (lf 1116978478555529244) (lf 10671595675) (lf 10671595675)) (node (lf 105015911276699) (lf 7896044218846057807900) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885015) (lf 8781370829800298774536) (lf 16711885015) (lf 16711885015)) (node (lf 140754200477912) (lf 8560262132181328658494) (lf 140754200477912) (lf 140754200477912)))) (node (node (node (lf 1138699) (lf 3391789) (lf 1138699) (lf 1138699)) (node (lf 3422904355) (lf 136348770959414) (lf 3422904355) (lf 3422904355)) (node (lf 15637995717) (lf 1080962874132054068) (lf 15637995717) (lf 15637995717)) (node (lf 7181492323) (lf 7010528436916257636364) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456909) (lf 3539297) (lf 11879456909) (lf 11879456909)) (node (lf 129205167038635) (lf 1080987063388209163) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 9150503897146556252218) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 8560036930209727168534) (lf 1925227) (lf 1925227))) (node (node (lf 118207768879251) (lf 837753102903230488) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 7822338305145354944536) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 936833392740794394) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419314385) (lf 8781695104366632828964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 33537050976269) (lf 1008900883859898412) (lf 33537050976269) (lf 33537050976269)) (node (lf 11732412989545260630046) (lf 8634040082585348653084) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832787659) (lf 8560036922513145774088) (lf 14832787659) (lf 14832787659)) (node (lf 17249018081) (lf 8781650092559614853200) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 954862082686615563) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 9150395803058917769260) (lf 13624713411) (lf 13624713411)) (node (lf 1810589) (lf 8560262102494514708488) (lf 1810589) (lf 1810589))) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (node (lf 6912532515) (lf 1035940073810214988) (lf 6912532515) (lf 6912532515)) (node (lf 1044949476048404616) (lf 8634040095779488186420) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15570862244) (lf 7010456383720266088468) (lf 15570862244) (lf 15570862244))) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (node (lf 95119232770189) (lf 1117024658043895920) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 9150621000632472748108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584194605) (lf 8781695096670051434518) (lf 7584194605) (lf 7584194605))) (node (node (lf 1677893641) (lf 1116976279800709144) (lf 1677893641) (lf 1677893641)) (node (lf 4228309015) (lf 9150638986443679940632) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068439) (lf 6124949611188743929864) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 8781532975879558823974) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483101701) (lf 3277079) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 1116991671687872523) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 7896125292435443646508) (lf 14295802051) (lf 14295802051)) (node (lf 123710025162911) (lf 8191020978444014092300) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1187979) (lf 3211601) (lf 1187979) (lf 1187979)) (node (lf 3288653833) (lf 1053958868151468043) (lf 3288653833) (lf 3288653833)) (node (lf 8634004080183119200394) (lf 963882476215304246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 135805324288167) (lf 7969759133148945661972) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 9150359763266782461976) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 9150639019429028773972) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994831) (lf 7969930273233320935450) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 119307817394313) (lf 1008892087498440732) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 9150395794262824747036) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 8191029983444245594120) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798647) (lf 8560081977201117233194) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 188423) (lf 3244321) (lf 188423) (lf 188423)) (node (lf 10805813401) (lf 123154631229494) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504854511622) (lf 8855473077860397006892) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025212065) (lf 6125039685380314759180) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1140957193) (lf 3211615) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 1080981567373705302) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 1053965465221333046) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121032807) (lf 7674539171474529533974) (lf 8121032807) (lf 8121032807))) (node (node (lf 7822230220957683957892) (lf 774702701744422923) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703057) (lf 1035911484024471576) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632900) (lf 9150666053121420951658) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722499121) (lf 8781587015776552484896) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579283) (lf 810742500255236140) (lf 10671579283) (lf 10671579283)) (node (lf 104466155389082) (lf 8855274910680699322396) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930389) (lf 8191093033839028895752) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 8560199086184591867974) (lf 893021) (lf 893021)))) (node (node (node (lf 614411) (lf 3309873) (lf 614411) (lf 614411)) (node (lf 15235063971) (lf 963872580610506763) (lf 15235063971) (lf 15235063971)) (node (lf 14027382921) (lf 8264979113515059462196) (lf 14027382921) (lf 14027382921)) (node (lf 1925347) (lf 8560081960708442816524) (lf 1925347) (lf 1925347))) (node (node (lf 14026940553) (lf 3457383) (lf 14026940553) (lf 14026940553)) (node (lf 8633859947400709554314) (lf 1117015862219309152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 9150539925943575281722) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475754) (lf 7969786155846221561878) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7895918115861830975622) (lf 963853888912556039) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840787) (lf 8633995044390051610648) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470535) (lf 999887086058979360) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731804336) (lf 7010555472807673069606) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 85837127663780156267462668) (lf 1053936880133685292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819243169) (lf 8634085118581622439964) (lf 12819243169) (lf 12819243169)) (node (lf 14161633435) (lf 7231916385199915925512) (lf 14161633435) (lf 14161633435)) (node (lf 2105569) (lf 8781695132953935151192) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 6375596059) (lf 963869285632622644) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 963864884029079596) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046280383705464964) (lf 3211591) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 1080976070084001868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8855446060660679245876) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 6051252713483388846100) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119165653132) (lf 702645108377616408) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448525) (lf 8265105231896812109908) (lf 14027448525) (lf 14027448525)) (node (lf 7584211051) (lf 7010483408616565243930) (lf 7584211051) (lf 7584211051))) (node (node (lf 48930482233353) (lf 810733698323546123) (lf 48930482233353) (lf 48930482233353)) (node (lf 93696104730988573316399126) (lf 6862963500321660567580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571222) (lf 5903624711100845686792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 8781541983078813581350) (lf 991349) (lf 991349)))) (node (node (node (lf 4630814725) (lf 3244315) (lf 4630814725) (lf 4630814725)) (node (lf 53328528793629) (lf 102263909990454) (lf 53328528793629) (lf 53328528793629)) (node (lf 1745093) (lf 8855355984270085161004) (lf 1745093) (lf 1745093)) (node (lf 1843297) (lf 6272568601973985820684) (lf 1843297) (lf 1843297))) (node (node (lf 1695889) (lf 3375445) (lf 1695889) (lf 1695889)) (node (lf 7046750217) (lf 1080980468130512980) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162635) (lf 1080976068271767606) (lf 59928820162635) (lf 59928820162635)) (node (lf 135805726941383) (lf 7969849205141493235732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 7822230218754297856024) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 9150621006130030886998) (lf 5839151123) (lf 5839151123)) (node (lf 8855513644349823500462) (lf 6494001599448057430048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 972865490711134344) (lf 1035913683047514123) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576115755) (lf 963856087936057372) (lf 34638576115755) (lf 34638576115755)) (node (lf 12691900407449987498008) (lf 8191047997842755108872) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781975) (lf 8560181059691454447664) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3260711) (lf 1237127) (lf 1237127)) (node (lf 123705863905425) (lf 128649974431755) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503777987) (lf 9150666019036560490540) (lf 15503777987) (lf 15503777987)) (node (lf 123709890961569) (lf 7453205258689818394636) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2214731785) (lf 3318163) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 1117010363385823243) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989769924) (lf 1080990361923141686) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1908967) (lf 8560009908611962896406) (lf 1908967) (lf 1908967))) (node (node (lf 47830836371475) (lf 810731499300257803) (lf 47830836371475) (lf 47830836371475)) (node (lf 16174686383) (lf 7527109335172172431384) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 792710508083281932) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510795824) (lf 7674593222366639472676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1286173) (lf 837764092583575563) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 9150503880653881835548) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026649) (lf 6494001586253917896712) (lf 136903762026649) (lf 136903762026649)) (node (lf 2105565) (lf 8781587036667273412678) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1663115) (lf 3309881) (lf 1663115) (lf 1663115)) (node (lf 12013887651) (lf 1053944574500093963) (lf 12013887651) (lf 12013887651)) (node (lf 14564335813) (lf 9150422829054728552500) (lf 14564335813) (lf 14564335813)) (node (lf 15504007363) (lf 8560181039900245147660) (lf 15504007363) (lf 15504007363))) (node (node (lf 7674638256168252833928) (lf 3457387) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131685) (lf 1080990363466727526) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 9150593969139103825978) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962059) (lf 8191210135125922136086) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1253401) (lf 1008889888475185176) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 8486457120597125791768) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1071947978631921702) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974965) (lf 7674638259462424887334) (lf 974965) (lf 974965))) (node (node (lf 121506840682651) (lf 1116987273641295883) (lf 121506840682651) (lf 121506840682651)) (node (lf 12752126112) (lf 8855473069064303984668) (lf 12752126112) (lf 12752126112)) (node (lf 120960373571738) (lf 8560081958509419560968) (lf 120960373571738) (lf 120960373571738)) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p32613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d61e1821d065e0fba84cc10700ae4262867c061219d425e02e9096a0db1eec83650718f7a41c281fc07d207d410603e9040a0931fb482440a380f2028a04fc079013d0a8e03082a2896f01fc25b42a780c20a9a152c06105490aa603082a885f701f417d42f580fa0bd217bc07d05ed0be603e82f882eb017c0ba417b80be05ea0bec05f02f9027603c809c813701e404d40a180f202820bcc05f02f105de02f817683bb01ec0ee504b8f76412a155c0610555217e114805f034a217a899c683006521c648988708a671fdc299513180be08a40d58174a25f173c754c7bd0f95397e72f81e303c238c272fce5f03ce3aa2886c05f045206ac886512da1a6091285ec04100ba42f2895c22d0cb6098a234c06308d144a631e91278a9217fa448c8df112144963ef84009dd30e541cb8ee89157224c4555031808a40c2036c04300d9448e081818102c5448603d82332225447e11480d290cf11942d042e190ce0b8288ec86705c5446e0d08248a2330d143a248778a1a1b3a412c05910ed02d641280b4a22f178c335511581fa1404069511381fa444628180d2a21f14c4335510d82ea006c84b406d834e01b2885c7530a31442603a90b6913b2274407480580aa01dc40290a2a20f434c1245105881e43ba881c60f200d440607e88a0a1ff227c453c92f114d228603e833901a521de1ca829e86cb0d94069482381f2098a40fc0b510ee0592033c0b5103e208c496891f101e2284033800708a143f6030833b01a543ee10e8073020e0e7485b50f98a56034a045c0350115428e2758055214543de02a8452a1eb11cc2cf50f380aa001c0334829905202d2878c05503120592877c6f30951404e3239012a1db204445c50eb900a115a874c81f0169246649a89190f1d439e02a8066a1cb015401c8066a1c7191c28d488f920a223a3b8c77106d1423605a908d0491424e00a80b521261fea435c8df10d5438619f8744a1bf017c11b858b02ed226e48f889a914b224c45250dd84e60a52410c8210169404e05a851b2026207a86dc33f0ee94366408881885bb0f0c16e507b80c241ea86bc07505b943564a18883926a220a869c83510ad207643588df103942be03c80ef063242ba868c23d0805433e19d82a2a19b1f7449189351265427605d80c72139202e40588c6a0f70cec83d4925924e2492413c8270169432e1f48402a19323444768948918324d446050c78f62189c3f450c584620fd2861c37107d60f22101c0ed040524fe4a0893f20c9425e0799096a183141406950ab81d642aa85fc2df10cf02d48498866a17b03ac03650bb84d61a8c14f485d923e217285cc8571023247c40850b780ae02d443b816a9103250444050b5819e0fd240bc92f102d401e3c787dd200e245a859c7e921631f74803893ea15f012c04d50ad925e219a855c0790082026a402c8a5016a201441450a9904602d2853c0b508a6208c852c91f1141428e2078452a143103c2bd8458a13f041c401435986b202d284ec04300d9426e03f84ff01a5420643b80b49007200c05a4835923e20d243bc835123e208a401c8252052058a1acc82706b2200c43b420380f2080c8404831925a20c2841c0b52106203a420c9051081426610d8162a12f06ac036509580ba01b241ec92f10792276496889ca12724bc410509181ca0914847c0b5211b420c429508b87ea0cf4203485f821a05d241bc837120a217a844c831125a203a416c245025a2154497882c90c3200c4305087928623ee49a88faa10b218405a8803104d420e496881ea103012404d507f817602f41fa507d80c20d1c83dc271054541e64a389118eba20264048910a0031e9c3f3880da0021f1a403c93f128a2034403890b11ea1d7415a86a8a0ef03d41b450758a26137a839c4390c3e1582838c5c50f9d41be13d827d0f3941b62ed906b8dca1f2a405c80b125541a630482410c99419e04884e6a0cb1e9c3f4505b8fba193c82d8932a0971fb4825506384ee00ca830c64d0f4214f447388c30ab1417e3d987e8a0bb1bb43ba505b926a239282cc5410b8e408e310813f0ac521e63ee902310f1415e1bc9055828a0e3a829c7bd0b9e41463f887ce9237246c3c7504f9096230e49388c2a09b03ec20346e18dc21eec3e6504b8dc21f2a824c6ed0f95411e45f88cb9282232a822c3d507ae0dfc17b435f86ce0d7c06950438f7216c40ae857ea0830d0c17a503f86820bda81ec6150966137a81dc7e50eb624fc4a0890aa073192c81bc925124e239a81ac27504e60f62819c3d507b201f4139834305ed16462ca8591023d40c602e80f500d940be3f787d2a05b02fc0678262a057228c814c905106d409e1bc838ca04b03140658032a047249c49b427784ea09dc3ce50218eea1df419f901f8a22034a80ec7910f2e167a80dc7f10fa540663dd87d0a02f17843e95015913a404e49688b4a02304c414380328b470cfc3a1459d8b461e4c2ce4657845a098c3fb86570fc1403e235859ca01b152c2a6879b071a402e149828b0065160e2c985830375402631187e0a00f250449850058612400e3ee8871122624e2299c61b0fc1148e291853301a540064908fff928224fa7fec7970f261b2c3628349054534ee7fe8d2b0b5634ea7fec5af0b6a348a7fdc5450a8e00ca155c27906820aaa266c7150c0e13323e3c79f0f8d) (ReplayFast.packedGroup 6 0x47bc583807300e221cc3ec91c10b4e175c2e285df15ca2b344c38627048241a40fa9227909223928e0c87323de2c1c913861f152a1c543888b0115f619dc37391c890e748ac8de893310e601dc03a8781245247028ded21f237948ae90f89bf23de2c1c306860f0c122ac454a8ae50bae4862914c95100e201d43d18a270cee48a4141828f061e27c2914d1ef160e1bac3484951a43e26fc4a8806f07ce0f941f089f1144e29ec1bc82ef071e0e341ec804f050e043c0198683096a1c32913d1ef160e10fc37592258ac21e5c3475223959a432c86352218bce261a90fd1ef160e487630b9216a43719342e78627159948662a19072a42f1fc43f05215a3de414458352138cd619942039155080548463f687e0a41f245c4048762a41b1b9c8d2520b8f321a52904c8c71265481e3de87cea40b184c2b4520384c21fdc33552018c3e10e42b351ff83aa47f61bc83d8a3c31c3c8f051fb8a86159a8fcc6e90d1d47de1bc8390a3eb0de41c751ed8c2a1e9c33b84b30bf247b438346f98e26247447c86f8a3e710fc8f8c5410ac915a621f8568a21f1fcc88751ef8752296a8f6c71b0c4a1f928f5c91711fe1bea8f4c5410ac5479e2ea8560a3cb111434a51e385de0f628f0c71f0df1477e3f987e0a3bb19dc38351db8c22465a8ecc7f704b6100a8ebc615096617e28eac617239d474e4278932a3a323e445651cf83aa17ea8e6c6e9239719dc8e4c43f0d1d471e33d8032a38b150c3098560a387230c2ac51c18df62bea8dfc43b09cd46f64df83e107ce0f9453d89f1144e0a3c81351bb8c2a1f828dcc7f50fc146de28a91b58e2a133a8d9c1490acd46c633d8679006546be47c891c86cb150c2fc435d86ba0d928d6c12b03ed46ae1b18406a3530f2c4408846a34f0bbc38451a58cee1a428d1c91d06de22041e550cda19a1f1a8d0c2ef07a5467e1bc83d2a33b0dbc1e5519b84e60bda77dc07700e23bea8ccc7c71f17249447e4efb8a2a133a774cefb1dd20e647c551978fee1f828cac37107d60f32862c34307a243128c9c01b0529464630a85fe8f1f1aa447b878ea31f013404e4817902e227a8c6c22d01f6444248fc0570af6247c815816aa31719f4383518986523cb6413889107dd3af601c8453113b22748734e799e5a3af40f38e78a30f010404e4efb9dd23bea8c2c6390a9217e28c1c22f022a07728c0c67d0e8145fe3a7869b0e5545f61cb81628cd3178c331c6690fbe198a8bdc221073a058a8bcc5490c2218bc2fc517782ea05f42c581c0823b077408e85f8a2671a1489946bf805e044408984690d771aec35f879ca2eb0e7489a511d80ea0cbc1e1911ca2e7186c26f448d891a06ea8b8c3690fea100a8b7c50d08d121e643c8388a2db017c11a80d2a2d743640445169917a146a8b3c23702e945961fe87e0a2c7006c84a51618cee1a3a8afc33f0ece0da28aec4910375447e02f911e90af091442b881121cd1dce3b987e0a2b7035c01a90e6a2b30cc4854515787e6034a20dc41b010d455619e82392225454e02080f5215e0c6404f83f92011454611c882ea29f0fe43f0514d8e861d048a5c67d0e1945262e191478a8241ca8a2c6490a2d450e2058450a2831cbc069513f821a05f289ec01308a5407e2889122905f0d2c80f48198cee1c32096c087025a20bc40c513b81e6425289cc6890f39434e1b783c69d973b2c2448ec28fff40a43ff42478c8a15cc12390d302c944de2bd816aa2470d2c3a15115a06a0a52882c41508d143c6016801b21e143ee1db83f4a1ef15ac34c8468a1e3045c1c78294a1df1a7c874c40b08a5438e11a90bb821a05d2850c5290ef9106e40d88590489106620d84190f3942663f687d2a0230fec3f041b181e606c40219094928324cc475864a927b22cc499493b808a425249cc1892131223e434888f07dd20162798804926f050480842dd80ea0b7249ac4ef21c524c603b90ee925f01dc882492d866643ea493c05b2175247e27a90a08dc31fd4370491b842a448a489c0632229242610a90f0920f13b487b408b80e2022a0e2c07303890b7e03a82de838f01cc0e341c980e6072222ac05b08a9114e02d8452810f01c404344a580ee1292228c05b08a1116602d845888af016c22b429f80b20a7a0b5c05702d5059602b816482cf015c0b3416980ae05a20b1c05702c5128e03b84a2894f01dc253408980e20222266c51509990e263d183888ab71e842ad45598f421562171c07505c512a603b84a88aaf1e842ab406d80be01b2482c9271235042e493810a91eb249c47a48cf924e233a43ec92710f92196493886491db24d449848af926a22ba437c93510dd212649a88488ffb247c3fe482f923e20ba44ac92d21d11fe649687f8911722544454875912a21d2428c89510a123ae47688ea91a323b446848c791da231a459c8ed1165213e476884e91ff244c47f48f7922623da458c913116120064a0880091f3250447c48f1928223c2449c8931211238644988e091ab224c46a48bd912622f246fc8df120d21fe46f887e91b7241446d48d3920a234a42cc90510b11fee49787fa913324bc44c47dd927a1f72499c93b0fb924c649987dc923b24c43ee491792721f72415c9370fb91e3e48e878e9003245c3c7410b9056042a00ac80100291ffe3ff80148ffb1ff400a47fb8ff600523fcc7f90029)) (q (ReplayFast.packedGroup 6 0x4a7a79bc52709c53cd603f807d0e2220644fb4e5b80f201ec72d4ea58f7e219a751c6190b8247a274ace9f03c6388a744c7dd10a207da73cc61104c539ce03f80790a5a138a72cc07d1d2a39640f181e71d45396674a807900fa389c0f08e589cb7187412d820a9b7b01fc03e8713255135b603f807b0c2622126b3ce891c3a078c7454d618a7a16b42ac4a9b8c1a1ee40ae85ad024e15fc8238558910b150c2ff44bf81860304941929d153639cc1fa8027018205d40be815b00f63a5c4e98a6f07c20dc425f83c9110a21f46b381a71ac1359e03d8a6f004e056c72d91311ac336f415d87b3073d12fe01380c102ea35841f08a6f02fa01fc03c807b0a9245e486c91910c022bdc3019127154a189473c92810f6642cc82f84bf129223ac32746ad8d5a1e726b0c07900f61e843d18d611ada2b1451c81e7028a359a739ca9b2506009c060817502fa3cd475285d31ce53cd63f88e729d4b4a0c060802702fa2a6c7524f29922e20243ad4f1f91fe221a728c6d11ca13c7648889169d4b481c739c3eb14dd3946289849a95372a6c941929d1d4a4a9495083e107d2180c8938f1f1ce60fac7284e738182009c0be807f00f639ca728c79f00fe01f44ee929f0fba222c1e582db1032394274ac07900fa01ec7248f1d03d23a5254dd2ad00f23a9403e831d25064a9495b8a9a9ca30fac5304a9b80fa01fc06280c3229a1c2c060802702fa01e403d854922f2185430092b524da162c79a8e511e523cf479b86f309822a6a95bc0c1004e05f4941929d1d4a4a9495083e900fe01ec8938e73a56a39cc2a4858b0c014ad603f91790c260fac94b52b385b64ac68d786f6a54b4a7495292a0a55f42c43f352ad80f201f41b1831ca4f30f7c93c52a59d4a4a0c06080c307ea4a92955c07f00fa1c3c38a92a990322a6a952c6030fbe4a9475b51278fbe449a952c3e100fe01f4201885f071e0e4c3cc870d1e3e0a3c95392a507522982953c3a913b94a963cf92789cb701e403d8e4b9cb6392a78fc36b06e20dbc1c78a089d6f0ea41d78a089d4b030401390d902f939ce03c807d078639cc0f38eb69cb74a0475281e71cb5392e7258f1ea5471c5449952a18752269294fc07f00fa1c4c40c8a60a24f217c20150d980fe01ec893408b806a439c86c808aa53b009c0608175253701e403d82572533185c1055297949616d452b529594de4a4e1d08a389017202c2ac529180f201ec12b8206a51f24144a2528d818602dc1b4528b9012245a8e1d1c310554a269048556a50f1db4203528595160ea451f50cd8f3e4332941ca3f0182009c0be81751d2e0ea45454e978f7a174c8284e4b9d2e07a4725528183c2078c715527f867649ca93ec04d013d49ee389872711da250c92e52798e260b6c48e8881078d09fe13f82810f3949de472864ca4eb01d41928826a4e709c415252718c7a02ec29c50ffa1fe12a2937c65b0c7949b607e8538a4d71a8c22b5269820e207a933c4b724cb18544395263851a05041c95261809203bc18a809ea4bf08c41e881dca4bb1ebc3f3525b81f2496611580d2a4af03e411680d2a4ab0ce4189925384e60bd26ffd2531bfe0aec7c2493b81e624ea929c2cf056a0b346f7493f927e2482923c05f248d49462a491cea49f48f4069807b07b1493626084bb1c59492e3ae9249901224a244ec89d08a1064671a81911c39491e031859ca48b03ec0768e32903b0c0440e5243809e055240ec087103a435a920c6c1054948fe4758932a47b01f41a180d2a477040c0838e1e903f015c40f523980a600ca91bc0bf017a1d0291ac36101260c72919c32504d20bfc16f5231845e04540be5081842a42040b4522f8dee0fa416b83d2a45b03bc04f522b8c46026410752218bc6199290fc33d07e92c1e5838406a43714442d152159ffe1f92909c5e72035289e3f882610806101c19e83f5047208d451385e5205d289e13087c9144d47be3ed862714f62c04868c3e921a1470639091bd8a2a40ea830c2610c32484a583d1550cd52c063ed85a920c12bee1cb8eea95cb1c843ae4acd8a7a16a42ac4a7b8a7a29ea558c64d152b23ac4a44a7b8b52431c2ac88c31289296e2f381ba944f19a424781be93e304f41c749bf8c32465a4a8c6190ac1240637387ed0f9921ce2a485fa82b3043c0ee415382b2006c0a941f180e201cc8f78b07243e26fc9158873120623fc428894712020f9c1f283e113e2289c53d87f106f20e3c09081f1047a100c20383e906c6296c4a88b010f662bec4c3c71f0fcd24064398987120121ce8de8873130f2a54915884f00e2487c4df807303ea07dc8f78b07130e486c5724a95909e01cc038921f137e48ac0fb8121238248145584987a43e26fc8f78b070bae17945588127130d21ce915887315621e8454a91bd12652a564398ab1129247bc583807700ea2b3490a92210fda2c048f0871515f62a54914c677244710ec3475221a3de1f4c5835215a3de1bac58351c1a456487c4df807300e207dc090812b242a289c3ca838e959b1f64915921f137e47bc583807300e2169c8e08ae50bca172c4c38acd024e14f40fb904fa09e15628e0c7d92456487c4df91ef160e01cc03891c103ee07d4093823d0fe2261c2e99222a383487c4df91ef160e470490dc2412441470642888ef0b4e48ac8f7921b160d21ce915921f137e) (ReplayFast.packedGroup 6 0xa8c4b784bf018a030474b8acf0246289c4fb4a7592de0dc400a89e11496299c061802905464ab4062807f00f2009c03e87b7053a206443f873f14ea0c7c1c1898d0d121e7429d8a7d0e3a19bc6bf878e94fb0e845164a75802a4ab406280c30e7e25bc4f08a4b14ce00a415184bf018200ac3de846907ea29d43e483eb1dce3e4c7c48f8d0e3a15d456a4a7580fa01ec7ba8f2707863e42533d2ad14ea299a53cc7270d5129d643f83a11465292e00a887f1d6e4a5251fc3a914b927ce03f807d0e361c743858a6093c3005495686d113c227cc4c68a3f0db2291636a8b08947f2c0c36b8b1a93e7278436880c300520a8c4b78015255a12fc06280c1147e299c58186d716361fc43de901715b60fd4578863d13e528fe36c89e1018600a415186d112de12fc06280c301821b545848a5d0fe244bc80b8acf13ef0fd431e8ae713e7189c84949e1802a4ab44f987bb13ee1b644f049f38da20054956898d13e627de58d83a914cd27ce36c86d1131a00544f0ca6f10fe4a4a4e3c7bb131b1fc43e6496f947e25641d08a0c92b3005443fc07900fa197e147831e82471fc49634015802a048c94242d98c4a193a091c015147e1fc4525812305b21f3437686e514fa278406280c3016e01fc03e8a8506d20d4c14e8f7d10323dc4540873f0de63e1a16cc7bd05b1175e45f88cb0afd048e3f88a3f097e01fc03c8027003201ec72d85cb135229e409185d70bca29d40a8865f12dd048e3f885cb14f2292c51f84bf018a030c06087cf0f762ae453e874507ea2a04393812302ba25bc1dac2610805048e78183951de1005625f801502461fdc72d83b50b96292c43f89eb12b21f3c55c898d13ed25664cd807f00f2009c00c807b0bae17940a889e712b2197e29e812702ba2a6c6b386250cbe17f24c6c6ef097e031406180c10f7627cc3a283f50e4e0fac78183991f2521fe3fb8a4b1cb612fc06180c100fa263471f89c705b60fd41f5887e931b1fdc1f58a4505b6263471fd297157301fc03e87910e1926362e5807f00f62b546b686110bfa17fc55c86250a761e4c54d87cf0bca2632522ca4b097e030c060807d07ea21fe7b983991de50ed60918e5b002a291450089d3076a186c79b43b580fe01f45528085076a0b6c43f43b5897e030c060807900fa38fc1cb83f51cdd048e6b68a45024628041ef8af7002a0dc456287a10c0a0ed477a92a116361c5c803894d16294aee36f868ea00f01fc03e870d0cda19f480387b716114a861da929f80fe01e429492798c2a138a77ac07f00f614ec8c8494d8c0a1e8495e43b5818a02dc1da85390dd229140918a01076a031405b853912fa2c5416d8dbd15ee2b1430287a107be253477a9071069e4012838c7f50eed3bd63fa80c301821db494f497d80fe01f440c494d948a0a0c50082850d22453451c43b5897e291400a8123140236f456283df15ee01fc03e8a4b076a2c6c3fa88190dd22c543be82db069e253495082c90611253630287a120050ed65528ac50c0a1e8403f807d0a2a0ed443fc81916290ed61b882db24f20e5c77a41238fe2481c00a87f1129a0ed4091887f13d62b2455483df20e225f430287a100f201ec95f92c492fb1fc406180c10b6e4b244be5071a01236f243fc7f100f201ec31090710416083412b814b12fa0e8c50f4123824621fa1dac62502460b6495c83b4a53f0fd4200494d929a4aec94f52c984ae0fd420152c78bce1f3a94fc0150ad6292c25f80c5018603041fa863d21270fac77fceff07323e3a79ec7f10805295e207909294a3057476e819d1b6d292e06189dd80520a8a4d2c515128125362b5887f85b20ed63f887cf0f9a030c06080b70bce1bb41318369080d0b6606280c100fe01ec3c9863d0c010056522807f00f629bc4ee83df253e3cf452b8d6d14961e843028933118e048c5288015159a189409085fd0c02185c3cd89a5071e04ac50441238fe2030c06080b721b23a5c30b83f504c6100a00ad29f07be18143d08933118e253403f807900de01ec2d4853d258a08f42ab8559007a048410389a5048204ac09181e903c2396472783b505b2103443f8014a58b48fc32652a7a4122b32903c5cf240d3cf65228f3d14dd4a5e2f087ce8b97172c9034f3d8fe2031406180c100fe01ec30891790bfa17fc1fa87930f9e49bc2014a4580fe01ec3cf92a707be291494b83a9253e269452b8d6d1496183430891790bfa17fc52886250a761e4c3cb87ab0b563cf448e88ed11a23ffc491857d0fca1f1c226869b0e361b443628a5c8fff1ffc48d4e738c3639ca961c26103754b061308406a57b0dc41f59278a5373ffc3f34f3780fe01e479b5297a536396c52b83ab130529169538a45252d4ad631184e2a52f0ea494b4dbd8e3236f294bc63f07be1e7c94f89a5256a4a5c5258605126623ac03c807b257a4afe11e9298a57b181432692bb8c4a4ae630b92b780fe01ec2fe52b580f201ec310820b041a095c0a5896707622822522ca45075235b452552a98bba158a952c71b0fcd291652292a6a53b1cb43bb4a458b6a182494e83a9018600a4151807f00fa20641ef879f253e29843ee82db10ea4a8436b8a5d0cea1a44347828308760c3c0428a44a5433dd415a82af06114a761ef879f0da20ea494f928391da248c940c7a70f8d45363cc838c9e7b0f7c3cf89330752))) (q (q (ReplayFast.packedGroup 6 0x1fbc2e54f358e323cd2998d331013e4cf600e801f26770bdc06884b6a67307542fe533783aa4cd62fd879b07b14cce039807523394cc605e80bf05ee00c425b532f8a220d14069532d8a2a192a995c7a307ba245a542c25b15094ca60ea92fca64f46bc8f05325a0060c32991d003061d4c860948d609573150c55c531f869e101a98ec5c30ac14c6e03b807523c14c662e8859ca62f0cec154406780ce0004006889ca62b09c415353138f321b2a988c37907a911562058454a61f05ec89f81c0a61b03c4050530b8a160d14381873e9dcf09ac7735309809e055a983c3e507ce305a982ca511b6a06146d345638c32158a6ceca510326066e0cd8d9ca6070f641899032a60304ac53d482f80ba03ac41752ff8c92146a896c18b020e078c06c912ca30f03ac8c352fd8a8617ea97dc23302b14be63408032901b1e9c40687e4a5ef18142da90cca5eb1fd43bd52f3881a12ec25152f187b20fd2977c70324cd40fe13c903e8e0b09fc3ce870505f545f601f842aa25b0854896917ca5db1a0c25887069cf307fc73c473d8d8a1efc0be473b8e76034439e52eb85de0c6a974c33b05494b9e026809aa5cb369c0c78e8ea5c716b42d885b31a592a9e9718aab0b5e2a9a971c5b50b562b1a970c623041d4b7e30f856683fb07f404e523fa47e194a96ec72d0d914b6e10a80e5103d49d686b886b24e94b660f4841b81b2106a96bc57b12f14b562bd8164a5a70c5c04d52d180ea09ac3fd5247a48e2b72967c7970acd4b3633a868e9b571d1c06580c900ba1a6439087431b554b2e031805f0f2e1e442d252958f361e542d252859146429481490a900120592934c6750d213c863cb87910b411b36453885a8d931b343c886c89cbb49a479081e71cb949a60f481e11c99473e3d387e4a08f12cc3834fed8132139a745c21b24d1194611e81b8840b08143f892950dd61f343dd92851fda473c74586509fdb179c4b14e8b80c20aec1698fb08ca3018402e86511bd92b2e02f805d1d15205e1d68a1a8113205c04442058dd61fc494a82050a26018c02e85cf0bb6125c21492950b4e017c3e687a50f764a149658fed0ca22b2c34f818f1e252b2e52c8aaf15c62b2c302853d02ba411a328c05f00ba36dc70c83990ca14b2e031805f00ba38240c78f06a5931ef44c652c78a7a155a95fc06100ba385495dc2bb1f554a86375901aa52b0814289806300ba1bac24d4ebd88163af27f7c0cb018e018c02f8fef0c794a4e031805f0a821682942c0cb018e1ef431e518194a60a745714ff980c6017c02e8e151b6e15d47044205840a018c030805f00ba3fe42ce91811c2a36dc6f68e09073215d45265181840a41441028ff920361eec02f80630b3a032c06480610dda1d0c15d8fab1f363bb47d9857515961c8456b4ff98196031c031805f0c7a1ef47f7c5490b413f860c98dac9d17294474581951f4b062c6ce4e8b80be294402e8d9f9b5a06146cf4a51833a065c0c78e8a92d70a7c41b816a8ca31a7c52c420594a21fb44b585db018e032c2e7863d1fda3fbc2d3806323021f343ca86511f4a3f6c3b6840702fe031c05c82630fc208141c78ed88ca3031c065863d00be01743284a5192d6031c06585cf0c7a3fbc2ed85a700be01747f091810ca329645718aaf1596294429e823d0ca13fb6030805f00ba37b40c78eec9fc3032c064806300c21a643a18fdb1f623e6c34d8fb29fb73f6c7f0869d1fc53f6e34f86a31ff13e9603180611fda3f6c34f8fa49fdf017c02e848b1e1a063c708496b81960324063896b250a1a6437685cf0916179c3a1898f0c7a1c847f7528592d6179c372898492d7179c4b551818196032403180610f761f3436586cd0fda46028e7c06300c2017c78383991f3525ae2d380cb0192031c4bf89630fe226343c987950f7a18f44b583e907ea417c4a488eb0c96180c30491cf12a525ae06380b900c2017c77f83eb12d60f5420181d504c5461630b81d5041119463288f71208537166e182b91b89267615f82d11e7d25ce4ce8972a297185c3f04da39d76368c15f8eaea08f15fc8238556a1e70a3c803d20b07193b6676c83a70742257276cc963075a28126e3c05f00ba3b646d9818b1b8d3b660ce818f1db13e2603180611efb19d43654f7380c23dcc16682c71eb93dce030805d1bbe0b046e84f719196238a79bd095003a0a8a781c813114643cc2284ef58c2e083a40ec155029e18842b0481b9e9a0adc7a242dd817e02f43a241c58656036c8544087a0de0a8a002c3c3060200140e28003001e2072002c843108221ac40d82dd000a021a779c09b2012027a40ec32510393b9e196829e9d6f08840b54e6f8c2a12ac8c24e3f8896013c34a4d678a161bfc21284b692e7254c4b9812b12b926766b3899d025226ba6b3c127024a2852581cb2d010a2c7a56ac7a90f8d2ae62ed9072950b18743334a81845648f253dc60514f5299e1f38a6694fb12cc2724a758cea4aea533c719010a245c45884d294c31f7c25684e294bb0df409c8390927b181c49e84cc94971c7433786f4944f026418e49f78862110c01949f3809a028a4f0c07f00fa452a4b7c1210725048e00a89e11496299c091801514ba27cc3f8896f00fe01e403e881910fe298418e87e114121c3c1a7860313131e8c1ee8f1c824729d409183a71311048e52580c30052) (ReplayFast.packedGroup 6 0x43d403381f3269e14a453a8af9261611a43f8876f19ea34c46918d390c4e1c9c69d8fe31f661a7c406476f9a6a34dc6978d210da616bc9a641f3975a323c63983e103e6324453a870f191a19bc52591eb12061e0c44583ca83e71dbc347867526a9019e3b08cfb16f601fc2558cc924be460c8df84d50bee070c257849f135e14a453a930b0fe22be42348a7505ae2894585806707ba0f945eb8bd917a62f3c38f86270da62032033c2d7144a2c2c53a87a121ea019c426870f17e22ffc5eb853d0f6219bc1b787270c4e24144a287e480cf144c09581f300cd2c2e3d085b50b522fcc67c8d4307ca1c3c8d14a2594ea28945ea83e516152f566018c0517fa2fbc31386d30e422032585ca250a2604ac58581f3847a07ca585d0f500cf019c34b831307fd019e247848b1b4e3b4471a8eb11d7e3a3c7668eab1d8e015406b8333042e062427e857b00cd2be669487910d1e11d4245859c944b169c2da85a91a82167480e84750d1d26be3b091bf09aa070c16b849f0a5229d44d787f115f2289499385b516160f845d89349176b1e9c5da4b0b961631e25dac6d323312be63d0935718fa3294393866f0dfa240c44590c318dd26be0e18c7b268632a465187f1195616d43d486d30f8e248c44189ae955f0f741f28bd4944b2ed41f08c7c935f0f2c1b88c6c8ec346fc26a84ab095e01fc24f89bd0fe214a453a876115822abc50a8ab5135e2aec3cf8a4b07ca46ba4e4c1b912b926f617581db1a0600cc07e829106411d861e891bf09aa144c25582d700fe127c294852b14ea340c985801716f628943b087f1248e2be41f289cf139226f4585c6d323c23e2c56a4af9a48e29d457c831300c6017c3d083ff1db208f498c923f0e1e2bfa57cc7a106421a5434b834f25961b4457f870f241d1d860308b0b13862be409587f1248e2c443698ad5125220243908dab0ec20adc75a4a25944a28ac517871d14961c3c47d890d0eb61fc43698a34a6af47848d7c70f235d491e2d385b50b52491a977c3a91671489e0dd8487037146fe30a91bea3530d143bb519d86c610020f9c653244e07ca67ec48b19f943d613c834105f534a687a85a499fb11cc3644cfb803a006c17d80cd03b9332605e80bb05f600b40ee4bf7874a33225bdc10f02ad2aae2d78b7a909b1e8c9ab91a317a91c16295843d887a139a37dc5f70386185425584af05ae01fc24f8081062e0c5426c80970126497c37d92ef1556340c34a866d0f321e4433a8705068a0d0467e8bf719f60f94426935a99f72f445fa8bc10e4e0fac14e8f92909b0f948d6884d108e23fc44086fd233a1c9c67d4bf797ee34a267ecc77175e327464d8c6907c21c9c8618f1f0df92aae5748a21136e2aac1f291ad1d12212c387892515da1fb434b869515e61b449658aa725012fde5fb8cfd07ca46a2681c2e703b2034a37dc31703860b5c24f86fb1a061a543f0867526aa4d3c9ad935899eb1c3c67a535b8fea1fc467a870f19960e9469c535999921fc41d28d36a6ab2eb46398c8f191a31941f087af0e4e4d461f590c321ab43543f3534f87ba0f945e64cf58f4624748d188f923c233d2977c07f0802497e1a1925f0462008c0694d0380fe076c1758033142a1f846818a469da723fc5254d038fe20e9456046fb862a0c5c04085f703860b5c24f86970d2a1f84368866d0f321e449778ed323061c141a187a10fea1fc4681934f1d121bec9ab88fd07ba24945ec85b525014d3e3ec870f269e2f1c1d28c06a69f04ac8d6884b108e24944618881159a4d3c2ac87870f1a1f1c1e58d06a69f169c2da859f1a85340e9aa8d03178a0e946024d038fb246b4423888107fe08f4681919d1a093b4e34b869525de19d4140866d0da2070c16b807f093e0b9c0ed815700664b2c3fa87f10e864d3c57f870f1d121bec9a889ce95ff272457f8ad702561c9c3138ed2a69f2c442da934ea5df19d4140866d0da2070c16b807f093e4d6401981db03ae48f43fa87f125de4d6c5da870f17654bbe3d092ef0b6a1e9c3e3892311f623b437d9342a6b71f641ff823d03ea213442388ff11024d6c38786fd0e4e32929adcc7b218631b29acd2cb144a286c2d487f50fe228bc9a68a34a6af468c48e8bd711f247829aac7a11d122f549a9c3dd2345340e2da87d9025646b4425884710a22494461888111de156432987870f1a1f1c1e587551a054d462da8f8b250146a6095836f235207da744c7a107ca04ac744534f95f22c2c5688b11269b1c84313880ca6970d143a05349a3c22ed29a3c5b50b523262977d32725dd4d161d48c6ca68731ec1f08bb2a64f2edc1f08c7ea5df32b49938caa92e706e44b9400586520012533c60f14cd45de11b9176848f0864123511d843a4472781c50b25dd26760718f029037267440d41c580e20712938c50324e1247e111891ea2ff13ec8bf46bf8a1e1afa402c0e3100920be03c882e9cf3089c73c52d180b24b4279bc33b1e6d4d0610f81c894fb185453e526b89f649aa92dc33d24b52a6e29e8a9aa4df08b4937477181fa1dc277dc7151df524d60738934926313dc498492f89e624ba493c331124d479e30c91e6a673185c99c53298c264ca2979c4eb25e53fb63118feca3571fd48d54a4b8e1e292a99fc34924812b363028acca4a3185c928491b80ae246a80bc7ef202d4cce1ee93328b97)) (q (ReplayFast.packedGroup 6 0x473a9c7c37f0cf61e7298ec541263930f661e87110e261c3c61f509f80ae427a9c6cd030fc948be3378727245e497268ccd190e261c3c62f538ba7161c443898c40a717317438c8d1aa7131c4c3878c26a70f189c2d793859a06473a9c1c7a70e421b4c81d5359827e4d6297ac68f25ea1a5a9c0c7210da61d6a9bfc43f26c54116066823920894df61d28c26a6f7189c2d7880ca6f309dc14a53778e3e1bd43c287e6a0d31b944e350198bce406281bc515010a133a694c4250d1d024630b8d29012240da68ccd570e2e317262dc62720d130f661e8d190e32316a90ac91d0f5e1c843139214987b1c5438b8c3ca6eb0f8c5d2537381de026a9b8c3d907aa0d0c17b536f8c3e46e29b6c79507a94dae3cc83d280cf019c9b4c61323714d9e1d28cb8a6cb18244e753638cea1b6c3475361994218245db535fa6be2f7c3038bfaa6bf183c3048d1091fb23f447a86a8a6bb184c2a18053009e159a843c727233a421c92e5039a0724a029add19d210e4d3a833c62320cd4d6612b820ea4bf1f9492f864aa6ab1e9c97b534f8e4e1ebc3f2534d874a30829a4c08503f14d0e14e8f64a67b142c3ba4f3781ea3cda99dc5310cd14cde31387e4a663182c48b53278c0a2f02987c7a918d54c062da8c9a80cf1c1403351c78d2e1a4422491c6a1c30e9466250dba1b61df226cd0e10ef9024630a8ecd0956075469485fb0f2e1e6c81983d50d2a0d0c26c844905ee082c048802515014bd63cc90329d53174c75452898f7a412212ac7a125110246048820b04aa0832966c35f080d4a9629492a4a0bb14a482e52cb8a92166a952c6e30ee9497e289924f8e361dd2923c3a5196947ae3fa8774a37f09843324d298c2e4cda033c0671a5146ce1d28c24a35f0a7473651a38fda41723bcc6db20021b2483d87789a532f8c25b850b09fe46e43ef8d2897c700c400f8be2a33b19bc39386f4981b1c4c3888c0ca333021426850818da24a943ba5037a06e4cf499881d50416083412b8154a06f00b4017933a9a13021449988b309a12f8e2128417052a1a525eec6e90d212f6e5ee8d0917b6181c5f14d098c12183c6844bdd8c1618143068bdca03b012c04e406780ce180c8dc4fe397d6183c6874ead8b6a2f0274ec4ff0ccd14ce74e8ead03c638ea033c0670fea0d8c7f18533096d400633a86db0d213f8e27f850b0ef53e2e4fb868e9d9b15440ed85fa9d8f13fc25b4ebfa412156a75ac12b238536ae3df86c49b4f189c9624d35883a141c25b4d318f360f52249c493008e126a299c425082e47e2033c0670c2a01fc25784ab266a076c0ec8d3100ba018c2994d3186ba34c4144831a9a630d740198097063934be039807103e20aac3518e469a531ba43ba4d2390be1672690c7bf0d9d2ed65da8a4a9a072a543254cfb952a41a267ac64d206e1f1a66bc61f088e46ca664c10f029d327e576862715ad31f637286c8980b1fbc3f04c038a9600ca12ac25502a92abe557934297fb109420b868e85030a04139869097e30e946654ad58da62b525f7c7970f22166a5f3c43b14e92f8639086d320012f5e2148a7497ab0fa43f34bd391860e1c2ac46dd8dba4b325d7c8fb121a1d6a5bdc7af0e421f9257fcd350e4234ba57cc71f0e4e351a574c71f0e4e34c2568c03307022aee2a6879c93930ea463449c398da0ea465542e58fea4672033c2e500cd25ce98781be85cb185404c89c923760b944b9820c85cb2aec04c84ab095e01fc0e982e513852aee01280c905f5270e04c807f24560ff419082730522270a55ac3b3168525ce10585fb04ae0ff42a8924306410b960e981cf156a0b9419c897313852ad617d80d304e60d841904a2587662d1a4e4c0990c2a075410585fb0f3640241fd83d492e7013c19046fd8cde1c9c37e47058fea46ea033c0670e0a18542fd85510f2e12bc03f8a2112e6270e17d80c9006526de8b681ba92e709cc42647058c2a17ec2a8879b0f2e1e4c43983d50fc227248cb83e905d60b9c25582d7093e1fd49a589c307ca1c145f38be317d228945f0470587ca0fa4382801700ba017c4db89b302ae0fec4b98a7a8e0b185425584af00fe1c140194a25a18e421c8f04705812e0fcc38249c38fea1e8c257807f093e270c5128a2100664d5c55d4a25956a2be24e1c7f50f4612ac257807f093e270c51081570066018403186cf26ae2bfc57649c387d2270c51280328e0b1c149274a25812e0fcc1fd83f9144a493a4e1cae9156a270c9808ad0939318542fd87e10f360f5417582e70aa221cc4e44af9944200ca4e4c4af095601fc1f983fb07f205f44e4801715f12c2e8f0871f11fe251c3f349c982ae00cc02e8acb13912be60698097144b0c84022852b01fd288622482910d2914ce29486e90876125a033c53300cd26f6603812b1a7124163cf87a11925240e33a86df0d211e0e390925c8df7089c069443d86c64bd2033c2d7093e1bec03391bb087a240c3c187f50fe224144de87a326ad26f66a789af874a3362482c76f1a99240e24f82d718ee2ebc6458c9d07c21e843fa9357193d10f625584af05ae01fc24f843d15d228844db87a307ca1fd49ab8aec887b0bac0ed8615137a10f4019484d88761a523c1c3dd07ca2f423b7c3a519ad1d8602b908083e704a40958b2680cf1bec2fb81c3095612bc16b849f237646fc26a87612306) (ReplayFast.packedGroup 6 0x44c3ce540b994e1b5465653f58f4e4fd2a03c22d0c794cd631184e4a37b185c2fc4a5994b21b5c535511d84d644726c0cd81241d3e262a885fa811f19dc17787090e1a01fc38d808f280e1e54a04940f03aa185c99a940b07ae485c8dc862522a2407c7c486d1237a169ca0651bd95422c5c5358af30f661c548de540f85de19dc38687090a16501c3ca807f1442289c25893e3273a168c36f8f88a81b023c38d81d50c2e4cd41eb91b90c4a454480f8f890da220328abc3f122ad502e04781d50c2e4cd41eb8fef22a1502630e9196a80f07541ec408f811e0d8418e54058f7e1b1a8b3c5a122ce166aa01d231041150060ea85fea7ff1ebc69f53fd87520ebc60450818f4e248c4a190810f8d492e38f924b25014fee1d08ce4a21f178c88753f98dda405a9fbc7b121921f929fac7b10f66335298fd31f0eb941ae3dd87ef0bc241aa9f9c7ef0bca1f3a94bc7ef252d445e4a187e68a4f149c88b52a9827e4aa2966c7f525994fc63df879d25f319fc97c53ef83aa0f529f6c3a907662d52864d0c90afd4fae2e191e8a7c71fd48045275864a49d29f0c5b90b562e0a970c8cf0afd4a6e94d890a830306042bf4095812a4b829ecc6ed24252ac655887e8a78b0e049b847d18da2271a2e9c5d30fa141263de85cf20914e9e28a923ea72f060c77b53858cde1edc38e9383853a1aa287cc51f21f1221631081d511094ca614190269197232c48e50e18efa40c424b50458692021a5fbc68f00a60a521bfc53d0bad0d5605f863c81230754870835506fe4384994809106aa07549e28617208a1ef474b85490c721e742ff838117ed411630b87f103aa411431e85090bfe1e4c37587cca1c30754870537d86a63e129b3c11902f14d360678538a0eb127c83a52f58a961174213525f83021932923c37913e146ce090839097e323944a18bf0a3130d4c3ae4c91918632442ac511591f63ffc91750e186f240cc8134ca5828e0a4c1c84c9182420e3a5fbc4b7003e05549e54bf18f62189c92f4a698c4e2dea517c8eb1229284e026820c8edf110c349437f8dd610ec97a435583aa4ca488a837f06aa1dbc6568ca1190e14546558a35147230f4048871f0c4a31c43d98c912075283e303860519011dbe3b7932903aa44541bf8355120a30f49e286170122189453487db17e216d45178bf7274e4e44368894911d6192c28a8a13141e4f825fbca2d1456321428a938319461b7c9f04a2f83aa4f1430b8a2f14662fdc4a289252502324636893e097ef32a4832934f239e0fa49238ca497e318946408c8f17e23242534cc3d14d22fdc30285b5047a23b441582091246230c09092810ab61b44214868e97ef29a430285b5258929a66408c8f1922181c9f1476f93920d5688a932906fe30f40ea8617012218943b790e106aa1f6c1f18c4918ba310462f8c290a2a12844a18949115e23ac325864f0b5208f42678c4c86ab1e8c61e81d5278a185c1db8bf70c0a23b44a191b3269a12841aa44cf8416152404085ff093e133a250c71f0f661f921aac91d11f223b44a1890d198229a46148a6d0a2a1c7c82d87eb0fca1d7c10b878506aa462425086f4a69b339c82f934f0f660fa46aa87e5248f0f5c1ea871b207e1e6c3ca86cf1a6a17fa8d9cce51aae4e5c5bd87b30b52354c3f293d91a812fde69b8d0f1a7233343038bf6a1c31e8c61e8d2d1a22314c6a68d4f19b6182c1f18bf78f661c7c4d7c8ed12861f923b7d3290122189488a837f0ede26bc3ed83e317ee16d48d9937d074a4e1460d4bf78c4a30f46228c35188e2fc63d3871f0a2a1b6481d49af83aa1e8c61e93c50c2e4ca44d786050b6a20ac96288c3047a0824090855b0ab210a43c390cd0da21a3a4d7c7a3248e181c5fb88ed12864e445f8476f8ede0f8c9a6476fa65244541bf8c3d21c226bc3d180910c4a4f8c3b750e1a1c244543059366a1c34ca4870437f83aa185c1bf53c98a1212da1bfd3c50dd247e49e4844308621e6c1bf8381204a12dc2ff409183aa185c04885fca7d34e049248ad4a7cf24a447b86a8a7af19d49eb53e58752318a9f1c71f123a3ffc8e753e1a7924bd41bf838113ed4f3e3df93ce9b5736ac9efc34905454f76232849a912f09cc9cc47f98ff2225c21553db8cea1a4a9ecc71b0dbe4f5e2328daaa7ab13043af53d38f36166a9e8c625239d4f3e23286caa79b22c446253a5a74a1c643888c24a74b32f43898c1a9a1b343438c87111889343668687131869303660693a518294f2e104820d01da027a9e4d3c520661a4288ac1d5278a188c21d8695222a0254027820ca78f1ecc3f3500f90be403a9e2c7990cf64dc26cecd9d260941160609044a787140c25584dea783142431e53bf80ba017c0df4ff39fd23d643238ff2a77b4e741e953bb874a258a9dcc05f00ba06f2994c43f26514ede337871d0ded4ed63d687ab18cd4ca631085431ada4ca40ea85610bfe411428485c30c794ece1d58a08a7634ec45a185b319294ec62dd85af16814ebe1d48c6ea75b0d3c1ff53ab867203bc1b453a9a46206e29d3c71f10194e9638c8c84a7470f541eb807d27394e8659b85b118994e7e03d807d07ad4e761bf838100654e6e03d807904194e6619c82f6934b181c4d253979a321e8c6ab8d1b18ba145430383e312814e561d18992a70b1c7c28a9384a727105c25b53918e3e)))) (q (q (q (ReplayFast.packedGroup 6 0x4cb630585a9099a4f3496351c18e2a470297ec22703b9442e074910aa57709c4151517d897645f2954c4f922854a4e27685752285444607b805d0472444289bc07d0682034a828c4f3081e11427fcc223226d3c3e381934a9c1319dc3844a538c264bf251ac81321cd081610283af2525205e33e91a6840b081456e8a53102e179c4bc4817902e08161028a351a6352c44bf4a35875a28d2102ca530196031c31e897f1a623824787820514d604847fc85dd15813fe69dd8a7a9e1f34c4529897f0bce3e6a704cd3114a6169c06580c70c7a25fc02f805d037208f47048f9b04ae273c304864d11c63ffc86393bb14d538262f38a529a633fe44bf4a538196031c31e83ab12fe017c02e8a53037a34c47048f0f1ff3264ca5782049e1f16c49724e09a0a22b72698c05f00ba06f469889790b764b92698c05f00ba06f403085af25ca52bc95d8ff8927b1c5449e4a6383aa34c2529c023002e52840aa815700be0174a534a1b820614fc2bf4a158e0612da502c607265924fe31092a887570eac1d794a88af3298c28a8a40875725fc5298a1b0196031c31e86271c1225fc5298a1b0c4e032c063863d295216bc030805f00ba0eac7d58ded1dda15e449f93bb140915e650d85790b5e1f0c3688a15031e257250aca1b0c4e1774a3f8a1487571e9402f8a05296614f42bc8a151e1e17741d554b3a77641941cc90c8a953294c4bf94a9146a286ca58c6270409215e06f8856a8ff1814031805d2962250c4a488c111d6155ca3f864aa9631e9403180610fca1c6c36487c0a95f189c4bc54a994a625fca548205074229aaa56c43f23f152a61d094a49f37189c56e4e0980c6018402e8e0905763e6aa52c62714994eee030805f272b0e5c1ca8eec94a71ef452993bb146a29ac1d1939513254eee5299293074a0ec44b193958b8e5282949c3a914090eae1d5895c94a71ef44bf805f00ba008c00b94a514a628d450a85b5252625740aa92e4a527017c02e8023002e4a4a529d4a5272a52a402f805d14a606fc9dd4a5380be0174011801714a64eeaa55c157037952a61d89395a94a1ef453594a927724e52a54c05f00ba008c00b815702aa529e12b81bea94b1ef4a528a3514d60e8c2e88992a94b529450283ab0ba22572a52c3a5076217444b15293837e294e52981bc95e7170c9494ae380c6017c3cc8f2103660e3a563c5dd2941294e12b815692ff2b8c5798ac714a60e9c9ec897e9017202c3e351818fea0d8c3bb4c7d91824b1a563cac72302271c63e5181958e294c1d486e515e52b1e56380cb01921d0a576c34f08012b1e5768ac718fb2bcc571c3a914a52b1e63e820500c6018402f805d15c61c848c08df11de23e7c0c7857b12fe3a5c5634c7d80c6018463e54a3a59e1a52a50c43f238951fe2148513092d51be21f8a74a80315ac5538ac10b522bca99ac61728dd4a1604c9334a0c3185ca004a858fee2a12417c239105d3bee3038efa9f131844a3f499d8c2e3e22401c057100524263fb9060913b015c94240038312267481489090022000c44e4e8b80e63a2a8efd1df0121527e3258a950fd1527623285d10935526e1b0835b01a552661be838ea4af0cfc92b51bf8bb246fa26cc4d90ee9525ea4b8d570e2a346aa4bc70f0e22347249fc93f25015256190831f06b60beaa49c0cd019e1d02a48c07900fe1392a47c7930f2a047a075c0eb013d523633c84370d1d001606d8004a7534ea410354858c2e52129ffc7a727fd522e33d82890d210a0614082faa913083c105810f2485521e0288154a90b4364a1c8032a90708ac10341d1806607449d154818a96109a4a0c627128150c61499430a8f3083c105813528f10c2616d8308a8ff18bc43953a1a742314aa3ec4370a8a159aa3dc72d0e112aee3df8abaa8f301ec019547780f601f41ec4d119a2234b43038d0e9a2318143058d10a8a701fca29547584720f52a39c5030c7951c63028652a8df04d40e9820ca8db0b6c37c4f8983a63e22a35d1290bf951a619c833f0e11519e33b90010e5a519692a8708a8c70ce417a54298cee1a44a14946180a61a3a94ec6db2539517e13982f897ef1e6413a8bf6a8bb0e9ca2dc3ad18e14b969728197030a36d2a2cc2db2009515e1d38cdaa8ab08bc08a8174a32700b48c95453882e00caa28c16500122252a27c363064151362da8b60a1a70f748695433a866305aa25c7a72199512637982de9807017c11a8119180605f2a23c79b071d504e3f4905f282524163d18904a7ff1ec49ff5445a78217faa21c34b0e8951062bd8e8aa85f19dc8ee870d04e650baa1fc3df218550f625784dea87712d48ee54398c2e15440e99439279217faa1cc617237a17ec25b81d32049073e0e785faa863402ca139430a86f1c6418848f991f21bdaa1ad42f23b950ce63f82db195550c609a838ea29b4534348542f8e1a1cc417a542d8d221e6433c867b072250ae09a8032a85319dc38690dd0d21509e1bd837d0065509611b81bea84715248de54219f7a380c15b8f90a83f36e42bd8e0aa83b50747c182d11bd9507615c82bf1bf9506e1a482a494bb29741c8837b0065072e0e58206a3bf18748ef541982e208ea126c24d0475505e09e8392a82b1c549a9c7a326a5504e3d78ce0a823073c2ff540f90fa25126ffcdff05a60b3c15e8dde980b1874602540d8222) (ReplayFast.packedGroup 6 0x476c3e88af706d6161446582630c2e0eea465c9971ada2b142db807900f6232c1038a450482274a465cd6d004201e40158027003200a40a888cb02a9291603c807b040e3aac09389d28b0b35b403f807b0bd216142c386009197185ca3c436b9ada25f43e891db15ee01fc03d836b0c4a54521b5c7d1162a2bf48ed83bb0c2a2a94388861713a62bdc56287a106d614f4570846516124d3c4a19507148a28021ddc0c5018201fc03d946a86d72bdc56286050f42113406280c1154a1c44465863d08ca2c243d7866f0e4e4d3c4a188fb123223b437b836b077651dc54548cb8c0a1e8403f807b0c024ae43cd854913a651dc5708a8b0b521ec41f088cb0af91f4657e80c500561b443e892c908d13a5615f82d11d5d23e63ca87990d8921b618482db11f221b2748ce951d21395672a8f1903ce3a7a52bc4f314ad2bf61698afc9d3310eca484e5783ce395a706c7f50ef92bf63688e9915fa4d0c014939f219e38329a1c97d018a030c0608021016e005495689dd0e821b2257ece99268601f403d86d102462bf41ec5343a68602dc00c9095148b1b449569213148a2c6a9a1c97d018602dc00c86d1212a0da4a7d93430245510e8fe80149d331b44a8f95212886546a72ece5d1d31510e091952312fa02dc00c9095268700a48fe8019052a030c15280c52426510c5378b151472280458482850e4e4d0aa91c07900fa0c72a8dd5212a3e030c060807d00f61b449788afd95fa1e54a8d5521aa3e030c01486d10546383606180c100fa01ec98992f095fb030c4be80c50e8a00a41528e0d0d3e2bf2a8fc07900fa4e7c18e80149f833e1c34f8fc0a6271e54989551d8c7a18442ff551b931a2c2257ec0c3018a030403e807b15fa1d0c3a295190f324bc4a7d4afd818600a4152807f1bce01f46ee8df10d361c2c57e551980fe01f43864ddd9bba1bcc6f85517a14a114aa7dd39f29f547f603e807b23f954563138ae12a2715243004e0d9c1a1a746f252cf8c3e111496791e4aa231c4430788eca96b00bc2a791910bf352d42fc4beb97d618145fd42ebaa1e0bac9de550f8066076c9d1550d85de0e040ed83d8a5d70bbc975831f2a1703bc04e55098cf60a248f2550787ce541630488ecaa07191c10c8248aa0340c420354ff8a16448aa7ecb8f0a2a2de2a7dd2ad002932661d48c98a9f30ea463345a588f21692a7bc3af18d527261d789c8a9eb11842d050b985ce0f4a125d0e72172092aa79c727172d53c63038b6e89b7096c33240dd89b6463a044c0dd20a2130404454ef954e2b72a76cd270b762dfaa75c5b50b722e2aa74cbeb02522edaa73d2570ee9539629a877ca9c70e8467047358e6a1ddaa70c7b307d60f8495754df8cfa1c229c1c7b72705537646e93170eed536e5fe84b6a9b30a8c13d838ca5f7464497d85f886130f7c18454d782720e3aa6ac0490145534e1bd838ca9a30a3c93452578a22495a99cc4b32671533e2888509231551d61199474a99b184c3f050c98f6243243f440eb8a7a1ec486386270b524322020c04101d5532e1f58371078d532617783d707a61e642fa870ca9871444a61547b8f421e8c59f53778cfa51ea8b9c6210acd14b629691729c8f07a40f08e469fb30d1c1514fd7842e039c4144fa3868a0bea3bfc70f0efe23fc37a93770f0242c23bfc947122e1dfc3f34f999f320b3c16482bd1eb93e667cc82af05823e127cccf69056a3d8a753c7a10c1a23b2750cea11f423f5c3518fe69d433a847cc869b1f453a8634f869d1fb13a6674c8e2e9d273a4c7124e999d4e078c74c4e939d26078c7505379808a4de2a63cce7074232b24eec9dd01a5531615b8e6aa9870d2c3a054c1831606740d08db4a97f041c0b2427f84fe0bd208ec23107a20472a5ec6b5054952ee20784f308a54e4e27f9392a973127c2fc54b7810a2cda1e4c371079152d611981dca96708dc0bd4fa5832a08f45288fa492a72b2c4a954b180ea01cc72453e7842a441c0b14e3d872a38f29c8cb430c4e2d0284ec27906820a8a0bac10d213a05d29c0d2bb008a02f484a528f8a0e10742344c3f882e4f2261dc4fd09e2192a61bc4b323212cbe086817891bb0d2415446cf8f7e119436748d989d6146246bd427006604c41c747d398361f4c1d48c408fa71f4460d86d118761b5c36a8c41187e412461b87ed0f9a1f4c80b87910b4e176c2f38c3923f230d4597862708fe14f40ae924f27ed223e0a285dd0ac910963cb85fb0bfe10949e4488da51e1fa2403c14b240919063208b350b6a2cc23c7cc4918a616dc59b46418b7616e4621456d8f2a0e3225ec8f7128d104e25a85f887df0d0c1fa43bf8a9a16821dcc25707fd0a5e1f088ec84df19bc38f87a70f3e0ea440393e7130e4e44112826f0eba243448788fb11ea292c37b86a70d520cbc2b8829707720b6c1f783bf11190ee61978225082623b41dc888e882715c427a86410c5a23641dfd0a520a109be3d3871f0cde201c4c39391044a4f9c1d4879f06a60d4415a86a911e623d447d890f14961bdc9c084f50c8609bc3c7856d082618b446b88dd1122229c1f784a3077212f4476426f877e09bc447c88f21ad4f9e337871f0f4e492c3e382b527cd52be15a875ca9531c7c3d3840307d2261c98fc94710124c7aa53c7f508092ebe5d786f4a8ff014ca2953cd91ca250c325874f0fc9)) (q (ReplayFast.packedGroup 6 0x12a245dc0e709d612249268afd117608541098e1d1c3e06bc71a914511724294828856b246122ee57e817f0912493457b80e709d619248a288bb10b2092257ecafd1c6e12249268e2d01ea039c2758491212a38d400d91451172429482892930ad6387411b817695fb122492680e709d6191c28b88b9214a2bf48284da3a14a41442b58da3042a084c70e92311c3d368e6de805b00ee13ac0738895116a124407384eb1c6a368c8a24dbd86460c94193832b1c4e389471d82792979368e244924c9b43114c34f8e389b3f0b2471c4d9989e238ea6cbce2317ab0b147144bd381ea38a423e82c51c712aa627c8aa91c6d2c3e5878b2b856a3892587c1671c760d2435a927309930b047114167961e443470e8bd31c522cac0bf82b51c4a0cac27d80f3091238b48a1889f1146429485690291172059c1cb909d1c56389c115834720fa0a8c711826505fe43ec86b416780ba059c0b4923b04220884111807b1c5638dc1a3911101a638cc28484c922152f4e58784fb091238b48a188a320522f4c0bf8bd5072e2b825eac16904422b825e9d0311c463cdc1578e24965703cc84a80f3091238b458784fb00ba007c0228e23055a38942488e35091e450c719889f214a1d4c07490ad1172146428d84b9143e190c71b822d0a124f2489b86ef2466389a58ec7e31c6d2c3e2b58b1d1c3a08a45874b1d8aea2bda587c0f30356458c0bb4afd8ae22bde2488e3495e323542df4ae7859e38a415e82c91c4a41ec7114ae187ee38aa56dc0e90eb2146a567c0d306922b2615c8e24957f124471c4ab38e061d12556c48f1c65135626a9392955313cc2768e311c6601fc88840ff9c4203fc10b91511c552a9636086b31c4a2a7e15c8e38952f0b346ca4a9195222a4e15e8e38952311f47178075066a1a8c27d910d1c421224716840b00b2123c2488e331c6a114c07390a5117242a48a282190426287c358ce370bea387a356c6b10d592a3e67b85b719fd1e3e3c78dc9031e3b6a3c7c1a31fc11906320878e94a316643ce4a33946629445d08129173529460928127181d28ce5988b1d02562caa0e7c617039d28a631184de944749347624a1f89923b242618e328993132425d8e30943308542ba816893df13b497f41038206200a4e6c4f11399022e06b808a93d712ec46c86f313cf22dc45384a493af01440ab48d9897623624e6c0e30a3643b487349c1855649fc18f49bb83b24c42008c81f113a004422849b5936a3d8c1698dd0936b0b1c1648dee93634e5477f49ad935a26c46cc82b91b2d26c615f82d11cc526b673b94c51b35206e40d8dc51b990ace15982bf1bb526a61dd80d29337368c4cd8da9056e3aca4d0c11b03b9266e74a82b91b41258630294f092b351a4465c7310eed1f4e5288fa51b3d1f46235868e8057052c015436b88761a5a015c621273500862c28079004e006403d8021005635b494c815680571f4c12b8021004e00646b6815680430dac3cf807f00f6232c11e8d6d15fa008457b92ad0fa22a944d6899b12c2152430086251342256450c8a230b6a00aa4acc07f00f6152430086250fea1f446b6836b0f3e1b444d489590b6a279ca83905b1286144c92791ce93531f446b6836b0f3e2ab45498ae113dd25666b68958934335b44d889591375266e4d083e5133526864d083e713ad25861b5823d1ada2bf457b8021255a2a944d689a912c21f444da89cd143d26d66b689ad136a27044e68aa893831e7c09589c1254e2a424dacd6d136a27363138958938304ac9048acd15c227aa4b0ca23155a2b2454989bb13de14f4095904f12c125663cf802ba58a181c3028a8e80432bf43e9836b12fa25645198261153e2c3c3888d6d157e182c11e879f15e216d40108adb0a7a095c4e683e51d69008654f8b0f0e2235b455f860b004201fc0158019005201ec2a494850c02273431283e52589256657e897d1ada0314061802100fe00ac00c802900f61b449558af712b243642a494850c061d04300862527ae0dac3698a2915662b9c4e085b50f4e4f341f28ea692b32bdc57e92ab06d61b4c6b6823d0f3e26a44ac8a2915662b3c5738a970a7a181428a8653247e2f4c473495995ee2bf49558958962b181c9d349a9935216ac2da8ac893532aa42d78aac92b319d44be8d6d06d6031406180c100fe01ec3688741077618f430186170c021a3c29d87930f3610a43629477089a25643e2879f11da233412a8aa9155a1eac313857c92b326a41f28958935326841ee89a895fb18543e9826107752bde13087d295c3474c4b04aa5a5221f4a506c5150ca525861f18085025607e2465c07900f6081c1b58d6d12c226b44be88cb134228b472c8aa50de21bcc3cf87a7255a275c1f382db11da28344a18bd5273d26c66b689b100f616ac2da89b51f1226ea4b0cd6d00f201ec10380c5018625f44b08a33161e273455f8e59154a04ac5704533825614ca570c6f30e8214ca3e9c5850fa526b64d6860d0c1e18245478e73155926b64d8860b0c0a26b473989ba954b01fc03c807b1cbe2a9479181e91c9d2a9603f807900f6397c74d499b87c6266a545c61f088a5242522c43f263915a630c85d50ad1258636c836a92b30dac36c8a328fa71f4c1b548cb875e0daa3e9c7d312c20e944b347d387624eca3e8cdbd1e6a1f4a2c2d1fd12b10dae06080b715fa) (ReplayFast.packedGroup 6 0x38b471a869d0c9238ec49686b71c5e0074712805904221294947856b113602d446d863b0c5a38da44dc6b71c5e107400e8e2506660cb47158e27046208e478144a5943238cc00e8e2500b208440668e31143e103428b88b9116e22d444d88a7112a45f4252832d064e388c3778e271c5209cc18982f68ff71fec00e829b1c491fee35b8e2f003a38944db87fb106338b42378dc88ff71fec00e8e2500b20844872880f053a20c444a80730012387c0b1822f1c3926de35b8e2f003a389423c8dc8925b01d403b8e27156638c235bca191c66007471280590422033c06684ed125a387411a822f046e08a47158e1f1c6e3884199807301ce42a48528a931b2a3cdc3a389b70ae238d435b8e3b1d161a643a14e8b88a60afc2058e39090a38b235bca191c662a4c6ca801d1c4a01644968e1d0452388407384ed045e387c0398211046a38ac19990a91022429435b86a321ce001c22949b7803a38944968e1d046a38ac1998211045e387c0398a191c6608a471080e7046e38dc02c8f370e8e13b485490a5019e03344db4a93943238cc276892d1c3a08bc70f80730422007471280590452388407382351c560ccc85490a5046e38dc06780cd1e6e1d1c55f8e350ae226de22b926b0d321d0c71d492d943238cc276801d1c4a016410889b71c6a24b471080e7152615ec71b8239046638ac70f923b06660e7403990a9100642940c48d95157f12442438e3921de38b2549ca191c6624b471080e709da2a4c71582311c3e2afc0c58e8a957f2afc50c8e33125a38845498e2b047238dc32384ed01ce000c6ca89b71c6a007471280cf066a0cb471d8e27090e115c71690a51172145c28d8a1f0e8e3c3a55fca931c5608c470f8073047238dc50c8e33125a388427680e7003a38940c5829b28812a4e50c8e33125a388427680e7000636544db8e35003a3894199896b0d3e2afa496ca191c6613b400e8e2502ce089c116822b1b2a387c71b8e2b01c615ec49649b7943238cc276801d1c4a15d44db8e2102ce089c1158d951c3e38ac071892c936f2864719821101ce19240c69107136d286600e8e2522d22a4a4dbc18d003a389450c89b71fc145a6875848f1b2943ae00e8e58a0df0c4c3b8502b857e38927f0c39d1c553f5e07280e11b3f38840798d94936f084411a82310472387491d92d51c6d1b060c78d9482bf062c710401d803a387411a82371c5638dc7f08b0e803b02ec06682a3003a057c0bf90950d6e36520afd09d1c4e01d406682a30552015c05d902b01e638844db847d0d8211ec23b815f1c7238ec71a8e331c560cc4278874f01ce19248b48fd6936f033415182711c460aa44db8e2f019a0a8c815909d1c4e01d41388e23042238ec27d83311b3e03cc7108491091e38d4719857501ce0042815cd95019a0a8c138910a82d340ac0b44fe1819a4aec1548e23136f1ad46cf48058452068471047fb9c6a06440cf82291c411ade0ce8e2104521a060c78e1c8b0715ec22b448d872e38aa13cc2d11b290996189836882bf1b0435c815f1c72365413882cb1c45057e1a38029003a03cc84a815f1c5e11ec23189b682bf00740798e21212a09e47138e3b066201d413883470d0200b434c844d09f6057c22b82651c3a08d439e91630d6e123c8378e330b06039c71b82191fc109960bf80f31c42056c10a889d01ce1234719415f805a15ac8b18e1d02be15ec11c8e3682bf388c70e85751c6a15ec71b82650052009406985030a1238cc718815f21d636520afc40f00b600dc8518805113e057c3fd51d38a1e11a28b1c23502f945162848e36a22349fc885c2c71c454406071819d2a0543ee23e8e38807f00fc20584ed00b622e485292932286114c70e856b0ae21a6471b82ab046e389c03a82690ffa04040be50ed9c72191c56d50eb85922afa86bc40f08a539ce1cb8e1c81e7059c0798e3905920b3c711907b1c512c3e3f18e3a91271f8c715445588f638ba0b3ce25152603ce079847d1c5e059c86b8e3b1c562c3c7148489067e457c2488e2d1c6a43ac7128395221a38742ba8221112620ec4528455228613a473950eb8d6a270286cc4891c59435e1fb8b0f1c51413e1678e28912715d40c981688e5711ec71a465d81a203343f18e370c7a18fc32e86591c4238d40c6824881d30d047138075067638a41a48e3b00ae0c8c07484f10ea620a44108893107a1cac37987e31c6238dc2fa8e1f2476404e1e181c892d7088402b839d001642a485b885d001e0a7a005c009001625aa7c4cf8901d201d41918fe18ad61a642328e2f00b643aa7c4ce3b09f611947174f6381ea0b1c6ca4f3789de404a79ace3301ee3c8e23a8f199b2a3bfe1688e389d9308e4381951c9d8b03d4714847d1d6b0b3c71c4eaf8fe61df2755c6ef05f53a7e45c88b5106a514274dc07f004238c471c848f1c663a5623e88a91c5d39ce34c869f0e861d9c71c4e6380ba03d40694329842e0ca444a4e5f80ea0cbc8544aa589da13ac27784f11c5e38c471b8e3b00fe4a3c92b8aa51c51396615d8e249b930afc71c4dc5864e0cb471491011c4d368e1a4833f1c4a22ee15a8e288833106491c48a981ce103c02d84eb00ee017445d8e291b7a368c45488b92152085c10c8215042638ac71b8e1d1c3e04546e289ef1c6a06bc86f4dc580f613ac3a387531c76454491b8afd8dde))) (q (q (ReplayFast.packedGroup 6 0x38ca009c023004e007471d801301aa038c0698e330a062c7212fc6ef066a389a009ce3b022a387c10e80371c4a0164039800704be0b8c41390a910c242941ae856b07b638bc3518459002620921edc59516390d7658e80371c4a016408a8e1f00e6001c10e82e3215242944138861005e45bc71786a3072a0cce89e829e85c7045c08a84fd09f613dc71b8e2f1c621644947425f9c7600dc7128059022a008c013801d0d320b8c3df817b0666097c27484fd09e238dc71985230c79097e71d8e1f043a01cc00380b510b21f8c71b94cf02fe08740118027003a034c31e863f04be09247104333822a387c1f480371c4a045c003802d066a389c1ca833285c738ec08a8e1f043a0fa401b8e2500b201cc08c8117000e0404016879d0cfa0cd4713826b07860f6c17186f31c62129c1ae80b4894f00bc0118027003a13a427884b721f238ca1edc10110d20d7642081c8866b0f5417d4333843a0fa402c807305ae0f0c77383db1962217439490a8864f209c448913486471af4361879c84f312a41db8eaa800f0c8c01682a3000d099e00e8ff902c605ac71b856b0aea18f471a865b02bd02ce71980fd01ee09e471440af805a0a92056c71b23b900de01682a2800f0c8c0118027005a00747128335064e0cb471d8e291c4e00dc00382f706ba1d02003ce25065a389c1998e2b015a0f4401780270046006c9ce8037066a38ec0168701000e38dc057854d15a2165c08f40af8aa23b22003ce25065a389c19a8e3b0e0638c437783331c5602b41e88e1f076e0c9c714801d004e0c8c01b8e631b2a008c92d8e21116a38cc0598101268220fc4228811115612a42538007081e4934717846d0b7a38d2056ce25064e38a400e8027064600dc1998e2b0046034c1968e27005a0d8482040379c4a0ccc7158323003a0fd419a8e3b0a1638c42878e2f081e144471b8023116a38cc1968e27064e38a41998e2b016602bc0568101005e006c01383b7273a0f4470f9341107e211485288ab09524bcc3778e2d2606388c13387fd006e36542448da0916b0cd471d801d0a0a371237fc50b0dfe499a44ece2d08de3bfa359c4f10a2638c450f889b0de610344f3462d89e213ec27b8e331c5e38c403f89128b1713c419b90a88a3b0ce4837403f9c5e147434c869b0d4638e4712849124fe38d4711803f0e4224d228ec647043238bc20584ed08a6228c85288db117224d43a78e39092238d42b8862c865338b4717840b09da016c03f80e3003a14241948e3b0a3a38842c5805d01ea398c87e88a1067a38947138e2b0d46085ca8b8e5e8b1701fc28483291c7614747108e2f1c5a36542c586990d464c5c712458b89da038c0ce8ebc8a3b007407980f90a3a3652194c5091c5e38b4289801d067e398c6ca8497092a0ca471080f90a3b43f472c43298ece0074284833f1cc6365427680e306521a6475e817f03123874197c58b29650ca601c840b09da016c071930b203e389c7158075042e0cbc8548821102243940bf81891c3a444486f8e2502024b420cfc8e1114a38b432480e301fe38bc02d84ed13de102c8a187470ea6114c2b88e3b0d3238dc985901f1c4e38ac03a82170652214c88d40ff8c9203fc71b84ef043224d456d87531c7238ec359928f0ad618b207fce2d0c92147423e80ff1b2a38ec01c819f0ea6273228ec64901c638e43ac8adb0a3a13c425c8e3b1ace1a3a07fc649047a038c2898063069e11f42378d951c5a067c8728813102a216445e889b00fe03fc124489b81c6144c7188a1f09d6145a407c50f003a0cfc731802121f5201619f90c08b7b037c0cf90e6844b13ec02d833100ea16f4112872b1c5516f627d833100ea226c40286a30b79201603a833109f6016c0718829114a2254407801d1009226e02d80e31052229444a880f003a1a64402c9070b06115c0038e1d0ad6439c0bf817a8e57038c1fb8e210432423c88044a586760da428484a51c62428c44f88a70d6e24bc71346b78626442a28dc3312891129634c84a51b2a146c2ded1111c49146e3fd84a5803a03cc7108e9b115238c428490fd1cc6389419f86a31c75115644e8450845b13c411641e5803a0c8c19581e4845b085402b80e30c921d3c74f851a83cb398c714416790c23b9a00eca191c66038c35b8e2f003a38940b384ef1c6e08dc11c8233045a38747158e1f1c420e740f28d95031224e415f90291c72204c44d4247a1ca38b20f2c6b71c5e1cac00e8e25143238cc0b384ef1c6e08e471582371c3a0e741168e21046648ec0718649031a4f9a0b3ca191c66038c00e8e25042212940b38e2121d6365445a88051c5608d411882391c3a387c91d8e370c8e062c22a8e350ae6091c40f816503ca0cd441d88bd11aa24d428b85bf0b7a1c5475387a7222d11568758d950d6e1152402ca191c66038c25290eb1b2a22d40b38e210d6e38bc00e8e2500b2084419980b510b224b470e82371c6e191c124847b100a38d2496c01d1c4a016450c8e3301c622d410883332152217435b8e2f073a0a7c007847b100622de0c68e34916b286471980e30d6e38bc00e8e2500e602b470f822f046208cc70e8e2b1c6e25ac2b9872a913743942378e2c82cf007471281670ff70aec6ca40e381c6039c6cf44a58d321adc7178a191c66007471280cf019a1fec6ca80f31c4211f4238847b1c72) (ReplayFast.packedGroup 6 0x36540c880e1016202a40b29089048d038613c80ff1c6611dc6ca801308ea38e470e8023004e00741168e3704460c8c06a80e101a638a419d902a845b03fc719827902c6004c70e8023004e00741168e2906bb455407e8e2b21fa0e74712422d81fe38cc23b8f2281ff00bc13c84690026387401180270a26038c2368e370b0e03fc6ca8191045a02c410a8221043638847158e1f24b638a478c846f1c5a439440a88bd06ba14642fa8a1e86bb1d1c3a9901f1c7508b6017827908d211b471b8587002603fc6ca819101c615ac70e810102ca0c8c814881306ba43944188e2481ff00bc13c846908da38dc2c38e350ad6004c70e8007020203cc23e84710a6e388471c8e2d042a192411681651c7620ec40788bd11c238a407f889a88db038c289802f04f211a42a6856b0026387402b80070202189411184ef06463654079847d08f614dc7108e391c6a167c331881f1d3e24d432287bd03e21b4c57a4323805e09e4234856b0026387400381010646059427b881e8647004c340427982c6004c70e802d01a20a940cfc3991c49058e0098e1d00ae001c080816309d2143428385010a1e38dc7188e331c76088c03b80e3105242dc45e85731c6a11b423c8e2d1c721d3c46c41638026058c8148813033e365413c8e25064638a4251819108f23bfa251cfd721ca2272123c47308d6091a1aec02d09e24cfc71d4323805a00741ae833b0c5a128a13cc19f1b2a058c8148813056e09e471480a906b9067e0b1883b117a03cc23b847108f638847198e2d1c6a192444d819f1c520d744078d9884f3004c15f8e3908f211bc123c191048d058e0098e1d0be638ac0b180b1042a0d747108e2901e6365413c83470645058e0098e1d0202058c29b86c08be7004c70e81010046088475b81630ad614dc6ca8191031211cc23c8e211c6638e4552835d0b230b44714453781e611ec45b8e2086bb004c70e8057000e04040178537067e0cec19e83391c7638947158e27044201d41ae90a901c638cc23984751c721a74773886108ee20e46ca819122f515de41b8ee68a6f004c70e80070202008c013801d01a6398c06a80f91b2a38840c4821502c6200c27bd029000228d2191c0131c3a00b4111821b1c6e387c2f9811b06460a92251d2411c750f160098e7286bb20d442e816b21ee3b9a19ac843112245d2009c013066a368c71d433580260d74714833d06720cec7158e271c4a0cd442d83c50d320e5477343c5866a216c009835d1c520cec712833d1c560ce471383c51c5e0e5449343c580260d747148115067a38ac08b80d1005e11a42c88b1c866b045470f801306ba38a419e8e2b0672389c1e1833502020ef641e81c886bb2a5c00982b51c4a0d1c07993ac866b004c06881151c3e008c0138213043a388471580f324b60d1c6ca8e2904f30adc7124013804e007400980371c4a0ad4714821f9cc61fea009c0371c4a016408a8e1f00e6001c0808d5b09d20cd40098e2704f238bc29b8e3b0a22142c71b8e31043e103c05a90a91052210485288ab2682071c1ae90510952128c1de83c50d421a9427b45379c4e2a443fd4279806e389419a80131c4e13a402c81151c3e01cc003850d0a0e143c71b8e311c76087c41488ab04f224c227bc5770de2440a19ac1150232038c719850309fe1802009c0371c4a045470f80130426097e71080f30ff5004e27480131c5600dc7128059022a387c0398007016a209c85488291082237c85288ab04be38ec19a85070a1213fc7178e371c661a8c1ae840b1c5a0ad471484f70dde45fc71c84890e56365227bc101005a0bec27ac3b703910d762748452866b045470f8073000e13a401b8e2500b202d442088291156097c71d90a9214a04040168e31066a0bec1db934106b90cd671884e900e6001c02c882911561bbc19a435d9c6e143471786a321ad0cd627484a904f3103c2068e2f1c5a11c42378dc91b29097e2748101005a143c288850b1c5e38dc7189341081e09e2009c0371c4a016408a8e1f00e6045c0038101005a0fa410e801305c60d74420833509d2143c288850b105238bc71b8e3111564d0420783c304be12a219ac013006e389408c8117004e0cd43568e39094f007415c82bf1c52398c6ca4335804e008c00e80d306ba210400982e3022a387c10e83e9006e389408c8117020200bc01684f5094e38c427b83352026389a253c02f002614dc2538e2f05c6045470f8073000e087401b8e2500b2045c08c80270046007406984f5105222ac2078afd0e8914de00982e3022a387c0398007043a00dc7128059005e045c08c80270046007406984f5105222ac1ae884107d204040168e370a6e38c49a083c31c4e0cd438086ef0f3a12a42078e2f0b32474a29bce1f09ee13f625b86150bf513de02c86ef0e06447471344f589ee38dc27c84f51c5e38c48e986ff14a113de00e84a71c5e13b471984f709e638c227bc7430a5e14dc6b3879d0b2e18f2253c59523a50d7600982e3022a387c10e80371c4a01640398119022e001c0118027003a02d427480d306ba38dc25384ed09d638bc71885950d764a3a253c013022a387c10e8073000e00dc712805905c602d40138023003a13a4069835d1c6e38cc88980f708b338a41edc2b71b290d7627784f91c6638bc07e8f351c510b8e0118027003a035407180d30a0a)) (q (ReplayFast.packedGroup 6 0x38ea074c48f1c6603cc710801d101e038471788a91c6102ce2448e2d091e38cc0798e2108fa38bc01f88a91c6e0ca471840a7955a02cc0538e29091203fc0748e370b2a0ca207fc0f31c423a5471840e9814e38a40798e211d3600740708e3b08fa029c71484891c5a03cc01f8e2081c3142c19f8e628167000c00e817c8163388410c82130d61029e05380af88fa38ba053d0d909222cac6de80f31c4238d420584ed01c606840548e1d014e1322054c2150aea1152053c00301e6388400e907d1c564c5495d909d02fa085c35a8f891c4d00de27690e8802703cc71084ed0a1614447188e37115243b2005c6770d29001e07e8804800702a471780af1c3e000c27c84f301c238da001c0af1c3e004c70e80070202008c013801d001638dc0af80a7016238ec074851101a6000c7199245224203dc7108e291b2a062496d4003816238ec01b8e25001638dc011802700063884079925708b1000e05380b11c7603a40058e370166057c01b8e25015238bc0098e1d00ae001c08082150006207c8548d95031a429407f40b1801638dc05380b302be02bc70f80a91c5e004c70e80070202006c0118027003a02c471491211c66058c71082150006365473180f50a124254718817f00ee207a0b1c0a7001638dc0588e2902be004c70e80371c4a02cc00380a91c5e1a8c4b58ae0816300dc59540a782be00dc71280a91c5e004c70e8007014e058c71d86a312d638ac19e88ba814f03440af80371c4a002c71b80a91c5e004c70e8101014e038c7eb8e331c5202c419f833902d638ec71388390d46059a0b1c15f006e38940098e1d000e04041a583451c56389c110839d2211057e01b8e25001638dc0548e2f02be038c7eb80b31c6638a406880b1067e0ce471d8e270d463b9c36681c882bf004c70e80371c4a057c10a825e82bf004c70e80371c4a0e640548e2f002638742ba8e350ad6002c71b80070202058c0c88e3b01d2067c0af8802832300dc71280a91c5e004c70e8057000e1a8c0c890a9214a21741994163801638dc0578e1f02c6087c71480bd006e38940098e1d000e040400d880302fe0adc84a8d94843f00dc71280a91c5e004c70e8057000e0cfc19c8e3b1c4e1a8c03a90851dcd00de0058e37006e0d0471383491c7601d4003833b1c523f5c0098e1d00ae0d1c7158221105222ac0e4c0af1c3e02a471785f5125e38c20cfc51124dd06460058e37015e387c0b1c07701c317d471840b38046009c00e80d501c6034c2818e32801700b40058e251fb2002c712802d1c560f140708fd71c520cec05986990549038671580a91c5e04040098e1d078a3fe441a800b1c4a088c2bd8057000e42dc72f8e27068203a4587400b81c20ad471480a91c5e058c71d86a30322004c70e82230af6001c08080b3001642da0c8c0a91c5e004c70e810106720cf47138e2b073a15dc7fc4163856a38a40098e1d044602a4717857b000e040419f82e301d242dc0b1839d15c23882074c0af1c3e00b403a80771c4e03a47184163856a38a419f82e30026387411180a91c5e15ec00381010316207a07fcabf1c6903a638181db05f502be0748e2b02c638a40c880af1c4a02a471780ff01d238ac0b18e29032200747eb80131c3a086c0398057000e0404410883d09ea0fd2074c1631c5202bc71280131c3a0e74074416382c638ec0578e25004e007419f82e3043e058c71d80131c3a086c03980a91c5e015c00384e90a1614444148e311c6e2294207857b08a103fe55483da81d306447eb81631c7602bc71280131c3a086c03980a91c5e015c003802d033e208407480ff114e389c1db82fb0dde1c0c718840f0951067e0548e2f0046009c00e84e909da034c71980f707b506460b18e3b015e38940098e1d043604041a583451c56389c1e183350391058e0578e251176058c0548e2f015e38940098e1d0436040419c833d1c4e38ac1e1839d124e0ef442d4163815238bc0578e250d46004c70e8163073202ca0b1c0131c3a02bc7128399015238bc27d80131c3a086c003807300ae20a4452882710c202bc71286a3066502ce0548e2f002638740808023004e007406a80e301a638cc28184ff1c6e247c71840af805a02cc0578fd725d238a2057c0b302c6004c70e80af06820d1c7138e2b072e03a2057c0b3015d058e0548e2f005a13eca0d8e3a816700b47ec80b2816b154408f40b3805a02cc7eb80b4816700b405980b5a19e38a2059c0131c3a1a6471580b31c721ad471d83c500ae02a471784fb0436001c039889510a6040485b856b016a15d471a857b1c6e00b40748e2701fe0edc17a90f505fa533c0548e2f09f6004c70e821b00e6015c003801d06b21d4c31e86591c6503fe0098e1d00e6086c00380571e5903a60098e1d00e6086c0038057064d02d610d80e90cba38ca059ce2b038602a471780130046009c00e86d101fe0d2405a84e909da02cc06940b5802602a40e186d101fe0d241718e1d043601cc7178057000e040405a9029078a3fe471b851104cd03fea4788f90d8a1e5c08f40e180260e6470e40a982c6004c70e819f01c23654054802d0d72433c2c88e3881c3058c0098e1d091a02a40118027003a118c23e8ec51c72034c19e8347159238a2058c0131c3a008c013801d06b902a60098e1d020200bc13c84690ad603fc719847308ee) (q (ReplayFast.packedGroup 6 0x16462a491d68b171d6c3218b7a8b0f243c47a93828aef1bac624855f8752307229bc1630f2e30da28dc7a30c0a16dc094851b0f46181409488788a371e348e1450786be529a229d1330e19111e22984468a07182c85944f78eba242c7ff87ea89eb1dac3f044f38a8612cc97d856681ff19dc0b1800b14fa09cc025831701fd13b635a88dc89930f9c1f08c32894f1e8475f44a586062a9c4c944a381da0282246c6e9234911ee027804b041911ce03b8a56848f0b6c123446f8dee3c7c1e3446d80920272132c26524160e42234c5510a9e402a22cd4270f39115e2e8886688a70af44da4447936a0aec1578dd8882b07548c2926104150be601882f505f20d14976440985de0c7a159c5150eb5060630287a11056470c96288cf03010ac61598fb51ede0ac470d42b3856637c41658f6487b737b43238de8878b37343238e1887871fd41b1877c877b1cc48a0439d8d261e641c8435d888e4b7a1acc6750dbe1dba19ac7df09cd0cce33f84670d890ca62328f7c864f186433543238c1a049c8e1430598be314c28a8c4086074b8c18185b90b76347a17fd4eb29d902be0578e771cc20bfc73a4303a5c634f497185b71a49065e1818e8d032e36ca181c185031e369217dc2fb171e2e042d48b8885f70bec9f08b7c85f716d455542e385c63b740c78dca85c706740c58db6853f0ebc5a44279a33a19bc47e426b99461b4c6544269a9821e3a133c5c723d1099621b844b0abe297212fc3e70e323422124c3e70e3202143079322848f1c3c9db422d887e15943cb91f8844b1e448e4421f8e3638220f2c2f313ee45820e4c6e32301067e16d837107d60f7c1e3419b825e48aa0c8d403037106368ea906128ea4f020c4c2390c7905de00d8135279505ae177870c82cf05349ae91f682c712cc386415fa6ca25fa07fc09b017a03c481e82f681e72fac30686091a5903a63ef84df09ca03c404d40e38e2e1c74337886c81c34b940c981a3033502ce1a59258816303bc025809f215e188c8dc8368815f02bc7db83031ed102be18283011ecd02a63ef820e807f08c4a41401d8c2a139a009c73b0e86142c38640038006365472c8013003a41ec7b18e22803b00747144037835a05da009c013003b000c54b4013800636547148ae71c72004c01b8e250d724442009c03f00260074030833b13b9029e19c8264802738bc01f80a906c62b9c00984e901a2032c0628e39003a270435a8e3b015e38cc8898e37014e38841fb8892814f000c6ca80df033a3af405340af81522b9c71c80031b2a129471b82250d6e389a054cae701a238e41b480031b2a00dc712910b0db649fa053c4811c59004e009803f9c4a00de00187fa80271a6400191111b29000e01f8699015e000c0548e28800702bc0018e3b014e38e4010805d003a004c7198505159d004e057803f0d3200dc71780031c76029c71c802100ba007427680b10692034c28580131c6222e42079516815f029c71c80f5209d00fe0538e39004200fc71280af017a02fc25340af806e38bc0538e39007e389434f80031c7600840798e2100ba007405780b11c52001c19f80e11c66034c71884ed0a22103c71b8453202a24d2058ce25014e2a7a057c0371c5e029c71c803f1c4a1a7c0018e3b004203cc02e801d015238a43ac8e330a0a034c1a583fe815300dc71780031c76029c71c802101e6388402e801d000e0cfc0708e3301a638c407184ed0a22103c71b84530432191c45190a510b222e4124851702fe4934023c047212900de05380031c76203c75a8e288007029c71c802100ba000c01b86990d3a1a6c7128e2f0556389c23b8e3301c613c43a780a91c46011413880330812105420e8e2d13d638c2054c0a71c7200dc34d8e2f17a6029c71c80370d321a6c71784771c661a7471282ab1c4e00840798e21003a11c423d8e2d1c6a1924359850721fa2f5201bc0a71c7200dc15e8e24806f00dc01fc0a71c724c5c98a8d96806f02a471784fb014e38e401b8e33090638b42058453214a016c38d802101e6388402e8003003a1b2401f804504e200cc33f873d1c3a41ec84e907d042a38a47138e2b1fae397a01fc71b014e02a4364909d014e38e401b8e330906388c0548e2f09f638b42058453113e42b407b8021003a389c6cb826921fa0cec27f85251c620da417e851a806f02c471a80a91c5e029c71c82cf1c521d3c07180f31c42121c7168037007e429471b88b9065202ba058c0b303e202a471780a71c721d3c07184fb00b600840798e2113de22e445e90a508a6115c20785711c6238dc058850903ca20a2059c0a91c5e029c71c82cf1c5203d43a780e309f61c6c01080f31c42007436490fd016638b42438e3513de22e4852845308ae103c2b891451c6102ce0548e2f0e36029c3648e39004200741678e2901ea43f43a780e301e6388401b803f214a38dc45c8509015f236471840a98152118c05480a71c721404719874f01e638842868e370c8e02bc6a3847b0cc502be05480a70a021c6c8f540a9814e38e482780a71c7200840f280f31c42017400e80f51142398c87e8e27067a389403a826b152238ac02c8e1d042e11dc1ce8e33053e038c42e858a814f02bc0598e291b7a029c70e848f1c6603cc71080e315ee13b410a818d0aea02a400680108153063405440b381e6388474d80e90166) (ReplayFast.packedGroup 6 0xaa2135c595079505ee3038a0c82bb057464e8635192e1a840bd8ca90d8a32ac0ae8c9d0c6a325c31385e5190a09ac40687210d391b166368635192e05ec654815d193a189c3608c850c0e145432588e31ffe29a465188e7119e1b0c5a387f1208614f48368c8e8d871bac90946c18c2a485a339c6730ff11a6e368931284d72f9c1354635a0a6270a0bdd345195631b43d9817b0e36057464e86ad176641249ec8c97168e18d43138cfb266d05ee3fa817b26c6400436d87770eea41ec330c46b0d9105ee63687b30fea328c14e934519561b9ca6e86e72302057464e869b0fea1984824905d192e303431a862717e205ec6bd88ec8d7b1fd41b386e929c91ac631383eb21651ab63fa914a8d37057434d87f5145628b437491810786141429a87e10c2e2abc8ab82e48d4b1c842f94181893a441424d417b82f6057464e81810d43169c2d792a1195506060c08ca902f6057464e86a119561fc43528c850e2a181c28a864b293e23a447183e910123ffc5348ca3138e1b4457687628d4b32a40ae8c9d1572323c302853d20d2328c5348721128625249fb88c111d6056c566864d0242061411e8a5b168d1a860c08ca902ba05ec64e85e5190a1a844908fff14d21a72350cad50d3b2f9c65145e59952057464e86070a2a1a8481c418182ba05ec64e87f50cc2179431a818119561e7c34e864d047a46ac34d8c0d250623b43688bf08d3b1e7c330815d193a2394473892525021b44352869b0d59060631a866102ba32749ec86ed168e1a9484c869b181a176c647853d030118d60ae8c9d0b5e16c465593d9168d17960ae817b193a17945a386350b5e4f64655463582ba05ec64e863511c63ffc86383e905ca1a7231ac15d0cc23274326823d23561a722f2c615242218d22e9c543127d05ee2f28b47192e05ec2e986b113851ae60a184410ac91ac63f68ea88d4b46041e1871b0a264e322f2c5d302f6325c2f286348cc31fd40ae8c9d0c0a533464745e58fea44ba2e9c6e902f7325c6549053195605ec36885d30dbe328a2e9c15d193a2dec3908947101a20242d385b5191e451c64282b38e2a0aca0bdd053195632a40ae8c9d145628b40bd8ca304d61c8440685a70b6a16ec6478b4723e610fc099814323621a3a0bdc7bf08ca19d47be86c5069219820aec6b119564a5c2e98ca902ba18943588cab0f76328c5bd894511ea1c8439d87bd02f6325c63687a50bca178414e86ab0dd63c5c2ba8ff68bcb1ac465586d1202d172e3d091c282f7172c0ae82370d6232ac3f786250ba632a40bd85e50d4a098435c8ca30e424c7c5bd46b1944a178c0ae86b10c5e325a35bc7f70c3a2c1c8ec46b18d62323c3d385d3195214f42d582610d6e056c0dd81210db2202c35dc603232d1ade3fb85ab0a7a057431290cb21911ac62ec8a2b145a2422350c6d919511986288874082bb1fdc0ae86bb195505762f0815c86471e8419145cb8ba632a438a91970c3632120aec6b1168e174c26d8bb30d7632ac0ae8619191e054c09385cb20d61a822e5c5ad240e325a0aec6bb1956136c5d986b1168e19941298661191e054c09385cb18da2d1c64b817b02ba16b474746618d6e198235dc6b11449136e30e84da8d731b4481746b7a38a13541b246b18c22098491046a58f761f3a350cca919461cec3908ed08cb71414059458b8b1625422e9c5d30bc62d1c9fc8635876632aa2e9d3f9195614c42e986350cc518de30c91be8c6b098451245d38a621a9465587f3145628b42e9877b0cb61ac464785ab192e18d431b835e8cb71a9465587f30ba61dd4368928112423ffc312906507d20ecc1da8b468ba71a9465586110ba6196c1d986a08d6708e420146ad981a23b22e9c71b0d4a32ac31287f3145628b433585d30da21ac4647880d0b721ab2358c7f30c321f82356c261168d1a962f0904b0fe61bb429887750a221362350d10f168d1a76374862b0a520dac21d867b052a012c00e469b982a0f7c1f38c7b01222eca34cc6e520311a06387924a8cff19fc6aa87271aad19fe38f87211aa5197630a84af086a139232cc66f14f119061f380850c1e400c188462d8c2e07549e54383822e0e0a315c43b23f118a63868707068a1d0a2f9d29b0eb5174ea73877c8b2b01d485f4591a3264c222c5c661201e19922bbc7bd0ba5157e3908783097a1aa22aec6d52709151e0ea937089ef1e6c2a285472016002c2ae839086af1c8427b4339808206e2182c6eb060a16d42af4305860a305c1d08c28860b18fc32083050e8e30a436f8c5906ae1c8414e858b1c1242747c3833906d2097407e84519e8e19247d443578dbe0c143a38c591852237414e83570e8602fc288850506d23e0c3218f7e86af0d2c1a2833f233e3ddc1a8c3eb18650c162bb85b50dd630a42bb85b50dd618fc2d48c4d0c8218141a785a70da21d1c3d9858b060a1c543ab874d188210ec36f86770d2a316498a829d06a22dec4a2894910fa23d447586ab2706193c226878b047a0ffc1f4839f02b606fc98c848f203e3ea21a8c6250b210c162da86eb0b52162c1a88357060a16d436f8c58860b1ecc4fd89ff0da21d1c31f872108a240ec2898305087640f2228c721053a1ecc31586290c8620a43ad88a5121e23d43559383082211422c5c6d10e8e317468c871f0dbe3164337938311ee23d44a3890f0b15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26cc1218a57001a37946f483a9091628540b4400d94ae254c4a7821900c20174006848b065a37fc36c877315ad0036031805d1c0a13e41d4800d053605a2196c0b900c6018402e848b1bfe111c7058773014e0ea447c84f9065a1d8252bc06100be017452b495380c2017c02e895314af36bc6d982bd091636e2528c06100ba37b470882bd091638624a9c06300c2017c02e857b1c0a379424582bd283d1296031805f00ba008c00b8151094a17a49828db51c0e4b5c70a415f9426018c02f8023002e057c98c81511db2254c1c74a158dae37ba4a9c06300be4a520afd1db02be273476c415fa3b6031c2a48625142625fc06480b900be29441fa91b912a624c41ff823d04c62b8c2e884571fde1e94147896313fa273c5608a8714d6057c58b87170f422854a704a51a3b615243128a1312fe017c011801723ea409c0a885d108ae26a47f7823d0f4a258c535815f160a0a7452b85130c9e238c7ff8a5120bd295e031805d092a1a3424d4a5180c2017c02e83971b5e0b345288ee4946b018402f8afb1561258e1d489a3148e296430485b519e9254e0118a13002e476c52881510172031c131897f1456169c4a98acb12c628d2528d165135128d63048993150e29ac12087b307d62ac2509ca1304ae28645098257145b264c1d38a6a944b29ec56e4a1987522862509c023002e284c516815515962892516d1db142626a41024a1392d628641d38a129457017c02e8269144b264c4b1c3a912c525764c983af12b9286653583b312c524c649882bb1ee5285603180610e361c846908b0494270ea44c9496b80be017412b896a941b213c0fc496f850625ba4fdc05f00ba09840df49ef8cb22c424f5c61323f5279e9cb8eb89037206c0f489ac93bb1e6c2b3432181320c824e6c3ab00c6017c10285d11fde4c624e1c5e70ba22b724e0c06300ba1ba424d49b78bba05149dc49a980be01742e881be92d704f40dc495186f24fba49cc14b288e45ca49ac023002e30140a8493180ba3dcc157892f856a374a496c397072a3bba448c8911f211d6e387871d0eb519ce3388672924f150c90048b583aa247c8f188b520c1247e3cd855105e60f62028c0511425244e3d587ad149924261ef83e1174923e67ba82bb1be51b2e3cc87950f361b2c82288f88d73177482a87990f2a1e6c0a290570aca4ee435c80c3097e021c09181bd091211c436546b9a0aa1e6c48486b884ff1c1c386834504fd0ce6918833891c330641f38bb88d731ae446b842f11c124261bd90548a43148429789a88f971bac21f85db0f961f7c9124907a71e2b42116c5dd04591d6633d82710d21160e2c18e908e9f1d3c3ac8fc88df701ec37d45839caa07a40f08e4488ab1fdc3324223810a000a0b4c2230af605a42c140119cfa3f542618fd0801b00440068454913301c403b8e4e906701cc84f477f8e3e1dfa215c833113210aa1dcc3b9262923f603a807100ee39c2205cffb0acd0c0e20584fa85f70c0c17d43b98dbe0ee227dc05b09f6429a470cffb111d237e3ce85518aa2237a096c03b0259237e2a78032877319d41dc868e91b31f7c2034089807607a404443b989120ee246ad40f073d0ee646c907b11aa09c484e938120fa4c5423888f9008a0e3c14a843b063a0ee48c348db882e10ec70484b691b30d2495d48d5836241ec83e83fe91773d6c7a986a31e8922e63759228906319dc4188628916f4c244eb8694916b12d49ce48a987c20f745db48a79a76353c6a185a91a71229657c8d4a913f142c50a40b583b602d244ec07d265d1a762b9869c879f08c41e789a091374494203825d016521e643c88931ea9225602b80591ddd224e3218ff291230e6478048798c8a3fca439c3dd173d21b67f1860d0c162f7a434cfdb1f61219e433886916ba16ac5a948698b5a16e466a486796a2330c2d98ccc8ea33fac3a88fc290c3184431885fc83cf033405d8235045245c2096c10503ce04b230dc42d0c35217603a83252151216e1778e0890a71e543cc86c689c7138c97384de908b12cc8c548438bba4862420c5150ec520fe39692a4907710ec00540dd81ba0c8241cc70f02b920de00b802300ba52aa418c73923151f46a458f8a88eb11d43e8481f95e220ea002c1e700090496092881f16750496092812718e5209e41394e9024e0494649482797022ca40958b4a904b20947a487511ead20963ac874f1e9d20866a785b71a71207e40f8bcd02522c8240fc12b024a2d82407c16f1e410aae15582a506923822406c7950b41202e1d48cca900b460c43947fd874a05723fdc11722c517e62fc85fe8fdf0fac86347eb87d6417a3f1c133028600ca32dc0fb0cb519663d7865888af1efc22b458389f2160a3c7c7b1266d1bc625794b486131c4c18446e5805a1bc210ec60d0dc9001610e80048d73177435c46378fee18da26dc7f709b50c5618a93aa86671efc1994037845200da3bcc363063505d60d381748edf142c787474d8ae24aa239ec061226d0d9630983648e6701c4a5840dd81e20372395d06528251ca630490368dff183474446f1803650e2372c3e52359186e30a943c8a4f186c29346cd8c0e46da362c615278507f63fa90da81db03b40fe46a1809e418a34ec21b297d02c618c80b08c6b09441ff422180ae088441345e5846248f2231c5250e66118c3bc4595868e) (ReplayFast.packedGroup 6 0x52ca23491f81de0282006c00d123d102e006840a913b003444e46fb801a1bea46fc00d11bd154600685509137003444d4907801a241a350c00d0d411f8e00687e28fa300343e844f7801a13da32dc00d0cb5179600685e48d6f003435b41e5801a0792234c00d08d1270600692f8936f00349f84265801a099222cc00d08b1141e0068506877b00341de49b3801a426a20cc00d083126a6006947e800f003400340b3801a02ca175c00d05d5268e006950e932700348d8498f801a4ef24c2c00d2935235e00688d692ff003492b41d1801a07424bcc00d285925ae006945292c70034a18495d801a455a4a9c00d284d253e0068a5c926f003487c4935801a4b32498c00d2739244e00693a2916b00348e348ab801a27da450c00d1501221600688a0906f003491e480d801a46323e7c00d22a11e1e006912086bf00341af4765801a40823b0c00d126d1cae006900a8d37003480640d3801a034a291c00d0a4500ce00680328ca700347fd462d801a3ff22f0c8fb11e515e611e81f88a5f14f42d58c908a5b070c2fe4521859a378a262c2d70e11114e04c831e87a3003433b84b30e1a411c17983d10aa246ec224876522c10f4600684b30cee1c34179808d07a2112421a950e87a3003461b81d909661854296903d0a5e14841de82f10e1502360068c3703b6475c25983d108a61c2c8a8852f011a49e2254c2ef26d605aa252c00d03aa221425a93a288f7028c4f9804b0015104e531906087570eac1e88c36876b144489443ab8966058c385867d203d04768eb93390f2e04720b3c00d02ce150c0ea814b116a30dc31642e38c2e00340ea82e323aa051c48f411d8c2a12cc0b1811d0bf90cb60068551082600ca171d1f706f2075499c847b23c64f2a10fc38106f2053a0b4c00d2265032e16b821e819328bc15940c7915612a205cc78b0ded027608280e5042607840ca882c813700340a3942a801b026c00687f1240e027452683a712f1026e0068d31001a178404d409d801a179c006901b0dd6003204dc00d0fe21f3c3ca89fb1db200343f8838f0fc2186449a40639b72067476f4061831e062c6e6405fa04e487a02ec53d0b950096147914c80471fdc1da40178f362032006c017001a28b200bca19001b005c2e88023136e00343ef91db12fe009402e91f5024206cc20183e900be0ea453d8a4680bb009402e83a91475017600b85d1004a476c4bf805f129e017202fc3a91499017600b80250b4e008c4db896b001a180c8ed897f00ba04840d9805f0752185452389a3148215e429e83e12356172c38c89d880bf192c47283a911822b34523405d802e174401289130b4e008c4db896b001a180c8ed897f00c6018402f805d03720e3c11e8cf50d36258a012c0170ba2008c4db91db138629ac4bf80cb0192031c030805f0c7a189c012812123ea0fd48498a86804b189c9dd809a802f008c4db896b001a180c8ed80b900c6018402f805d002e06fc012816926323c8431285ed05c629ac56089cf0f423fbc3ca87a50f7e18542f5838d160a02745508283053a0cb498883d907d20fdc16b872b1bfe09244a286d113fa23d40b589ee865b29ac06480c700c2017c1fa8a871dd20f841f58e65098a42ca171d1db004626dc012897f0b6a0ea452342058d1a125204dca251581009601193b90242017402f81bf047a26dc006860323b625fc0128ac101362b7456688c111ca194c289861513822a840bd8b168137008c4db8025158229ac9dc812100ba017c0df823d001a180c8ed897f00c64c64312864d11ca23042ac853b0f0e115c582829d1469009601193b90242017402f81bf047a26dc4b5800d0c06476c4bf8063004a4c64312864d11ca23041d48a470ab214ec3c3845712c5009611e806300ba0ea45238a4d159a231c460892b11ca129472886528047476c1d5800d018e02e40118017004a05fc1028af302aa2b2c30b8262804b476c1d5820515e6257402f85d11352095c41b400da372476c006843f148a0cb44bf80cb0192031c05c806100be017400b802506d224c46ff82950dbe26dc49c8263013618f41ff83e9238a169c24584e70ec2371c1718c9f0a2a0ecc55047619326263c5f08984865b43cc102415f93ba0e42006c15f23b625fc4a7800d02be476c10280c7019618f405c8a1304c605a4011832d257d129648987c6865b06cc8fa832d071d003600691db02be284c25287e10ec217a45154761818e476c065863d0fea08144bf80b900c2017c01193bf059a0aec3b090af07f2029c8cf81dd129e39a47928f431dda44b47c7494fa94a0ea47cd476180c201746ff8f3f1f06122c3238f7e894b032c06380230c7a1294102429b858e0aec7b0400d82be284c8ed80cb018e008c14d85e9001a18f44e684a5a04e0e34196c1dd0f3617ea006c7e102be476c14d80c7019618f43fa832d142625fc252800d00c2017c02e85130c8e36dc6f68399056a0af46fe83c5215e12142738578894b018402f805d1b5a370c6e5839929490cb60af91db053617a450980cb018e008c0d9820523ea0e3c0ee879b0c7a17ea14dd1db02be05a406580c700c6017c02e8db51c0e0a6c2bd863d1c290a6e0b4805d00c237ac02f8db5073229320b4d40129dd00360af91db0196031c31e8a13047a476c0af84a5277e05fc4bf806300c20174528895315ba)) (q (ReplayFast.packedGroup 6 0x4f5c57e8adb06920a8c145838c86b30a4c1ac4527807e34ec5d18be70da2534461e86d30f3e20ac293880b17ce00fc36894d1187a0084526852f0526139a293c3a919a5139e365845f12a5137e36c8baa8957178c90142eb8fee09842934097942a2e6c1ef8ba88127185427384df012e024c255895d05d5297652e85b50b762d42588cbd3162233125e9c5b50b5e330a5ddccd90b6a332a5dcc12113d51b4e01f8bdb17ce1b4a5d9cc69168f16d463246d3968e1b4c5d986050c1a2fd25d9cd270c122f922d5c5b50b5632525d8c3af18dd2e8e36c8ba297571b5c5ff4ba3807e2e7e1d793ae968f2d1c5f486091a552d1e302860d17f12cee36b8cde96571194a4586751b562bf258ec1c1021a06fa58bd0b901a52c562828740962316ac6674b0f88ee0ee43644a478da200922fec1d9148e17f43cd9474948f07642ff403f948e00fa583ce5d0d3e2b9e7498e471cae3c6a570c28b15212b26294836b08764284857801c95271eb49874a798f522b22271c7971526264a01fc4e300421b4401f8a2d194a25e41458a91005e258a52ecb550b72331201fc03f0d7d28b63cc837b06fa283e45591f8926b052c9f547c59a6a135424c4735a602323232bc1db278902d61c080b489c7138c01f86568d670de491744e38fea00fc3688529214213643ba83670a16185427146578d7e1af43fa80210da24534149828b152200bc1be88d7071e043c08986570eea13642888a5c8caf1fd42928ec70c02195c35989348d7f0ea436b94f688830f3c1188159071d10be0a58939071e1104217895284a7094c1ef83dd1811094e60c83e318c100fe9bf803f0c06465c80093630862094c5f3803f0042141c372872b0cc30e945078c8b0c16320a283c5071972182c66245078c0e181465a403f84a6502401f447592624fba231c79b06fa459a0a3c38d0726051c4a941cb847208d42ce403f8fea2f9c129809100421b44283846326c640045168429088610c493e824f03960a543ac86610e3600fc3e287d90f3e0ea41d7815d18c230245708c64807f1f1401082530122141c2318a2d26c62f9c93e84750852093c3fa879f08060fa401f9081024229e223acbe70042094c048850708c628b43689363200210c493e824f08ea072e145872b0136072a23ac67508ea40049b184430fea0a543ac92870d91141e05e80bb017e09641fa850684ab2b9c66286091779094e9bf82530e0a0ea457b425388c62f9c9b18431096e110c12a9001051610a49bf86d10d7a1fd4516873515fa198414580cd0fea00844a98a910f861f1446b838f02421afc298825308060fa4583855b11824202583c3a907662d4235fc113021e1fd435e80210da217a435f84930c021db4406840696072c0c5a74a1587ce0f84605465b942a449432d877c960b17748e242558da24dfc5f39363200210a4221829504e22bf412a8af7160a2c1c1d28bac960f183c1d28c80960b183430583a517552bde57b8cb50c1e2ef257bc60d0c162eea12ad3fd07522bdc1d78c65174e319c60685ab04a92bf63df832895ef0f8c1f38ba695931eac3d68cd08b1718bc2c54a5994b20c6a55fcabf1591295e1a78a5695e7188419cd059027e095c107833904112bc64fb838e949b4f6c2148a4d07252bb62e684da84ab0954253853d0256319a330c6610ee92b9e30693268e6b41ec39a82a295c70f9c1f18ba895c30f7c16d82550f124ac256ec04f13821b1a56bc7f515ae100256dc0210da21b2c233895295af100c128835e959710d43474a9f8dae2b2c54f4ac18dae2b046a887111a292b56222868e8e9318243a44ad187ca5442567c60721621e3a565c70f0e2e3152564cc1307be0f9c63c809117612b0638787151a252afe1f183dd07ca30c40488ba295730f9c2534ab38db22abe36b8c56954300c45504aad80421b44349839d155719e433d89f6955310fc34b4aa7819a2a9605d836894b724dc52d8496954300bc00f8a90853f0ecc14f4a9f9aa21c4c62b4a97817a034429c4a51a4da413429c45c98b924f72333d1650ccd159e52886d1291a008434787970f22159a32dc65b080d037606e8696952704dc8b94a9180421b444558a8793261a3a540ca6b092529e646088ed0ab63432535d1d30ee9298e2e894f494bb142c3004a5ba51e1382033d3c900cd296680e831c94af144c7064a5180421b4434b86910896264a526c121094d291e8d580210da229068c083c30cb60b92362c6c50c7928ee33d87e28ca314f43138605219229ec558812102b6194251ac35509c528be130910e864f17641308326945b1fd401086d106be1cd4069435581760d52515c72d0ee928962a1879c9433149429a80d2893731f44a144938936124c84a46558fe619543ba49f7829a27da50ac7df0eed159e3508566942745b40df49fd8a92115a4fdc7190c8127de09c80328cd7178c33243238a7a0c8a332c6110cd61994319852293e7103c27d49ef8bc6136a3a4c6270f3e1d223aac71516291d269e688ed0eaa1d249c349dd87ce3a9a30cc10f02a1170638f82b28b17150430c8ea30b82162a4e1c4b50e0d158e0a589c30ac5276604c862304150f261f58fff1102417c31283c90386294a4e7c1e121851ce63fb92c08d6f247444090c289b7096c72d86b709b51cde39b873901a526de2a089b6939b385c0c78f109387) (ReplayFast.packedGroup 6 0x283e4c98a0e98831b448b0803e976b2ed4620871518bd0326064817a99df188c2a884af232246f4a08820128e64ad2574cae91731337e0428cee99470be40194bb58e321c5c68e49c3877a1c2217cc551194505a60b482f900651c2e385807d02d2270c01948f191e224723adc75b20ea2ed261dc5110c5117e62fc8c3a8a6f0b5c0e1853699632ca43048b8e995739bc2598628886b10d40194c91867e004a2fcc02d0bf12fae5cb871f17312be60eb811e8e03075c2fd46858d0a1c024b9d42512e528d6a398a348e0305a4380807d0e152ba63908b948a9f075430b854f096a17fa452cae90c0a229457c8c9095ff34dc5f58cf695d32ba457f4ca9897a1e0a646c68305f30be46464c8f817a02fc3a147018e7605a438080c3191d329602081b7041d0bc61788c8c994712d4213445b872e3c5220ec41d08b618a261dc70d18761c1a27ec6030fc1135e2fd860109ae4cf427e4b3196622cd453d8b32993f54641de870a993b35243138d3e992f35343138d40992b0f4c9cc83fe99231c846a246a58f5e1a92647c6830e1640943a14c8d89621c3224cc45d0931322ea2285fa99132e5469985b71a9120864108b9896ff2e1453d8b7e839b07346414c858fbe0ff41054c8387e64c42640cc5f1aae341c6a78ce7129a34e22d2c7950f36167e2d2859e98fb3f1415a8fa6964312c440c4909874e2df232dc7f50cb5132648484c917b1288e51182c705763d7a511cdd5055e37a250fd48d0e5510be767842f1c2d273606880bf06d10416082882c90530f9c40dc085286d13be1f58b20800b3f1c79d8fbb1f9e3b3c0028e84873b206c4cd426589f213bc70241a3943e288c761415f84ca057a04dc693073a19ec33c809a832727340d181931b71031e0638828948329048d544eda13a13b47044c7ba3fa048a578c95315e131e63a785c898db386415d8fb098af0abc6f64c5580261c2261dc34505e91c2e384870b00fe05a24f3c56d1319060e0c182b713cd060e75881831dd529069568a409873458c8934c3181b2423226bc4d71d8d2bee57d82b5057637ea57dcdeb059a3e02031c06307320e5477e406395f63e32030c06100c530661fb8526982b1c5c97b4c13a0f641f42004c0b817a03341314c05a3fa0de446f48978626225a47cc8f9180a0af460548f985a60aec47c8fb50de63e82608c2bb1f69303616682c705763d72605cddd1bcd30167078df30de6386a5fcc71f0be51d3e3a78ff71f8e1d4c7f44bf587d62d8a5f5c2db18912fa6a4985110c792f9606890b497c308e40c480d107e903ee07d853897bf14f48f785ca954b101c201921f067a2a922c3c58705652f6e225814913d5138e545844509c52f560e980328f571eac2d790cc97a73b4c48b4143983a1814610413395164b3c8f281330286264a5d8c3eb0f051d8e2da94708657145438a82b302f628143b18c3b06560864848440ba59e1114a8482910815253e147894e8a471b7c2914baf8cde1c9c9c14bab8c2629124a7c38d0f320df41bd8695086a1124019415fa8fa057c225894e9753182c61c4ba3981e181460845ab8b5632242d78c8a90ff0a3c43f90f3071a10c422189529737291c39588b4967722ac34a4b2b8dd20daa58acb270b5e2c92587c3b316b12bf64a9838c95c71b7c5954adb829204dc4c944638f2a118c22e895292f321fc3488799194a25e2568c7132a0d2aae8f28a8b15564b3a1aec79b06b92b062478b0e88eb4e7c23a42e38f462b420b3d2b905c500ae015816684df1c3c13748b5948e22d2559c6df27ad2aa63748aa8955f1b7c57e4a9f87be2b8a193c7f7064d089637582248de3185437846e5805e1b92523c679159522660398898882b185c20a447380b611ca13cc72704f1097e307825e93ef1c3c5d741e580fa0792279c61509e5268e9cf89a284df1b5c13747298e321ca24c7cd2f0e6513de4be84f692c74e7c4c7414792c6051a405cb2f293205e2334c3e11739137e66c8605199510be0c18f1086bb0dec4fb835d12a5017e015842e807f00fc02f8a470d7d017e368803f29a22e8a01fcba300be00fc4058ab307ce137c297866890170d64273880b071a0e3c145813115211d4649d95008e9f1d3c3a84a4d952e2c5249ac13f0c420822405c03f0cd31b642e4405f8db2017a320c621126915a638f878e8323095c0c8452395fa4f7c9eb42a3804210fc2b491e7155a04e42a2872a80bf00fc1d48bb1007e0ea43348b3b0c82017c29182a28c8304f436889f104ae0e4c36584e708ca011402593a88a5f04f44f8839306f60df41498a908a4719a435c8ba280bf2e8c526866900be0514751405f8cd2178c3fb826100460bac26d84070a460cf41a7803f0da21e7c012852f1016137c55783690c8202ec141805e949b2e8c01f86690da21fdc2f182610046101c19e8527004a41da2b1c5d50ac5285611c921e8c5b0c64916441f8062107c316480b8dae3452369c43f0aca472433c89f68cd300fc2e4c3a907662d6a297c03f0da214bc5608a9f051e0daa297cbe729a230f2291c03f17460a8c2f180210da209840118739067a14bc0df852702e2148c2e4452f80461ce419e826100421b4403484e7071e0e341dc852f00d6117c3b083688a5f1b24a618b150cd1149e4b98235037d0a8e36c82a289cf008436884e685472e8c36883590a4e))) (q (q (ReplayFast.packedGroup 6 0xb1c6ef489d99521962342d3ff0fd1074e34281d31139326e6a486071a2d1a1665581d3986e074c3424c8d93d6150c66b813719de00ca625c4b1250921866508605192518c630886311d3a21823bfc49f0efd22a64548c7f07ca2f62619cc33182e0f7c63f4c3387c60f74619409584ae025224dc49b0f1d310e3908f2898771c744fb4ba999424d1c6494b6596ca2ea462149638fbe100a44ed1d7208e058c61b83550466227249bc93712c5303e9c88b43140a2cf2422c84502b92eb61d784570e692d1e259903d0a3e18a43cb8c3723ae08cca394b2187660ebc5a244e5819a033c3a244338c3e2c8421984b1062e1392514c4af25e9258e258842d1451082e04c86232456258c1054b1d8a9e323258bcc3b0e0d16ee2588032876b16ec3cb83b4961f185c4ce832c95ef107417c452b8a56419a56dc4ad0a0a28a255ad08b0805107622f841c92c7043ca43448b890a122c7f64095827602522fec3af0b5516ee2599060876b188c2599047267207542fe83b480a30fa402845b98b7616e4679462187ba23b2252c92b11d624a44048923115e3bec195414992c60742028c62103aa12940a4805113d50e061c083d4864f09843fb8326944b39ac3518e7e8d8b48642ea86c492c70bcc4b149bb871a0e4c1bd8d26895318541dd808c812747f404991fd06f2147c295895d13762c5a049c61b01250236259816b09521e5c04646c58966150c8a4843906ca30dc11986c48dc71c6c262443d87522c3a172c2e50dc646ac956822b181640b450c874508791cb63098a25263a1f020e4c72d03912a7e1d983a9169d15e64fd8933069e213c2bc8406912709844494a4b983a0f9c5de46e38dc629024d2c3af156925ce1d793e48c6f18944d745d9875e326a2c5d3b50f8d0c9e19386370bb2162c8e2848312e520ce1d783b325dd0f464be83d08ef3144c419468382e21de2178c68305e125e614789788f9715ac9fa4225844a1f2a328c7b10ca11d263d887488ccf1fdc333489b8e2a2692358c7b10d61224e38794a8864716b419148338c4a224a1d5c7df11350cb695b832c811b023408ec3ab0239086e10d883290630344418412583be049243cc62510f109e63d7827890e70d4c4fd44e787260e340a084e68f530d4c42047798c764c622cfc91f261a1df2020c041040d133626581f8892715242cf44818f2e2b6c8b94475a51a199219cc71f149504fe3109358812f025c54f83e510e50036006848116762bdc19c813f15ee2cec0068aa9173e0ea469e83af092504fe625800d87522cec57b8b1d075e2cec006813f08ea2bdc1d48d3d18de124e266815c827f0ea42408b3b1a7a002c246940908522d1c1d79409092500362408b3b1a7a2bdc00683a9175a2aa409f8339875e1ea209fc09104a64e943bc83b10672512c3038543027e2d3a19cc62106722d523bcc15d0ef231ba5d6caf7090200340488b3b075234f41d78253274a31a49aa8c64801b002c21f83a915ee00345a3cb3b163b27241d78b46801b34f459d8af70752123428785070f4e0034129944a801b34f424087c712423ffc006449398de124c9404b0584b61fdc55247798f5213320c8c607241d04fe310813f20b2408c65281908927318c2498c688a1f2eb465f44cd8a1e318a23ad001099a1de2006c617001625f40ea854f00a211d400683e923aa18943f44af7a8121202511c6210d2a2b6ca5147a98c4229142e993b089db10fc40244cd8dd246041e185052231124e4948809124622bc266448196762c141d48481075e3192240c49309020ea459d8b9f09da34f41d783b302ba2ce460783af07662ce40ae8c6309da2c74287c9c90f4e1f1c92485c08927123458283a915ee2cec1d78c63174e124c604850f289d124e59d83af02ba1c448008c6b0f5234f41f392f71392124c5114c0f8b6a272458ec7f704c252a2249c5a70925288e3888d3d2895143e35e918f1a61124e80087f50a621ba435e90db0eea1d14298850f0a22124c130933a89db1c3c38a8cbc85b308f416c448196762e7c1d78b3b160a002c8d283a909da318c1d98b39163a31a428a84810912288a58ec261091212140e08b1d13ad2eb638b871518352c1659d843f075e0ea41d98b0516712e861f288ec934326841f283e31741268660783e7175910264d08c8a809b4bac02684089a8b07040de822902f9133626682b3015b127c0564d418c1e466259dc87f1675201636f93da8ef710c40a3459f900a167a16ec0a105ba1dea59dd443167534f636891a5007d34ee66a8b5d19b6316e2d88c5a96770e341be837b0f322cea628c0bb2699311e6288605188d0a9613e899301860a92357c6af1e4134c63748696884b1f7c2124d2f92fa1cac0054b3396664e82695c5c723e1349e098814100650c2e1a9830a82ef185c0e98176986b352436a8d4e96cb181c3028c3495ff0ea42834411882213ea37bc8fb11da1e843c08d3715fe1bda470c13d04ae0e4c2038ef50c5b012c31645bb8b7651322dcc5b916c919a647083df0cd132fe6138719197d347e1d38b989a2b1b7ca684a4b8f3e3c722f0ca4b0bc21572689c2a7262a534a58ac3a907662d322d9cb150b7616ca5f6d1831e4d16ce2d98bec9a130ea45a94d0787522c4267dc28b141d312e21f800a9667312c2dd85af1665312e59a85b318951dee48f930d0ef5) (ReplayFast.packedGroup 6 0x75e23592dd0f2614d423f84ff00fe26a40eb85fb26da1f7c4ac84ef223e140c3b694648a071f7c20244ef8b3a42643e041d783ae045450c859d12b21fb43e042aba0f609c415589a9253a4ddc3ef87010e790adea0e8e191f620adc7e542bf857e13bc70582b91bc913be16882b71f390afe7df8df9057e3dea26ac3eb16d9046e3ce8277023626a2267cec709aa34a2251c5eb0ee641c43b487e0873b128c90981530739128e90981531b3a13bc58f4497a842125c16882bf1eed125e6fa82b91bc1120622591f90dd219e433b8ec7092d112e69a867723f110ce22f86ca883f29ac24b42f584e60bd492a88cb28bd0c36666860519b50b8e4ae83d485b312cc27041298e2e0f9c28f86e3200902e6144861f08661f8c205409b8f42140a00fcce50136007c660409b99ca0b6c38f871707be476c66d841f199a1e8430292b10cde2f9c670401f803e336c1ef871f05b6026c16d83df0e32127c308917927ea02e466687a10c164ac43ee89af0f16222c312852d079502e6308854306ca17fc31781c31286220c47d80b90795026e38c91e111fe038c4df8ccc803f1454388809b1852007c5e483e7010a04a443888b110121ca41a9830d0de61d7a0a4cd730946357a04dc1490e221e8c04d8bc907ca0b8c486871f159e17042408cd48137026c0a4c87f18e1026e2be8ccd01362024225409b8afa33343888607265632cc4a388e90a2a026c2b48cd524a20b6426741298252181c388887f18e21e8c1f28916825323a43888c29003e2f241f380e30292333200fcc290c7e1bbc0488129003e31c2225c09b0b8104a6303863f0f461c443778628803f32cc1ef86ef09721c7c372835308961b4400f409b8e221bbc31f860b09721b44359871f16ba16dc21386e519aa007c63881290136120636a8ae319c1026e3d08c2909020f8c3c485ca803f29bc43f877b003e1cac04d46b38d6614bc63846b38f421b4437784b90dca181c31f871114de1b5467086750fa218a6614809107c60a141a994591965133e38f85150c2e182c3d087110b823ca4486890b07ba22bc7ff8cb30f1e07542678cd48afb174c4cd45479fda4a142898529093e30ec673451f87ce3542270c43b001619dc3158be70c5220648ee80bf0a3e2b6c270804b25a512066728c2901221c4c65983df256510ae29e87af0c0a189c2d4878f09364fdc4a189451292230446788eb159a15f4326803d1236113c21544278b52189c302853d0f1e4fdc4a18949118223ac92f8d60883f2f9c670843b14de452466a8543158e1b148f38b5d19ca336c393878f129223ac62d8bc909023234396827523c9052621f8543158e2eac8f38d3a81c71e84998401f98521c643bd805f199a182c0a48ce50f4229bc018802f003e19e45078ce70d661a4c14180e319c2107c22f84270d96127c2a3890681c70d4c36a80e3231232cc486890b06f24452359c6d10dbe46246a88ce1121a242c1ef88fb1ffe1acc659414980be33343d08a6f0cee002c53a91f905260a2c6708ce715ee0522483ccb307be51b23bdca6f0ef5052653789530daa46246a8890d12160f7c47d8fff1966497491783e902923392225c05f199a1e8430587150e8e245c90788090a2a1d7466d872119c2345458244378a8210dc22589068c5f189431793f50fc9266e5ae843f13d6052ca2d4597966e0b6c5b645938742336a22ac5a703320ea452e442f94ba2d720ccc62f0c2211520c3c5930b2e09da0c1c99b085e060c0c381991b620ae46d74183830637ac15c8dfa885f10bc0c381991b71368e38c8ace8acb194c2b24ac58a0a1d0a43bc4450d2d209630b8c8a8a67144443b4019804e00640ab80c501861d1403c807b14722b1433f853313a51d4e4128f551eb61d4c7a64da1857a3e1a6cfc9931099359e33f92ae8347054c6b388270345359e6b38b78965753f45cc419b948e066c45a4b218dd2290214fc67f053e1c84590441d883a328a573c121037345740dc48b5a91600cc14888b4952b002ca4a49a58cf60a2434a48e7934a239a52dc7ab26f616bc3a590388abf1ebc2af4a23888a288a51dc51515cd032639080c8925f316c54a8a688cab317c60389fb1a3902860508b3684471c5c49740a196f2054c41380a104462ca20fed0ab09461952058c6e90fea14a45f3843b165618ac850877503fa45843cb8791016213949bc8a5a845b1ba4a56822d291a28ea580cb0101e5366660b871719592f6e3938713135d1d6e3e3892910121d6a271cbdb09c62b5267cc48115a9325e33f8d1911da245c4a188ff27fe26bc3c78c9d192e350c626824719f1315633b8c549b2f1ebc5584d9590de0c426b3c3ad190d229638d88a51ab719dc8234c578e2e1b543908c569aaf1c846a8c71718af4a2c8c44ae78c4e2b963258a9516f5160e2c182af15cd24be1a98ae4853724bc14d8c5688131e6c2044d4d8e72008c2f1833d0cc928be39d867f1f991956a6a81c08a631fdc1308531145e4cec757865508060d9c3e74d4b877a1dd269ec94b218d33be6a786051a7132fe69b86051a9932f698393749953273431e4b0190864d7a2ebc6050a7a1ec431385d691cf32841d68b8e8baf239c0ca818b0bae2b32473c53d0c9a2c04473818525c132967b8857e981b189c3d88da721a242ca497c29b1bad0b061608c0d125e3742160c2c1055e)) (q (ReplayFast.packedGroup 6 0x208c6ae419f86a61c5c1f38873241e0a0c55641298742329a074c127088a31646aa91db005630046a48609161203a433b916100161b441418353025213843d184b1194e1cac1ae94d681d3049c6a9867f124e049c222861f18b2355438b91db005630046a4860907ce0d4c0cf875d1aa224343c087a311f61bd465387e1093e0534074419f888a187c368856710ee04e48c94127805630048ed8d490c1231641f38ce1161234cc3d094e3194e1ecc0938d550e2e245ca8388b11012250c0e98d17087603fc6a9867f033e261c28f8d0107d21b4498881db1735074e1a987170a2a1ca43af849f0e36477433f4127a3b63524a718ca71a661e840158c010c1231641f38ce116121fd409387051a2e074c24b8283145a0e320e9c7190f661e841f381210aaa47d45338d010c860fac04d41278fea476c6a48d330f4200ac600860918b20f9c3828d1703a61c640428b951266049c1208a0c83a7538c6538d1323b6352469987a1005630043048c5907ce345c38c808501c630344388d3f0ba207f473382b5055e0c420e7c6770c2a12cc2a483d10bf1067e3d983eb1acd00ae8ed802b29c6329a015cd4918b233840158d53012234044a683eb033e34cc445864112963274342402b839e326c62c81d31a0200ac92383791936345c6a48c8909460fa49f744a399c21ecc30b8167237218946aa8515293d074e6708d170e320f7c1f587b300be19dc69987a1123a4abc440871b098a532a0e7cd4918b233840e781d327c6355438b84a7076a34041ef84a30f42017c69944a798b2073c0e993e31aaa1c5c65383e30f46352467084a3076a3402251c7b30d620fac8598d3f0c4a12cca1141d3839e352462c8ce11aa6024468081d3129a34ca0e9c1d300be329a0e9c7a3257a33820e7cd490c0a34cc9b781d3039d052e0a5892683a7150c66b81d2839f35243028d3326de31646708d530122340433f87b3039d125e04287190af111ae1f2950488b31ba4564442f8f461882125c0df049510965e4812b19990e762b8839c807700d401d8da8882f189c681878e880b0ebc633439f874232621cec74d1146234c2df43898b5a16a45a1438380ea456215fc92d1121071e76f8ee1007e19fa083c855107a041c0e34041834e010211dccbd260e2eda113c87d073d07e638b9188809b19dc04782ef0016058c02641d787d611ba0e7c19f07d643520c0c6e90009028664383a11981001600280a11c1905ce7a58f5905723d02092c291051200ca050c0a10be246e2050c1250d220284092cbfd0f2e19dc9e4842509ad02865fe800500fe075c285876b096e452c515835f01422b5c00283c30c5a49fc81881e702e6049405a8b031cf505ce818927f03ce02d4780818f1c05049644880b5857a0b4c6f040a180fe075c285835f0ed6533435e84f5000a2ff425b8a2b0bde452c05a84fd039e1c6c34780530852028414588d700fe2ff400280b50d1e10a402981d70e361dac0e7914b299a142c25b84fd09ea17bc51586bd06be02843958a2d08b20f0c93f833f122618b424f9031030205cc8248f3d047a447c1c78121024a19a412682270476156c46288c91162214426881f90e322e7211dcbbd198a330c0fc884917e1089e15f8227177a021460e42278ab6230447294710996129a092c3eb024a089c11d808519d633b424d8ce8847730b4615849b185d05ce93f862d08520a0c1a787c102e608ec57c823d02420db41f58125162a0aac66f8bd886db19a40f98bbd199a307465a879f13f507ce2ad88c91182214447281f3094e2a7c9f687190ec613345ce41f3979230a49a48cc08303169c0c0928903e60d462178a5d199a16dc66d41f387d616e454784d4824b0e5c71e40a1878649fc489862d05060d3c14a91930b2209dc050904924262a0481881790b4e04940cb89b107d64e446398c75084e31da0cbcc6918ca319c2138b38824b025c092800303e60934581819709960adc15fcbc1010a308215bc7a3159e146c66141f393620db41f5838910f6231c2ad8cf30c4e33c2092c7a3012e28cc0f983eb024a2f2c5e88da3179d07ce3d1824d0e3207cc56789fb177d07ce0f98cc4849b32dc65c849b196902863e0824d056e20cc1d680a0856f20cc63f83eb18e10aae1a88c28849b0944a0c4227979e2f3424d8bd083af00148f541cf8bd61f820c1cb27164a126c59140b5800a01fc3f9877d0eea142c05a863306bd02d63088666800b133c8b0847f08d6128c00292cb00fe133c33b91a522c2105c0298005039e02d423f84830306043435085ef2371060e8b091a500a619dc0c141cf88d211620c1c1831262046a0c1c79d023235149b3411b84ea0e0a05ac4cf22c200148d284a30a6a060c33b94ad0906014c20b807f039e075c4d4855111be02d422c811b0bf61f7c1138e090eda0c745fb4227913e076692a877683af469413882731c121db46ff41cf80a6105c33b807f281a1cac01986a113ae490c13985f7049a270a0c1c05324fa40741448b0e800b14d42678677295a458423f848308d6469402984ff094601fc3c982ab25ba075c016827305160a2470489c3013e1da4398876d039e275c002822703b208bc2ce87c1073a125a002c793039e01fc9b684050b3a1f044d68497057e060c15b84ef0ae215ec0028db505a23bda277d21317ea2c0a202d11f0809) (ReplayFast.packedGroup 6 0x22ac139868b07722abc127834b0025093e00181a3115609d413983d3077210fc96484310e562414069843b024a1a2c238848308521744557824f176a30cc01582730e360114009873b0f5e0344a3483ab07fe480c84b80150c6e1672127c27504e60f4c4828b9f12e6004c39d80d128d220c41d583ff093e480c12b89c9012e24f20d1c3b9155e068c347879928ee048a014c02918f60a520d1c003008a2a1a0d0c015187a00ac55f803f28960ebc39a417385023f9a069c003008a425405b89930d1e000c0229095016e03dc05f80bd127640c485e83b9155e4b24238843b087e10c445584870e5609cca438c8f18aa236c06981730055034e84a8c8f01ee42f42b58ea11066034a001c045034611c4243824f0d1610fc21d848307722abc9648003212a40c449d8c8f034200ac46c919705fe31e20b9c19908aa3bd43a78d4717fe2e4c12081728343011484a8c8f127640c41dc81990342172422a874e83430ae43a9874f0daa0684a7e82548573347c673411f960e1b5460340d38cfe022410581131f82130415c8e6c811322ec12a8fe51daa02247434003890e11c4241854d005e009c01683b902de01ac98c83bf0f2a000c087812f1a4e16448c780d3187e1cec08f8ea1053e19fc14080ed00461ce49818a14853f00fc12a8b9f12e61c842608e86823f047c01540d3962e142431d898501a60ba452c411f853e1ce408f429f807e4c0c50a82bf29ed047e39d8b9f175a1d3a001c471090e05bc1df87952632153402283b9023e17d458b800284ab3e9c7f886a31fb903b661a820b0226145426091af19cd000e39d816f08e24c642a68487077e1e5408f85f50f4a18942419227041a4b0c11e825701da095475082590cfe0a0461a820b0006044e7d4869f1fbd000e28a84c10226000a140cfb51e2e3fc474383990982330212cc03f173e25cc8e089c884ab005401585d9007e2eb467a424f8346120c0178027005a011435e83c3008e235c8c941a3834605bc2e883b922c22abc02292c9041a464c3478a411e4211dc12783a9075e2e7c635826f02b9093e022820d2326290439d83b9005619fc127801d1a6a095436a94c684ab3ed47e98e871fce0a742618cc0849f08348c98a410cfe1cec18c824f145e0ad47da424f859e3682106c02f004e00b446b420b8daa34720d1d161005e011496490bd212a40c449d80bf01ee082c00e84b711b22914a4488330345082e05d80bd22c200bc013802d21e6254c17b838f07fe043c97841fd8daa35420e8c6970d22110c02380b71325054e02a90830b7900e602a80df210600e20a8c15302a2013c8134039807216f20cdc72b02ad05268ad80d722d5050e2d58ba881e706cc8954015802a2bfc0a1401597ce180c8dc801502860ea426f40158c0646e44528143002a1b640fc890f124a0ea44858fff0c0603cc74c91cf25020ebc3128bb31622051c25794228287066c0a188611a221c14677814903a2074e5f3802a83a3180c1dd8d11002a0bf407986d50e4207e4486814711f62c741238cbe8293180c0a441438c06050c0a4d217002a0bf40798d11033e074a0a1c6032372066c6888cef02860b6465f4143802a0b6c0cd836f028605220cdc603242d052638f87d70fb60f1c237888b0f0a252c4c3414387d60c3200ac0f303fa025410581fd01e6180c3eb81d1033e05240a180150f5a46e462383eb026600fc0cd8bf90a260e9430d8147174504ce6ad871b0265082e0fe87f1201203ca0fecb650c06485c688850710fe19820e9ccf70c0a33fa0e8cc490c0a314a0cfc3b50121066e6278605188905266158605185d04ce3d987db07d61f9c4a18883299614dc86140f38c0604cc90b80f2826f3b3407f867702c60bcc224832c82670ea412a4113937a32b204ac0990c46067c09981d1012a0a44144868d250a066c12b81fd041a044c017842303a5044e31180990292067c04a8291051204cc34692851fda13fc0cd824f130a289c12c80d303fa08341a0834304b6095c34481d10da200cc0888113021a04dc4ce86c1191646e4a068abb0b120a7c10588331fda144c942849f005619bc4fb85471042018a105c8e7106633945cb8d370b6e018a0fec65d17a9066e04a81330d1a4a1414881d12456276408785f70336074e245881c833702540cf89d902661a349428fed091e13fc245852b0336261411781be8337276451385e507fd02560e8819f0c460c84511916524562764087819b012a367a0e8c19f129d066e4ec8099041626940ea8a948267067c0a480990c4625e4a458a47116a04cc0cd801b1446525434b87e103a20fec105419f80fe067a0cdca47116a066c915810f13b1066e311819b22ca289a0cdc1331276291c148948b0292188c189819b068237fa0cfc43b2509066e140901103a1052631180990cee1f844be91b9129e052456a869102662f9ca44916504b2093c51382e901a612b45308ac523b9052633b8a2112fa052491589d9021e066c229800b05da10d20cdc97d0d1a312c09241498c46459412c824f0642289c34682e9250a26cc7f6413384ae066a094d46914b102e605c8132824f0bbc62a402b8056538c43f8ca681d31ba450c83c2805700ac3fa94cd024d00ae67081291aaa476c6a480e91a2e145462c802b1802021409386090d722e541a98241087e067c0a48aa7123e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d408681d70376476c012826903265304605902d033a069e21483b306a230a466683e703e506768b0849d18821f148cd8745032b23e4672418b80320a2c00188ab09321caa0c2c0190516170c36940e182aa014c0129443040e075c8ed880b01c210fc0c2814d02722a1a0c2c38f07260df450f40e182f20d442f4818b024206140ca839301c23b6c149913a832f2a7c660418b876630a466687190bae01720bcc3b319a9055602980252886081c0eb91db138e26343f8901b044a4b244f38d130f261e543c885a710160a0c149828b0ea20e3c090922302aa46e450791f90cb604d4214847f069e468c38d824d02f2307c6618bbf0e322ae20bccbf1084e21bc5de8a4b103630720aac50f024209d45ef8cd30242143c13a87a117be32dc6688c1f10e637fc36a8bbf154e01840fd882480a7014c0aa898d20361e4423f868e82ab07440eb405383ae074412a820703ae476c4c687f12036089496487910b4e062c5208bdd23f2468c3be86bd0506014c2148431090e1c6c8c981a702aa05e43e9916507ee39e44898253049a065c38c82b68317406c2d392c9044a271c12a820703ae0964138819d03160654140827505121454669820b18dd0a26631820b196d0a066d28b2f1b6509c613882750bae0eb46334275996a332c6638a3b198509c613883ad18c61d5463742718f421e8c6324259a03626343c887f1090e1d44349425583ae10ec3478791131a0742127ca79007e33d2105c5b70c4e1ec4990820b1182062c93b420b86fe4c82103d1db002a075c3038609040e082c2ed901a841700543048607037633040a581d0840f075c3e183b10376017c2718c6283af081c0eb8b530a82093c4b385c3239219ec36981a283af093c5ae91db16aa082c103896704aa00fc21f81d70f56181c3048b4f19f22c7a0ebc24f16ba075c4194255a396081a127c225040d082e103820b23962d62105c7130e1e0952103c96523b62d5400a8b51040e082c5ae92c916a6093c0734255965a29045ad424f8c4e14f42d4824f0c96239447188c11ffe155c21486dd22c22d5c9a78b58849f16a4127849b0852131c36e842b16ad093e289871b0e96468c5ad40e78f62189c29e85a90f42369c02e8941126626bc859821701ce23442788337020615fa105c7c30346081c5a891db16aa21fc59687a704161fd45ad86d91829082e3d3887f165a2cec1038b5123b62d54609820b155e2d5c36b92f70e2e1c642e48705169d082e43f8b2d1676476c5aa8b510b6a081c3d0801516a6303438b87130e32172421e8b4f107e14a421d80ca840f2d448ed8b5503ae2ce41c3883316ba414c3f891ef16a5075e4b391db10fe2cb41f383df163e2d340a38091086245820a8d02723ea40cc087815083a320cca2e41bb874e0ecc5e441a7875a30220d1c83316960e845ae40db81b2036c7a641a189e20e0a0c3c83b001905ae33b816b05120a44a8684b5006505ce04a9409033d047e289861a822720cc5a540d38dce26343c8862a81971df481891f921c2108420f40b7889e19c43534089998a0ea469686eb011101063378727008102be38b87a3050a354406590048113484c4844047a04e47d4395810f26e1010638982db06e2075a014c01904e2148c98a801980322f7433d900100060a9c223401980321efc5598aaf06921524043401986d6003400192c9234a00a439d82b1262e0062014d1a50cfd006600c80291c360b0c7b7402985a20b146ed40199f9a38041658f6a80074b24001836b001a004c00c807d00f20c7c010807900fa4a340578a008033000c34b8487087e110c23884830852004c001836b001a4694964856b0d2249a400c879913262fbc790802b021a045461f910d02de0e4485e8047040e02f405f8827023e1cfc1278eca803349a43ac82a68027000c6988bdd08e2110c2438f210026264c0b786bd2129004e0018d310886121c5ee84711e42425c800836b001a4b2403d807d004e01e405b831f03a20a9403680410b06274a001c3b9008a2abc00980190052004c00183b9155e011414192c913261f445078cfb0d1e18aca56827504e6120c23884870d7a383484a853101121a0c64f40898fea13943b2859d226202241f4921f23be15243ce87a5002a2414069802b0476044c1d084251852330424b8bc88227057493d8c1681db164c65040d3802a00fc4e48ff30b6a21e468689a1216502262ce9131080500a60098003008a00a44c9868f090647aa014c01307722abc0228019a55a00a2009c3b9155e011496480d30ba201ac0d1848308e210ec21f8013018603144be80290e860a3ca91807f00f2048ca3b939f0f361e541fb85a100da4a4400c8173147d004e0d1868b086210fc21d80d300060ee455792c911560494395801304e61c242e8806b090611c4044803f008a0ee4076811304aa061c33188690ef227220c3d27d077230fc0b9c29f1d41044e0d08663030e50240ab81ba81db011484b859d0f4e1894130825903410226384927d008a0ee4015867f0112425c2ce8c3f04c203b2044c67f005601141dc8089034e055c2ce8c3f281203b675080ed02e5022633f802b187a24142b580891d4230fc25b8663139a1ebc00a83ff1dea0fa411d92ae81130224105811309823a0434f8e6c849f081c08f8255011228942608d1d0e3a346a009c1a30006) (ReplayFast.packedGroup 6 0x171c10f416b82d601320bdc7171b01044e0bd811319fd06361f3818c82f71bac064d2130191047e30f840a82270ea465740e18e3e105a028d3690226017c2ee80e10bb605ec5bc85d51732169c06585c30226053c5c78715140a2394303842f16da238c7ff8b89023e2e5c5c487cb00a21fa20bdc1130bba176c21c8939031d053e07085dd0bb6170c5c485d50c4e2e3a08fca0511c63ffc2b4411381c2176c2ea85dd171e2e642e18b890226238c7ff862716f651bc0154113887e27ac309854301c2176c2ea85dd19622ca45c78b990b862e242d3817b26ba047c0658113029e1e8c1f28625021e28142ff8b79093e2f9c01580ff172e1c3c5e9411fa6ba265c14581390066189c502864b023e2de20bdc43f01c2176c2ea85dd0b862014015800b172e2e643878cb116522e3c5c48b5d02f6032c3d183e5242905ee0058b970cde1c745558aad0b0e2de2070c5dd01c24da42e44161a3ca0032070c5d50bb6177407085dd0b4e1e9c0b086d90f8e24847ff817b034615a45348b7717ce2e420d1c43f0b8617742d38b71170e187c5f3875b170905ee21f85a70f4e1b643e389211ffe05842e185dd22c21b7c684867726f629a438d904716e905862e185dd0b4e1b6428a86070e2a1e9c3e3944b2072248c494892b0c4a189c457880911d60d944bd897702f6127c8da81eb0655032e065818e8227150c2fd89eb26ba3322065c2250226058406586eb202d058682981128197005459f8b4316820e240b0818f0fda1bb45a08bf111824b1c2148a751a6245845a280cb02ba144c393841682c30584375811282c32d240d18b3f16820e249c8801528f62d0c25c853d0f62257c4ad8be70876488c5a291610cda1c84534815d093610ac9fb89430e1e4d6c0b088c1123210345668373007a1fe20d1cb3f16820e249c8801516862cf4607851511ca2b9420b88c1168a1c7c963815d08521b7c8b0419d8c0e12920cbd3fb02b90656a30869083271094638418f83a2068a0c6c60f0e3220aa0bccb79296e2ca20b4c1d91c11012ea33929c8093012402591f682ab00b432b405d84e601720a2d34f097a1962098c95d07a5017617b93992351007e0298b5d18e221fc614801f06f2409c8fa905713e20a4c1458131199a2f243d083e70c1a30a45378a0f115629d45488ce71aae00aa00fc87f185229bc659805d071e0e344f88141028a04c4141828b199a05a400f815482d31e845378bc9185205a4660887302ab283c673405d90fe30a46598a6f0f361e543cc837b06fa28b44558ce7003e09fc25a8d2e80a7476ca2b817f03a201743048053002901760bf81550572017438a851502f20e9c0bf81d110fe007461486d10dbe0d4c015920f0d4a0f9c1ef83e903762544659417982fe055415c805d0e2a074443f87d50f420e9c00e8c29199a1b441a9805f087e1ea40dd9007121a02141418d9480bb05fc0aa82b903a201743d083a702fe00746608ccd0dbe017c8a4802b037624bc66a405d82fe055415c805d074e007436886df02f20616390802a82f305fc0e8887f288630a4660851f07be06ec6598147039a0244178893680bb05fc0aa82b903a221fc02e86d10dbe00ac39083a71aa230a202ec17f00b905560bf86e900b905463bf815c81e7431418e40c9803a476c06483a701c34fb45c740c9803a0e84030801d23b60e9c5a14061803a476c02e89c7131a1fc480d89e720a6202c6898b8b0f2a1e442d385db0ea22e0c1c7801516fa37fc090853d069e156446288bf10e23ffc0308b8d0daa24b43c14061809e0a0c4c18a41166a488c67d8b73026a20a4593405d874e00768ed801d27da336c8ed901b00ba176c00a405da3b600744c687bd0f2a1e4c0eb805d00c230841f383df17820634657405da3b600740eb805d00c30094030405da3b600740eb8c2100ba01861d68c6880bb26343de8ccf2036169c3c88795071e176c090808900ba1c649118cb880a7017c0dd40298e6e205a00ec053004a510c0148a47028e00743fa8458803b014c012944300522e6c1be838f021e05548ed8a4706d60a4c1458af106a2051c21d9161008e19a40eb81bb048206745f38207003a05e43138c5b049e23946668d191d4d007621d916117ce1cec8ed8003003a01840e38c41031e19fc6e7401d8406302c00e880d24c900a60aa8053004a510c0eb91db032e038434d800300520064557828b030a0d440ce80f3145a0e2c7d280c881e7081c0298155032e03840c991db004a510c34d818506a20064145829300522abc0eb838f02a208f406486bd141e04d408780f304c608ac002951281930ecc0158ce70daa03220a8c053071e05540cb80e100320a2c0ce802528861a6c0c28293050600a45578003040e075c8ed80611bfe07cc0fd89cd0b460544a318e09007e536c0ca415180a605540cb80e100060064145819d03ae01841c7829302a204d4548415180a605540cb80e1071e075c8ed8207004a510c34d8185024206ec0a88241034e45820fdc38f004a510c34d818500320a2c14987f50d7a283c1af8ab5026a14946a5815083e70d3c090835128862a9c3fa8a0f080604d408783f3047206ec120951306da10a4240419d804a06741c790bb21c6217c0f383fe833b0094a21879906fa22ac3474193804a510c34d818500320a4c0148aaf0006118c1c781210316)) (q (ReplayFast.packedGroup 6 0x407426e9216821714d41b3877c821318346a84103959a230447286050b52189c53d864d07d208f479e41018b2a4c5c20040fb90fe03de3fb82610e72008c19e847481cf1fdc4494039a3b600e407b85fc807303dc07380fb0b5e00e207dc0f7075e53e201cc1cd074a00e207bc0e70d72341a073c0e70b4e00fc3e180f7087a476c419880710fe16cc599871307ce4fb41d983a90f562d4a07bc7c30752219a073c6bb0b4e528400a40b1a53e02c2062c0c5138214ca063c0c7056a0aec6d840c79b5e0b3477240839de20aec6dd405b87be069a02bc0571bee0aec7bc4057856a148201cc039044a336a01cc6b9139100461f086090c4e1ec42b5863f0e8e039c25c87150a2a04a40b487210e461c9402d889b21660a5c48e89330d62416c2d883ed119a220442788b304863bec008803903860f040f1821b02021b3429d849f0c0100e6313860901ce1c5428a863f0ad61ec41f084b9025205a4391872500b6226c85986b120b616c41f6891d110224cc45982431df61d1c390884f0022015c14b88cd03be0edc04186cd09a607dc24f80390606040c2c081090a76460c30040838c4e182407387150a2a18fc2b587b107c212e409481690e461c9402d889b21661ac482d85b107da247444089331166090c77d87470e42213c0088057052e233441581df076e020c04292d902a6031c07b80fb020215bc08491831b7e11dc79841099e0e11dc6db41018b02104440040fb8c4e1c9439087b10f1a0dd42c0830308e624f207bc53f06ee042a02bc3e103be0edc02b808503c63ce48c18f0d018f0884401886b001e042416f83ca80af12e42698e830072461c70840118972077c1db856b24e20d5402b863d0a12143406381e309a610a401c83030022461c70240c7818e03dc8c18f3313e63cba07bcf0b13e63c12063c57510063cbc08081dc80af12e41f08233046e031c76b80570206200c0fb800f0212021413540c783be07840f1821b1d1a11b4720405b87c2039c25c87150a2a05a439287230c7e15ac3d886270c1204a43a380f724e203ec1208243047e016c0c4863d1b0a08cc11b83eb1ade086c6b5405b8a1214346c58d8700ee016c20780c681f715ac31f80f701ce12e43a3927107c21c5428a81690e461c843d886270c1204a46ba94070a1214346c581c51b0d03de1f080e709721c5428a81690e4a1c8c390863f0ad61ec4313860902521d1c6c780f71aee03ec28084ff1b1236340e2c40f21fe52ea07bc63f0482090c11f80f70a0213fc6c48d8d081e01dc27d40f78a7249b407b80f11b0635646b2805522b620440e241698e8e182431387b10ad618fc3c789af2076251c4a4880911d61d7c32781691b26363c282853901ee0b446ac416983be49c41aa8d910a2218f41198d6f03c2078c6b4846d1ac504a63a386ef0e3e26bc094927117d23642094cd93149a363a073c0e70d82039c5f3843b07c205a43a3856b0c7e00ac3908a691286252444188c111d6094c0948b470e7504a65f383e102d200ac534894911d6316c4a1894511ea220c09494cb05ae3824101855d1a6d080e028921882532d745638ccc81cf0964313812901ce089468586eb24262dd454d8cba81cf096430482630b52039c10188e518b61a644b84263844a098c863894911d6316c34c8b6e84c708941f58cb484b30f840b48aa3025200ac073946f1a1d039e1f086090c4e1ec42d4820311ca250c62d864b0fca1d2c3f580e6840723045eb92c682d31824313820314b504a61f0872114d2250c4a289491106230449288eb0252316c129816916f22b1c68741698e4229a44a1888311822524475825318b608940b4425387c2182431385a90a7a10ac2ac89cf0c9905a63618b6e82531ec42d782030f8d038633b870918aa323c09440b7880a3352056c0ad23b6038412980b70f761f243de8b67169a044c5b1862702d20a746898fb117c20cbc15f40b7816e41a412940b784a62d9c05b890116d507463f686e703a102de07091db0226094c05b86270b9e2d8a05bc7210f5e03842d391db022602b4129896d12d22dec4a18945128e252446088cf11ea202447582b300a2173c5b0801516c61e84566864d0a7a4b1c05b8a1b007a4fdc33989190d5209b41cd87fe82d30e8406540e1a542094a056c253044a094c5b080ad16d209640b48b6b04c61b545b38be720d62d7c08985150b520382131d1db002905a612c8b6123b6044c2d48015015a2da412980d316be1c440b48b670c4e1c9c9ad849b0976105a12cc25320a62d8a0b4c6e104a502b63689161085246945b08253015a2dac3f691db02d2044c00a871b225e2d8c12ac5a9093502b6368916108522d8412986d516ce414c45c906b16c62d7c08980150a2a4cb42d480ad082d094e5b683a91699093e1f593c68027004c24e424d83362bf20b5c97d02d5019e3828066816f1ed405b4149806a0522098d477026108e638c8d40843f043461c411d8e0a047208fca8b023d082e5cf8cac840f01c461842038b5e1d22018c03105f1080638a87a883f71c5442041f3852633ea0ecc6072545075e3878bf880830f7c02040b5816a380c15d8f90832314540c841d182d246920e6cc69139232841d386c31685071e2188a748377150c4f58a7d09e6080461b41a78e2e24ca0d1c37902221e643ca879b0fbe22dc21b8e3f0ac2) (ReplayFast.packedGroup 6 0x21bc000879f02262a0c4ef87f52296269c0c6870514e1044e0898b3b0506047c07889da823f01cc038807507be0f2c187830706e21c641a78a6514861fd437490a082274ccc03989d5287e281a078c07300ea465206ec0dd124604a43a389211ffe01bc43f80f10e36044c0ae8a07049e282c04780e1009a54340e3812482270ebc00040e18e760bbc04680e081e3044c06e89230252220c0788136822700044918129125223dc33686770cea297c01f81f10e424e0a078c92311064ccc000879f01e2044c8cb94090c062e8409940f191064ccc457884900e601c43ec87d70e2a03c4099821d03ee04840a591a7156e047c54c414b94e2047c539413790fe01cc03a815d140e216c8ca8a0a8227248c4578883124a00043cf807700e24ccc08986cd01e204cc1f28609105503c604a80f1234e2a62099c9c510b6269a089caeb10b6044a06ec92311f601dc03a91e101b904ae10e89a6825323ec98d40dd8002248c437812914be27d43fe871701b904a603980011246220c4248071025219dc0958b3b001a05844ea89e5266608744ef8173133104ae4908fff124622bc09589e31df6476c4f6412b8cee00046ad861502c61c6c1a2925302e64f4409b4129924621bc38b81290256037659d828301b904a6491886f0e2e01d403883e3061e0a0c094412b8e2e248c457886f00ee01c403a812905060c3c1f383df133e282ca0481cd0d9a0ed45084129830e0002078c095281229c477d811281bb01c403a830a814b16a45f8405b911634f2004c56d0f9900068ed805b254202940fe80a50002002495087f101ba452c11040dda5421fc4a6680ab04364a8403980710256087442588c3159a179c2e7897a81574a842f380ca814b00040bf8009a542414c2ed91f50242002405280ab02060e9c52440ab874e2952052c3a7149d002695085e70bb6414c4ba897b02062602000d2a10b4e0294004800101560374078838520a641a42ed85e703e20054094813312ca25d44bd89810206189c00883eb105a365a099c3a714aa29240ee8a4e825328f41d3896c81e3037495087f101e204a409985db14e504ce505807300e21bfc8a589a682531c543608a7081e3037495087f10252452c09981cd0b9e03c2099c07300e24ccc44388891162213c10e89b91df608ca094d2a1025202242ef81e0825303740949333110e22c477d82250fe246ec5464129a5421fc450b85c501e328748a58011133d037606e80f115de2a0c532807300ea0dc41f583cd1116252c863905315b103c63f8914b241a03c437386770d1e48340e892a10fe201bc039807100ea034c35e847f203a0ef41e1942905ea00141188e4881e31b9c3f8806f00e601c403a8705145a0a3c0f9859f071e0bd40878e4881bb4a843f8807300e201d490e812901ba240438285db0bce1bb417287950b3e279c1c7945f0526186472440dd80ee01d406e81cd02262bac999888711fe1bf409940dd81ba269c5058a7f0c120f943d186e7147a0e8c3d9896d1d2e1b8453b8a4103e2189c5ed89de81bb037406980f100e601dc03a935302ba281c1f5908702671b840f840f18c12181c4d540dd8dce04cc360836323020f0ca4584cf01ba3e8c07888fc82671b9c3eb92a10b4e1fc4099871302ba297c99983a31106262c5f88e9715a504ce37387d72542169c3f889d513b64ccc1d1888312ae2fc474b89e882534874039807515de272c5418b0d0c120f840948a3126a61c443608a9c82534a843f890532376176c2f3887f15b22af44c88c3d0645016e03b807502d6274430b805b146e04a4589813315124ccc44388ff23c206ea099c129162605ac4e8861715ea024453687b303760754039807700e201d43a3871f02962c2c55183e90132104c1eb876f1ca504a602d8a3702d6274430b8af500e601d48dc8b19025202540478aa31512181ca0a412982d6274430b91b91632016c51b87a315ea01dc03889ff07c61c5c53681291512067c55186cd11660762094c07300ea4d4c30381331545016e0b589d10c2e2bd403b807102522a8c30381cf23722c6436688b3122a017c56187a110fe27fc0bb805b04022a2436881f583ca47fa0e7caf502522a8c0b589d10c2e2c4c0a581bba3722c620a5c07700e201d436691d123c104a60b589d100ee01d40a587051586005458c87a105b22c4c09491e111fe245c04a89ff033e0f7c544416b95ea05ac51b81bb10fe27fa0ddc1bb0e2e1c6458c8705154506ee1f3860900e601c403a81bb15861e843ee885110ea07dc4b7830e8377182403980710c261ae44ca824103ea21444778c5b148a2b7a0b5caf50c1201cc03883850f460f940b589ff03761f7449986ff10a222cc56181f704722ee20ddc9ff03be1c5c389871916322c4c55181cf016105ae1f287a315ea18241218ac3037622b4458888102d6245a121c07300e2087437f8847110205ae9998a8904862a8c388816b1625090e0378705011a2c643878b1283771e8c57a807700e201d49b48b190d9a2a8c0dd9357162506ee2548445037508e621480770472111455142338d8226aa110c5e712a9086e2f3897483fb179c4c041e182fe26020eec721084d05fe1d3817f031e075e375801c838b1ecc0eb40f381e60ffa03fc07f0b75069e41c820a82d319e4a404153982e07f41054129a92e025468c40f181e2))) (q (q (ReplayFast.packedGroup 6 0x19f41d68b5d05ae427417793cf196602dc0088bc904ae016c1f483ff24aa49a202dc05b21a5023e1c28091298e00ac36a808e815f024436886df011f0e840338c29011e19dc1c294c705b2330438a80ae811f0e141f283dd1792023c03840af870a531c015812500ee03b41d087a31886485428a80511956330203bc3a1075a01dc5ae40298e6e00a41f794de81230e840338b211851019e1d083ad16ba2b1c092801501220e8403386ad19cd02461d083ad16ba2b1c0338ce7050a0e140c98bc90fea0f8c3d18705092e3302033c3a1075a2d74092806700ef2b1c00a4067870a049407683530e2e0a141f182fd07421e8c4768917200a243443882d7062201dc36a802b17ce330428a80850ebe2f2438d8e0919ca024403340778f461c5c1a983e311da24341c28201198202bc6a8807703a504961d083ad16ba09843fb8a6f1a99048e2ef92a0823f1ee40e6949f0c960e5c652411384ae24d2080c7f1138e0402078c01b041903a655880eb14f608f40ad8ae681c71b0c0eb40098fda1b9c00440dd8f7e05bc0198c0308ce0ccc3e7859a815b47d483f40a38e76448c1a5812717c9020600e83a9001501f61a1807d1142284a03bc71d032d01d6426800c80e332cc1d08c7e80df2b1c482406787420b2465983091851017610587152376321a029c3a90742502a028c39f016d01369cf812280971ecc9a840499ada012c0a68139009215143958afc809710fc0af8293051615940298050809310fc4478053001501069bb81c921b9002e0c7804916f2002c056887f166e1c641ef80411732012c0158ae90daa07e448588091ffe038c5bd8b81029e5282025c041173201245bc887f166e1c6400586df009613b48d28b81172e2fac037404b8dbe21fc59b804117320d4c00580ad07be01245bc8719132e0a0c145804b17021e8430580e310e6019c4388b29172e0c448b08081266a22aa025c6df06b2014432986d2808321fc59b800b015a1fd48ed8b8f008200ac9bf804b17022e5c4a68b5c80831ba443f8b3700922de4005804d051601045cb91cd0d5a19dca1a916117022ca424f84290f42097a020c00b015a2cdc1c28041003d01368ed805d15521234a7980748093012443f8b3680931c145cc8be700561b54574800b015a012459483e10e2e07e448688fb1d4e091c5c08b9700a213dc839404980be2e043d087051732002c05691db17ce025402e802b15d22cdc36a83df1aa1002e005870516f201c45c0860b00160124147804d20022e5c015872700eb476c5c78b810dd234c400c842917120bec24d404980162de40388b810c161e841bc8997166e1c6403a8b29009205e41f38933109e01dc1ec81c303b607dc0f991b280ef1ba41f3871905ae09249928283058a0ab4246903f1cd501d68ef81770dd207d2038c6132372002a02eccb100be0052005c05d00162cdc147804c801701d45bc8b990016240c141807680172e641a9805d00ea2de40388379132e00ac57486d50eba242c7ff925d07d2467c1ea82f301460a0c1c8800b021e22aa051c6d506a61d74486890b10de3ffc4148b7b165218940b34077932e51bc0e38b81028e1e844398b2880bb2fac5cb807500e22e645ae87b301461b540158d15166e0d4c02e890d12861d7c4c384a10a262cac1f486250546467c5428b8105ae2ca40bc886d0f420f9c992405d9732028c36a802b1a2a2cdc1a98b5d17d601d45bc807100ee251c404875f16560a8c5c087a10c1623b41f38b292652017203bc8fb0f662e5c0388b99130e12841f48625233e0b5c8f0849f12a20d9403b40a396ba1ecc5f58b9700e22e641bc80730056345436f8b3703f2242c7ff898707d2467c1ea903f28aa0afa03bcb2913ba2e02039c073175d01d60388b9906f20b645cb8beb17ce00ac36a866f16ba4e0c039c8f311ee23ec4a3922e80e32e644cb87170e1e1c5459b8b97011a2de2037c60b0f4202b459b859706a60f7c99280e30df220249ea405d96f2158c5c0860b0f422fac5cb8b99166e0d4c38c805d00cf2cdc056859707be401202ec3790fee096c0ea91ff206618c420a934b1ed5012602480a2807308ec8cf84c8800300e400083a900020ebc503403980721c143fa887f1676019c35e86e90fc20a4c04f82f511fa17c4399403980ba0004037803f250200e403880010752297c59d828b04de148c0f8407180020ea4532406f800201bc1d483b3167619dc14589650526083446b88ab0839017606e89211ffe248c000879f00de01d4078805d10fe2cec141806713f211a48ed807123da2a7412489cb02ee153c395407195de27e4000879f161a024456889ca80cf2cec149828b10fe01bc3fa86bd03e61ba4779802f0fea01bc0ed81551346320c44c83f11366352a02ec0f1022601743fa836300de10041f883f301d1017602e87050d5a1fd43f0807300e201d423d806700ee17c4724407780ce0004356847b001a0bcc381919313524d8c2258077218a060203bc07300e239344c78e5280cf1ab423d86770e0e206444c90c528521fd43b3840080bb000435687f500ce01dc382800d0dd2017203bc001007e01dc03880751f7239c436d870505b9019e5f180668227000451883a514c903c6491892511062124089887f023e4ccc0788a06823f21fc03980711506282c3fa9369229604ac53941139106) (ReplayFast.packedGroup 6 0x29c8a9865f06d1017e1c78eb3079e04b479340198fe20062029c1e9176d007600683a700b6032c0098def07521b0c035801d0056017c001805280bf001402d820b001a0ea460b83531f0a0da419f87211f69014e00683a700b6032c36183a9003a00ac002820b1472004c6f7806b00a60afc7c8910d00da48c41f5872112c6082463f80e11f69014e00683a700b6032c361801d0026011e00683a90056001402d820b0e42028c7da403f87d601c2012c5d1279e119440789c0803f00341d3805b01961b0c1d48a390cd5007600683a700b6032c3618024802700140068013003a007c0298025801a0ea433a922301424f3c002805b04160e9c00591db039a181c28a8ac70043014400683a900b607343138c93028614f408f401f803a00341d483a700160b3c1648021000a1ae4078801f1a721e84012852f17361952017c5e301ed007e00683a9074e007400580690daa00ac27380f115c100763f880770033279c36187508027003400980b5072e36bc00c898d0f7a01dc361880a803300341d483a70016004c05a83971b5e37fc010801901e200742e8818a800f527423280070d91007600683971b5e05f443f81e68033001400683a900b6014c33a83eb279e31fc5509231032a244a009cdff0042001400683a9074e016c009800b0032082c0298675279e2f9c60c80a10bc6073428a8de918a2001c67e40199bfe0fdc1fc8005003221fc5524019801a0ea44da8013074e002c07891f502822b82009c6c3131a1ef43c88dff07ee370c002800d074e016c06591db00c2009491189cd24da06241ed4009a5765362002d1db001a0ea41d3805b0fea004c00580cb01a61b84373800920a64a84480810110fe510c0858061051607cc2d385db0f261e543c8838f12c200bc8fc8121021e04d4214847f23461c6c0c18019000a136428884d6800b4a84480879123f211fc8d185db0fea1f8414186e70216414c8ed942f0e5e00142f580b307d22cc45bf829d003a35e46b886471af50076480879123f210a495085db20a61b9c00e8b6f02062dc200cc87f0fea011c6418d4a80271fd48ed800d0752016c37486c31482004c0e68a39182e08b44828c93002a1ab45db803f032e007c5688283014a00641cf403f80b600341d48c170dd219dca1491610c56127c214825f0141007e00683a900b61ba45208a390d5a2edc60b87f508b202844fd91b9069e196a00eca6714ae27ea009c6e9148203c4a2181f32299003600680130b0a2cec14986e903e6083400e401380be003459d829310fe004c00f813d04ae2384054862d013e02b41ff401f80b6038c00f800d16760a2c2c2801301e222ac62086b910fe00fc5e38b9d177a0d4c0339161178a039c756868080cf016c071801f001a00fc5e38b3b0516161400980f111560a4c4c988d70dbe2f0c137841d1789017e02d80e3003e003459d828b0526161401f801308762f9c07888d71736264c033805f17862f1c1378bc480bf03c409e82570c4606e4104822f145205f201fc01300b6038c00f800d0d7203c401f80150b0a2cec43f872b05160a0c2188c4100be143c03a8c1d184e306c61085150b6a4fa481c8c230c4e148c60f40758f4e00543cf83e7219a2eec588887318ae148c65d405f886231045f387a700be019e25884e080bf005402f83e700ce332c66c8ce327124bda033c79f06a61c5c62b833919b9017e6138c2304de309201fc00d0026178c07d401380b6038c00f83b30f3e00342e480810db221fc36f8b2d16ae0d4c38b87210eba243448789252502004c58f950723b62d52009c5a700be136c52e400d80b605fc065800d0d8631c2006c05b00ce2e9c3cf87c30026082c01f800d12e60a0c03a8873181101d602d807518ca1f0c009820b007e25cc38a8067174e183c36c91db039a14542da93e9207231ac3138ae300a101d602d817f00832b1c065403f80b605fc01f820318c900fe02d806702fe032c17581cd17ce2a4c21d87c30026082c36c85b50f8e248c01f80ff034d00fe02d8067174e05fc06582eb039a18245f38c6b0f86004c105879f14120a5c630826f2a0e05740468c088027016c0338ba702fe032c50486e923b608b452081cd002a319460485b5007e02c4294843b0ba2004a01fc3e70f4e00344b98719219a1afc01f8c4108860102033c6ad00b6019c0e6807718e205fc06585d318ca16d40ef8a0304161b640488be70dbe25cc03a819d0ba2162a048c05b00ee31c436c8067039a05fc06585d318ca16d40ef8a03152631ac3e38929033a20244b980950446302203ac6d900b607340bf867517ce01d44b98515033a3fa43e38a970f4a4ed495d832880ef016c0bf80aa80b70ebc02d406782fe27bc065405b80b60e84071405b870a0244a6383a100b6339438787a30e3e0494076807700ce00ac36a808f00a202bc3c18b7b07d218942a480b70eba2624486807108d647545e440b7869e0ad489294b904f102be36a871f0e1e25144a388f5101252bc32c408f8daa1c7c38786270ad205144a382b51221019e1c28091298e049403b80ed0742016c672871f00ce30a4a378ae314ea333405b842904a9016e1c2805b024a03b202dc38507420244a6380af00ce30a4047867d00b61c3424f916128de2b8c5f38429199a02dc9968cc080b70e1404894c70742019c61480af011e)) (q (ReplayFast.packedGroup 6 0x4c15f80b51f7a467c0ba8019206212fc1c7802b0866235a009c287051a0034000829d07520e9c009801d1bfe05d400c80ad071e002c01595230ff606bc06e401d802608d40068001053a0ea41fc921f0fc247d48fe8175043e42ec2bb8007800e00aa009c287051a0034000839905760ad415e8ef91b7240c418c83611c86004c06091fd243d004e0068001053a0ea415e82bb073236e400c802b056a3be41fb8edf053201641d388d708be3c2436586c9071e1f3c0da8f131e22086427c8645040d003e006800107320e5414e82bb056a0af41d483a700b6032c00780131df236e41ad83f707f20114361802b14720094028801f039a03aca668c928027003c00683a700b6032c000829d056a0af41d480131bfe1ce40d7910d039a4a847e38f4d00561924322831d18fa3f2c4178ac08027003c11a800d074e016c0658013131a15dc90f879524620f62009c00f046a0fdc1fc8319001a0e9c02d80cb00020a7415d82bd000a0ea4105802b1472004c6cd8dcd229e0074301813f0c3a40240e680a10a2a001c010401d94722edc0f181e91b8236a41e79231022a013c4db8156802708d4022802524621fec1ec921e801f00341d3805b019600041ca82b5057a0ea415f80b51f7a44340ba81af0632258c7a88ec1254239ec10780528003001400683a9074e016c007806505a60b344da8dff1afa000415f80131e8a0ff407c885f014e3acc00e82fd06b60c648b28e6b01ae04b47939231022a51540ff92fd0df618442bb919f1cde07341058bb700ba02840f78190803b003c169800500ca37fc4da80131e8a03e40538f75001a000415f83a9074e016c1b4833f1822007406581ad1c12406ca19867f10a60f4a00ec00f05a601946ff800500263d1407c8369067e30444da80a7001a000415f885f07520e3c3ca8853131a382433f4013801e019400080b5001a0b4c15f8dff136a0ea41d3823d042e004c05e80ef06c239ac01a8029003a467c42b81df03c62fb200ec00d074e0ea40078065136a37fc000823d002602f41b08029017602d416982bf00b6032c8c9817d0aee0fac00e8c7e8053225c92984030fe2002c01490dd0cee0652014c0f103c9004e11e800f00ca37fc4da82d3000a029c01482fd0632004c7354029800a003c0328dff136a029c00083691e7a00a201ed19302f900a600683a9000a003c0328dff00020b4c19f8c11005226d400e928d154e3dd415f83a700b6002c01e879128d250cc33f838f280a44fa01ece09286619fc1c780f115b900a619f87950f32214c4c694690cfd00768cf8bf707a5004e007803500ca000405a8217047a003416982bf074e4b6420d8eb303be078c793807b2462460c1e981a30805000600780651bfe26d41698005001a0e9c1fb833d1e8a004c4c680c900523e9c07e836905fa000418c8e6b006a0072000c001001e0b4c00280651bfe0cf400989c7136a263406480291f4e2b1460880fd014e3dd4198836905fa18fc3de879507ee3d1406f83f900aa2ad4a3989b3076e51dc4ae8fb111f213a410c82e080531ef43ca83f71e8a00a432380bf17ca3ec405383d90bda485a014c63f0c8e06247d84013801e0b4c0328dff07ee3d1406f833d07f20fa4002800d07520e9c00580130d7200a45528369248e03bc07e8e6b1f4e456c409881510b222f48808fb1007a011c60381e3010a3c9c28c85f509d63e82023c00d074e0ea4002800f07d20b4c0328dff07ee3d1400580130d7200a41fc8aa5248e0cf41b480ef1cd603f47d3915b10262164880803d102a22f440880df1afa0b1c1668055008e00d412585150291011e38b81ed03d6021428f900509e2068411f8516807b317c5d28c4901161ecc38a81eb013500a6009800f00ca0a3c4da4013801e0b4c0328dff07ee3d141f489b5059a001400683a9074e016c1058a390f66004c17e83610632011c7358035003a00a40ae81a7130e00ce38f9078803b0844118841b03c63c9a009c00f00ca37fc19e83f907ee0b4c4da800500b62a941b49193002619dca149161032a25ac8a785f12069004e0ae92370e3e3042007c0131bde00341d483a7003a006400580671e8a003c1c9838d204e505c7cc8175036a0afc7778fad079e28547938fb10ae6191440f869c801f019c00e80131bde00341d483a70032002c03580610066048409e838b02ea0afc44a8eef125a0fe4007807908da42ac18b8761085a00f41ec86f0807b024c220400f9e8a3e140728215001a0ea41d3800b0d7239ac01e8f2700f603cc22090c5076e25747ba84e9064a0c0442e8207189249d441a8a7b001e059201ec21503c6041c122403380ce01843ef80131e8a00341d483a71bde007400c800500b647d475980331cd6083c06c81e9180e2f641f58f9107f24df402f4033803a0e3c1bd879900ce01840098def001a0ea41d38019001601a40788079006600f41ff8acb0c5900f600e800d07520e9c0098def0032002c0788069071e0dec03c80330f321e548fa87df00ce001402d83f91f0a00f411883f506961b1c7da870b0cfd00f67598f451e4e082404e9187007a10b47ca4067803a004c6f7800d07520e9c00c800b00d201ac00282510362425c1c791f5057e1e543cc8be507ea20dc1a586c71f6a1c2433f4061803a004c6f7800d07520e9c00c800b00d600142018407067a) (q (ReplayFast.packedGroup 6 0x1674312801713fa008e00683a900b6001410586d100561a5414e8b7b0506250c4a28949004a2194475807105aa193c3ab829680270e3c23e8016802300341d483a7001e002c00180010022008c01480130c6a44941ff8007036247d4204838e800f000c00680c707320e5c0034029827a095c0dc4013801a000c1d480050002003c1d3800b0022008c00989b10d720054368887f0dbe00ac00e801b8c4e350c6928bf30036313200ec01517f6353c0448c5300371c843d0851e8027008c43f80128023003c00683a9074e002c00180010da2001402d80510416006c0e686271362004412b83ff08060d3c009835b003a01c43f78947101207ec05089d9013217d43c392b4803b07541eb83151909004600683a900b601440e68627000a082c1d3800b0da22edc9b0801118fe007431a912528e618f42848029182e08ec51a835302f614540504029801a0ea402d800504162edc0088c7f2992057404780278dbe00aa00ec20b069e004ca64815d034e00cc2504013802632a200dc00f001a0ea41d380230015003e37580008007003c0018f3d20a600dc9504019a4c62bf414388d6800f37841668f768007001c00780010032007c002800d0752012443f802b074e002c026801302fa1a6c0018141027a09344c9879d08620e2c8034003800a00341d483a70016004c0be8023009247d41c9868d0d120a4c395828b00361edc14e815b25ea117424f85e11946000c682401b883a320200cc007001e1e4c3ca80190f7e48c40be8237071e449c2fd4019800e00341d483a700161e544f88791001e000400287c110fe16642c7804900322c6c1c7838d004605d40d281410d1a066c145849507fe52043b88a970a3a01fc1e98c808033001c000800d07520124015829d10fe1f041d3800b0f2a27c43d2800f02b61b443908003003a006467b84c905562f643d08108803316643ca89f10f22409c8cf91f523fa1a34027819b04e606940188c94800f003c0ad80010da2001400683a9074e016c06580190f261e543d280070416006c3df802b053a1c840018c7f07aa008c0378bab03aa00545db851f182e46840ae81a700e5009600683a900b600141058721128e02bc404815d03f2468460b401d8e4249742af89450f16089a00dd23102fa08a411b89630bf5006602d800d074e032c01181cd001e056c1d486c314720064918817d00a202ec0678229046e189c4b18a530bf6050c29d879b21920b8c01f4019801a0e9c02d80cb0d86006456389050752324c2e881710f6628e400780010a9200744c2912507fe06ac12b82c115f6006c13b811b092601c420c879d0c4a0dc41f580570cda154c446401d8a92118431c859a8037152400683a700b6032c0b883a90d8628e400c800f000a26141ff81ab04ba447c16082e704ee29641a688ab15c603fc39d4019801a0e9c02d80cb00021b4400283a90032007474b801b182e082c6cc834f004601bc0e6802104764d840c88d5118ae028438d871f108a00aa010c00500b600341d48d9903860e9c06581d520b201c461980150d6d007602d800d0752001400083a70196006474b8c170036273400e801f8dbe000200ece970f66082c368802b0b460a7439085d11f2607e41f5890f121631fc47a8fff0d562dec1ea844d0c4a4f4a00dc00d0752016c1d380cb1d2e00141058c17224a0ffc42f826104ae06b48f4823b26c2241462b8aaf0055006600683a700b6032c007800502fa004e5538634801f056c00d8115021a003c08b8391001a0e9c02d80cb02de004c00e801902da046400283a9003e425c1308257035a0b040e68097240a4a841fe8015120a050c0288d991819007e4b18c8b07fe00341d3805b01960ea49f991d900e22edc1f593731c95006600683a700b6032c00083a9000e00640e691d904c22edc1ff93730b05007608a8380803300341d3805b019600141d4800700a2082c03883eb002203ac5db8c9304ae082430f8af2802700341d3805b021a045c0078391019605bc08a815b000200141d483d50026001c028820b00e20fac01181cd002203ac5db81131925004e08a8117001a0e9c02d810d001e0e44065816f02da046400d8027005a0f5400088df0d0e004c30b8615152a461ca8582c08027465c645400f821a046408b8001001a0e9c02d838f019605bc89c80070dbe1f02003c7c92541000e5d8837107d62352000c005001a0ea400082bd056a0abc14e8395001e004c00182bf016a3ef4022817501ea40c4553928d06d21b0c19f802b10a600941c7803c8007001400082bd055e00341ca800f00260e6415a80071bfe3be40ba90f100020af415a800d0732001c77c8dff0006458a003c00500020af4006800f07320a7415d83a9067a2a9c4e6928d07ee0da473180d501de03f46dc8d9b003242ec0d4913f2542001a00cc00105760af46e6800d074e016c6d4803b03d200646e082130209006600082bd0576384c6e6800d073236e414c8059074e48c408a945522ee070463683c50b1a0864132820680273e642238f6d067a41da007c00d00020e6414e82af057a0ea41d3805b001e111c77181750726032c0d792a1120600aa007c2fd001a00041cc8395056a0af41d3805b001e0c4c18b8dff1f7a3be473b910d02ea036c75d812d218a3caa007c00d00020e5414e82b5057a0ea4007828d050e) (ReplayFast.packedGroup 6 0x683a9000600046899069074e002c002839301e2001c061872b000600040e38d12800b00243ca879b001a0ea41d380030002344c834800b000e003c12b8261000a0d1c892909d233e0a8406680c31a4e06cc42f845f0b421022004c0030002344c00380c3054200341d483a720d2002c1c781c71a4d001e001800900010016001800120f6534c8674003801a016c00183a70081000e00683a700b6032c00083a90d8628e400187f704c2178c00786648007000c02d800d07520e9c06586c314720014008825104ba1cdc0034011800a000c000800f2576001c35a91a4800f0014000909d1c1100160008005000e003e1a3833b07fd001e00092bb1206000a002c00500b600341d380cb0d86082c1d4815d0e3e069c00a87b3120a000484e8257176e538463f800707d241f41fb92af063608ea003c00d0752016c1d380cb0d8607340018c93000242741e9879b0f2a021c0688349000e003c559839e801f15ac2d48627280e3fd2003c0010692034400683a900b60e9c06586c31926169c0db81ad0ba20144937862708b61942001c00d0752016c1d380cb0d860014482820b0002427498b859505522374153802b07fe02f4068827b04fa1c84384826104ae04c40d38015176e53840384001801a003c1d4805b074e032c00381230f660014105800307d200043688327039a004c00880170142145438a86a5038a17cc015815d0e36205c60b8af306a608ec037920e802f016c007800d074e032c42180068027016c007800d074e032c00383270a86048c1d4893f26c10046002800f001a0e9c02d80cb000e048c1d48a39041600440d38d990e2a02e40504011801e00341d3805b0196001c09183a900e200441e4806f12390046003800d074e016c00780cb02460ea42e988a8800f016c0078017039a0014006801320a6082c00183e900021b441d487b3000e028428a8715038a1a942f9815d00561c6c33e86ce800f004c2a4800d001e0ea402d9053000a082c0008615000e17fc61b849f02ba17840134007802639bc2a4800d001e0ea402d90530f66001400b8015120a28e4105800307d24314008895d023a075491a815d034e08ec00340118006431400c800f001a016c1d3801320a600040658011002e241490f801b144e008200dc159230606e200cc0131cde1524007800d0752016c1d39053000a005c00a8a390416032c00183e904ae09744ae8071115200640e191830096115c0c240198c2a17fc61b8150802f003c02d800d074e004c06582610b9a0662009c00d074e016c00780cb0006000400982610bc6149c24786110955004e00a805b001e073400683a70196000c1f4800107521b0c028814327ea324c31380e8801f000400683a9074e003c375800a801f003c00f800300021b44002800d07521b0c07886b90056458c43f8029005e005400e801b001a0ea4002800100060fa4007801f0d8600ac43f80f122c600a4009829d0f8231ec31f8017092200648138be1053500660068003001e03c48b18001003e31ec00286c30f820ea4015829d07d221fc01480130c7e005c24284790d7200541458689052618fc3e08c05194613245f08d7b192d005e7d58be1204e0de4234913880271ae436186d10b4e03dc453801d060a0d4c38b8356801f007c63d80030002001400683a9074e414c005802b01e2174443f829d001e409c8fa83790d1a1cac22e816929fe50ec33f90331f5e3e5c7cf85f51f66348c1ce86451e8d003e0008003001a0ea41d390530016004400f802b053a001443f86b907d21b4483f8be52246003c704867f243e1ce47c38c8106a6227462e40118ba208d411581cb08fa06fa007c5d1106e01f423e81ca800f1c7c957400380060004002800d07520e9c02d800f00160044003825715da00a41ff8a39002600ac14e85d1037206fc031812f027603d4244848f13261a5401180a71921004e00683a9074e003c005800313fa0042003c011001a0ea41d3800f0016000c000800500b6001c00980170f7e174475281b908ca06fc35785410a9a152c367859d008603d4062815722be0cfc3a089e10031005e4b1834f0da200ac522829d0ba206fc031806501ea1224247847d2406167400b8b012436008c1c6887f08060a0c85780a700720b5419a83d31c12218c9c5867f0ded008e10581cd0e421142009c007002200341d483a7001e002c0018001000a016c128826104ba004c011879b0f2a174458085a51d4a298c0de8017243600ac0268985110a044422e8e09053a00e4350867f137635fc0a94023800a00341d4800f074e002c130825d04a2001c00880010da22c04011844d08ca1184015804d130a22142d1829d0f6e00e4704867f1a3235fc47886aa804700341d483a7001e002c00885d100260974003800300020014790859d00460e3405383d313fa00341d483a7001603c413083fd000a21fc02682050e5627343788a50804700440078003000a00341d4805b041628e44bf8d2100560a743908083072e3e4a009c05b001a0ea400783a70016098411e80070022000c0008065036e06c424480131a5628e45db81cd26c2241423e8f210b3a005c312897f1a42008a003c011001a0ea41d3800f0016000c000805b224a0ffc003823d04c201940db81b10912099c00a8013176e0734482847d1e42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32613 : (runProg 6 (evenMask 217) (s32613,get4 s32613 0) p32613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h84 h91 h94 h96 h100 h109 h114 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32613 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z683,Z4248,Z683,Z683⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5049,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6838,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨(R u65 Z856 65),Z4408,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1856 100),Z5363,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u121 Z2548 121),Z7021,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z387,Z3808,Z387,Z387⟩,⟨Z1079,Z4699,Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z5579,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2758,Z7263,Z2758,Z2758⟩⟩,⟨⟨Z547,Z4023,Z547,Z547⟩,⟨(R u121 Z1280 121),Z4866,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2215,Z6513,Z2215,Z2215⟩,⟨(R u57 Z2935 57),Z7584,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z722 7),Z4286,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R Z5215 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),Z6886,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z297,Z3645,Z297,Z297⟩,⟨Z956,Z4546,Z956,Z956⟩,⟨Z1874,Z5401,Z1874,Z1874⟩,⟨Z2629,Z7069,Z2629,Z2629⟩⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨(R (R Z1128 u94 94) u118 118),Z4737,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2059,Z5757,Z2059,Z2059⟩,⟨(R u63 Z2830 63),Z7300,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u28 Z565 28),Z4060,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z4927,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2239,Z6735,Z2239,Z2239⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7621,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,(R Z4326 u91 91),Z771,Z771⟩,⟨(R u100 Z1753 100),Z5266,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2455,Z6912,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z324 71),Z3708,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u20 Z981 20) 28),Z4582,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1928,(R Z5462 u91 91),Z1928,Z1928⟩,⟨Z2658,Z7143,Z2658,Z2658⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨(R u71 Z1167 71),Z4790,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),Z5812,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2875 u127 127),Z7419,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R Z598 u92 92),Z4104,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1459,(R Z4959 u91 91),Z1459,Z1459⟩,⟨Z2269,Z6777,Z2269,Z2269⟩,⟨(R (R Z3069 u91 91) u127 127),Z7717,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3505,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u96 Z803 96),(R Z4356 u91 91),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1796 100),(R Z5313 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2501,Z6957,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z340 7),Z3757,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1047,Z4616,Z1047,Z1047⟩,⟨(R Z1973 u118 118),(R Z5501 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2697,Z7201,Z2697,Z2697⟩⟩,⟨⟨Z509,Z3988,Z509,Z509⟩,⟨(R u96 Z1222 96),Z4816,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2183 u122 122),Z6065,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2903 u64 64),Z7498,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z653,Z4200,Z653,Z653⟩,⟨(R u62 Z1510 62),Z5012,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2285 100),Z6809,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),Z7830,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3335,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z701 u94 94),(R Z4256 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,(R Z5193 u91 91),Z1659,Z1659⟩,⟨(R u62 Z2364 62),Z6866,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨Z269,Z3595,Z269,Z269⟩,⟨(R u114 Z897 114),Z4415,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u100 Z1860 100),Z5373,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u114 Z2590 114),Z7037,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u1 Z401 1),Z3825,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨(R u71 Z2018 71),Z5710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7276,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,⟨Z1313,Z4874,Z1313,Z1313⟩,⟨Z2221,Z6641,Z2221,Z2221⟩,⟨(R u57 Z2945 57),Z7598,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3390,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z736 71),Z4296,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R Z5220 u91 91),Z1712,Z1712⟩,⟨(R u63 Z2409 63),Z6890,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u7 Z306 7),Z3665,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z968 u84 84) u91 91),Z4556,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1897 u45 45),Z5412,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2635,Z7076,Z2635,Z2635⟩⟩,⟨⟨Z456,Z3862,Z456,Z456⟩,⟨(R u7 Z1137 7),Z4749,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2068 100),Z5770,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u63 Z2839 63),Z7339,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z576,Z4068,Z576,Z576⟩,⟨(R u28 (R u20 Z1403 20) 28),Z4938,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2243,Z6746,Z2243,Z2243⟩,⟨(R u57 Z3020 57),Z7626,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z783 u32 32),(R Z4331 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u114 Z1757 114),Z5275,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2472,Z6920,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z328 71),Z3715,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4596,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1937,(R Z5469 u91 91),Z1937,Z1937⟩,⟨Z2662,Z7158,Z2662,Z2662⟩⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,⟨(R u71 Z1174 71),Z4796,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5845,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2879,Z7439,Z2879,Z2879⟩⟩,⟨⟨(R Z625 u45 45),Z4110,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1470 u61 61),(R Z4964 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u100 Z2273 100),Z6789,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3105,Z7729,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3522,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u1 Z817 1),(R Z4361 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,(R Z5320 u91 91),Z1817,Z1817⟩,⟨Z2505,Z6968,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z344 7),Z3761,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1053,Z4658,Z1053,Z1053⟩,⟨Z1977,Z5532,Z1977,Z1977⟩,⟨(R u114 (R u100 Z2704 100) 114),Z7221,(R u114 (R u100 Z2704 100) 114),(R u114 (R u100 Z2704 100) 114)⟩⟩,⟨⟨Z518,Z3993,Z518,Z518⟩,⟨(R Z1231 u84 84),Z4822,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2188 u122 122),Z6149,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2912,Z7520,Z2912,Z2912⟩⟩,⟨⟨Z663,Z4219,Z663,Z663⟩,⟨Z1553,Z5018,Z1553,Z1553⟩,⟨Z2291,Z6813,Z2291,Z2291⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7844,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z705,Z4271,Z705,Z705⟩,⟨(R u1 Z1675 1),Z5201,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6875,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨Z288,Z3611,Z288,Z288⟩,⟨(R u114 Z909 114),Z4520,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u100 Z1864 100),Z5379,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z7054,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z3829,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1102,Z4714,Z1102,Z1102⟩,⟨(R u71 Z2023 71),Z5736,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2780 62),Z7288,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,⟨(R (R Z1339 u94 94) u122 122),Z4894,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2226,Z6685,Z2226,Z2226⟩,⟨(R u121 Z2955 121),Z7603,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z745 71),Z4303,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 (R u100 Z1741 100) 114),Z5230,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨(R u109 Z2429 109),Z6895,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u7 Z315 7),Z3675,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z973 20),Z4571,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1903,(R Z5427 u91 91),Z1903,Z1903⟩,⟨Z2644,Z7103,Z2644,Z2644⟩⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,⟨(R u7 Z1145 7),Z4774,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2073 100),Z5780,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2855,Z7380,Z2855,Z2855⟩⟩,⟨⟨Z583,Z4084,Z583,Z583⟩,⟨(R u28 Z1410 28),Z4947,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2249,Z6753,Z2249,Z2249⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7630,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z790 96),(R Z4336 u91 91),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1787 u36 36),Z5295,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2479 u64 64),Z6928,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3722,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z989 20),Z4606,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1949,(R Z5476 u91 91),Z1949,Z1949⟩,⟨Z2666,Z7169,Z2666,Z2666⟩⟩,⟨⟨Z488,Z3955,Z488,Z488⟩,⟨(R u20 Z1189 20),(R Z4803 u91 91),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5863,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2885,Z7459,Z2885,Z2885⟩⟩,⟨⟨Z631,Z4115,Z631,Z631⟩,⟨Z1487,Z4972,Z1487,Z1487⟩,⟨(R u100 Z2277 100),Z6793,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7798,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3531,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z840 65),Z4379,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1848 100),(R Z5325 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2521 57),Z6976,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3784,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1064,Z4664,Z1064,Z1064⟩,⟨(R u7 Z1987 7),Z5542,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2729,Z7226,Z2729,Z2729⟩⟩,⟨⟨Z526,Z4007,Z526,Z526⟩,⟨(R u57 Z1248 57),Z4850,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6297,Z2194,Z2194⟩,⟨Z2923,Z7567,Z2923,Z2923⟩⟩,⟨⟨Z674,Z4235,Z674,Z674⟩,⟨(R u96 Z1581 96),Z5026,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2330 109),Z6817,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7848,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),Z4276,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z5208 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z6881,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z293,Z3633,Z293,Z293⟩,⟨(R u20 Z922 20),Z4539,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1868 100),Z5388,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2613,Z7061,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3835,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1114,Z4723,Z1114,Z1114⟩,⟨(R Z2053 u36 36),Z5747,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u62 Z2792 62),Z7293,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z561,Z4055,Z561,Z561⟩,⟨(R u28 Z1349 28),Z4901,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2235,Z6720,Z2235,Z2235⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3428,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z751 71),Z4308,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1749 100),Z5261,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u109 Z2438 109),Z6899,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 Z319 71),Z3691,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z977 20),Z4576,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1924,(R Z5457 u91 91),Z1924,Z1924⟩,⟨Z2649,Z7124,Z2649,Z2649⟩⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,⟨(R u71 Z1158 71),(R Z4784 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,Z5786,Z2080,Z2080⟩,⟨Z2864,Z7389,Z2864,Z2864⟩⟩,⟨⟨(R Z593 u92 92),Z4095,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1449,(R Z4952 u91 91),Z1449,Z1449⟩,⟨Z2258,Z6762,Z2258,Z2258⟩,⟨(R u57 Z3034 57),Z7676,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u96 Z798 96),(R Z4350 u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1791,Z5305,Z1791,Z1791⟩,⟨Z2485,Z6934,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z336 7),Z3753,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1028,Z4611,Z1028,Z1028⟩,⟨Z1957,(R Z5491 u91 91),Z1957,Z1957⟩,⟨(R u20 Z2684 20),Z7197,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z492,Z3984,Z492,Z492⟩,⟨(R Z1206 u32 32),(R Z4809 u91 91),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2159,Z6017,Z2159,Z2159⟩,⟨Z2897,Z7484,Z2897,Z2897⟩⟩,⟨⟨(R u109 Z641 109),(R Z4194 u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1498 u94 94) u125 125),Z4977,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2281,Z6804,Z2281,Z2281⟩,⟨(R u62 Z3192 62),Z7822,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3566,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z849 65),Z4388,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1852 100),Z5335,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7003,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3801,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1074,Z4694,Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5557,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2743 u61 61),Z7246,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z543 u91 91),Z4014,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1268 121),Z4857,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2204,Z6429,Z2204,Z2204⟩,⟨(R Z2927 u118 118),Z7580,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z678,Z4243,Z678,Z678⟩,⟨(R u96 Z1641 96),Z5039,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6832,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3317,Z7852,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z689,(R Z4253 u91 91),Z689,Z689⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5051,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2348,Z6854,Z2348,Z2348⟩⟩,⟨⟨Z265,Z3591,Z265,Z265⟩,⟨Z864,Z4411,Z864,Z864⟩,⟨(R u100 Z1857 100),Z5366,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2550 121),Z7028,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3809,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z4700,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z5581,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2761,Z7264,Z2761,Z2761⟩⟩,⟨⟨Z548,Z4024,Z548,Z548⟩,⟨(R Z1282 u91 91),Z4869,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2216,Z6521,Z2216,Z2216⟩,⟨(R u57 Z2937 57),Z7585,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),Z4288,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5217 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z6887,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z298,Z3647,Z298,Z298⟩,⟨(R (R Z964 u84 84) u91 91),Z4547,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1893 u45 45),Z5408,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2632,Z7070,Z2632,Z2632⟩⟩,⟨⟨Z447,Z3859,Z447,Z447⟩,⟨Z1129,Z4741,Z1129,Z1129⟩,⟨(R u100 Z2061 100),Z5758,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2833 63),Z7301,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4062 u91 91),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1397 28),Z4932,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2240,Z6737,Z2240,Z2240⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7622,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3447,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z773,(R Z4327 u91 91),Z773,Z773⟩,⟨(R u114 (R u100 Z1754 100) 114),Z5270,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨Z2459,Z6915,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z325 71),Z3710,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z982 20),Z4583,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,(R Z5464 u91 91),Z1931,Z1931⟩,⟨Z2659,Z7146,Z2659,Z2659⟩⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,⟨(R u71 Z1169 71),Z4792,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5814,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z2876 u127 127),Z7420,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z599,Z4106,Z599,Z599⟩,⟨Z1461,(R Z4961 u91 91),Z1461,Z1461⟩,⟨(R u100 Z2270 100),Z6780,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3071,Z7723,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3509,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z806,(R Z4358 u91 91),Z806,Z806⟩,⟨(R u100 Z1797 100),(R Z5316 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2502,Z6960,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z341 7),Z3758,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1049,Z4654,Z1049,Z1049⟩,⟨(R Z1974 u118 118),(R Z5503 u91 91),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u100 Z2698 100),Z7213,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z514,(R Z3990 u91 91),Z514,Z514⟩,⟨(R u96 Z1223 96),Z4817,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2185 u122 122),Z6081,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2904 u64 64),Z7499,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z654,Z4211,Z654,Z654⟩,⟨(R u62 Z1518 62),Z5014,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2286 100),Z6810,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3231 63),Z7831,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z702 u94 94),Z4259,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z5194,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2365 62),Z6867,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z270,Z3596,Z270,Z270⟩,⟨(R u114 Z899 114),Z4416,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u100 Z1861 100),Z5375,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u114 Z2596 114),Z7038,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z410,Z3826,Z410,Z410⟩,⟨Z1099,Z4710,Z1099,Z1099⟩,⟨(R u71 Z2019 71),Z5712,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7278,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u28 Z552 28),Z4035,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1322,Z4884,Z1322,Z1322⟩,⟨Z2222,Z6653,Z2222,Z2222⟩,⟨(R u57 Z2946 57),Z7599,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3405,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z739 71),Z4298,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5225,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u63 Z2411 63),Z6892,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u7 Z308 7),Z3670,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z969 u91 91),Z4562,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u109 Z1899 109),Z5413,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2638,Z7078,Z2638,Z2638⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨(R u7 Z1139 7),Z4768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2069 100),Z5771,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2848,Z7351,Z2848,Z2848⟩⟩,⟨⟨Z577,Z4079,Z577,Z577⟩,⟨(R u28 Z1404 28),Z4941,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2245,Z6747,Z2245,Z2245⟩,⟨(R u57 Z3021 57),Z7627,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z784 u32 32),(R Z4332 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u114 Z1758 114),Z5278,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2475 u64 64),Z6923,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3716,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z986 20),Z4602,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1940,(R Z5470 u91 91),Z1940,Z1940⟩,⟨Z2663,Z7161,Z2663,Z2663⟩⟩,⟨⟨Z485,Z3886,Z485,Z485⟩,⟨(R u71 Z1175 71),Z4797,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z5847,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2881,Z7440,Z2881,Z2881⟩⟩,⟨⟨Z626,Z4111,Z626,Z626⟩,⟨(R Z1472 u61 61),Z4968,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2274,Z6790,Z2274,Z2274⟩,⟨(R Z3118 u122 122),Z7730,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3524,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u1 Z823 1),(R Z4362 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1845 100),(R Z5322 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2506,Z6969,Z2506,Z2506⟩⟩,⟨⟨(R u71 Z361 71),Z3762,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,Z4659,Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z5533,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u114 (R u100 Z2706 100) 114),Z7223,(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨Z519,Z3994,Z519,Z519⟩,⟨Z1235,Z4823,Z1235,Z1235⟩,⟨Z2189,Z6213,Z2189,Z2189⟩,⟨Z2913,Z7521,Z2913,Z2913⟩⟩,⟨⟨Z666,Z4220,Z666,Z666⟩,⟨(R u63 Z1566 63),Z5019,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u109 Z2323 109),Z6814,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7845,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),Z4272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z5203,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6876,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨Z289,Z3613,Z289,Z289⟩,⟨(R u114 Z910 114),Z4528,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u100 Z1865 100),Z5380,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7055,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z3830,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,Z4715,Z1103,Z1103⟩,⟨Z2030,Z5743,Z2030,Z2030⟩,⟨(R u62 Z2781 62),Z7290,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4042,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4895,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2228,Z6705,Z2228,Z2228⟩,⟨(R u121 Z2956 121),Z7604,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3424,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z746 71),Z4304,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,Z5233,Z1743,Z1743⟩,⟨(R u109 Z2431 109),Z6896,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u7 Z316 7),Z3677,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z974 20),Z4572,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u109 Z1905 109),(R Z5429 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2645,Z7105,Z2645,Z2645⟩⟩,⟨⟨Z470,Z3874,Z470,Z470⟩,⟨(R u7 Z1146 7),Z4775,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),Z5781,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2857,Z7383,Z2857,Z2857⟩⟩,⟨⟨Z585,Z4086,Z585,Z585⟩,⟨(R u28 (R u20 Z1414 20) 28),Z4948,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2252,Z6759,Z2252,Z2252⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7631,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3469,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z794 96),(R Z4342 u91 91),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1788 u36 36),Z5296,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2480 u64 64),Z6931,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z3729,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4607,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1950,(R Z5478 u91 91),Z1950,Z1950⟩,⟨Z2671,Z7171,Z2671,Z2671⟩⟩,⟨⟨Z489,Z3974,Z489,Z489⟩,⟨(R u20 Z1195 20),(R Z4804 u91 91),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2138,Z5864,Z2138,Z2138⟩,⟨Z2888,Z7472,Z2888,Z2888⟩⟩,⟨⟨(R u109 Z632 109),Z4116,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1495 u94 94) u125 125),Z4974,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2278,Z6795,Z2278,Z2278⟩,⟨(R (R Z3123 u92 92) u122 122),Z7817,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3533,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z843 65),Z4383,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1849 100),Z5330,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2522 57),Z6978,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3786,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1067,Z4666,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5544,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,Z7229,Z2735,Z2735⟩⟩,⟨⟨Z532,Z4010,Z532,Z532⟩,⟨(R u57 Z1250 57),Z4852,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2196,Z6305,Z2196,Z2196⟩,⟨Z2924,Z7569,Z2924,Z2924⟩⟩,⟨⟨Z675,Z4236,Z675,Z675⟩,⟨(R u96 Z1582 96),Z5027,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 Z2334 109),Z6827,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u126 Z3304 126),Z7849,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z4278,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5211 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z6883,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z294,Z3635,Z294,Z294⟩,⟨(R u20 Z924 20),Z4540,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1869 100),Z5398,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2619,Z7062,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z430 65),Z3837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4724,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2055 u36 36),Z5748,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2825,Z7294,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z562 28),Z4056,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1355,Z4921,Z1355,Z1355⟩,⟨Z2236,Z6729,Z2236,Z2236⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z754,(R Z4314 u91 91),Z754,Z754⟩,⟨(R u114 (R u100 Z1750 100) 114),Z5263,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R u109 Z2440 109),Z6900,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u71 Z320 71),Z3692,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4578,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1925,(R Z5459 u91 91),Z1925,Z1925⟩,⟨Z2651,Z7126,Z2651,Z2651⟩⟩,⟨⟨Z477,Z3878,Z477,Z477⟩,⟨(R u71 Z1161 71),Z4785,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5799,Z2083,Z2083⟩,⟨(R Z2872 u127 127),Z7393,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z595 u92 92),Z4096,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1452,(R Z4955 u91 91),Z1452,Z1452⟩,⟨Z2261,Z6763,Z2261,Z2261⟩,⟨(R u121 Z3046 121),Z7683,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3500,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z800 96),(R Z4351 u91 91),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1792 100),Z5307,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2487,Z6937,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z337 7),Z3754,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1032,Z4612,Z1032,Z1032⟩,⟨Z1963,(R Z5492 u91 91),Z1963,Z1963⟩,⟨(R u114 Z2693 114),Z7198,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z493,Z3985,Z493,Z493⟩,⟨(R u96 Z1210 96),(R Z4810 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2162,Z6029,Z2162,Z2162⟩,⟨(R Z2899 u64 64),Z7488,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4195 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1499 u125 125),Z5002,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2282 100),Z6805,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 Z3193 62),Z7824,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3569,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z851 65),Z4403,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1853 100),Z5336,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7007,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3803,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1075,Z4695,Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z5567,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2744 u61 61),Z7259,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z544 u91 91),Z4015,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1270 121),Z4859,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6437,Z2207,Z2207⟩,⟨(R Z2928 u118 118),Z7581,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z679,Z4245,Z679,Z679⟩,⟨(R u96 Z1642 96),Z5040,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6835,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z691,(R Z4254 u91 91),Z691,Z691⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5052,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2360 62),Z6864,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨Z267,Z3593,Z267,Z267⟩,⟨(R u20 Z875 20),Z4412,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1858 100),Z5369,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2551 121),Z7032,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,Z4702,Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z5582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2764,Z7273,Z2764,Z2764⟩⟩,⟨⟨(R u28 Z549 28),Z4030,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1288,Z4871,Z1288,Z1288⟩,⟨Z2217,Z6581,Z2217,Z2217⟩,⟨(R u57 Z2939 57),Z7586,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),Z4294,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5218 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z302 7),Z3651,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z966 u84 84),Z4548,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z5409,Z1894,Z1894⟩,⟨Z2633,Z7073,Z2633,Z2633⟩⟩,⟨⟨Z452,Z3860,Z452,Z452⟩,⟨(R u7 Z1132 7),Z4742,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2062 100),Z5759,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2834 63),Z7329,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z573,(R Z4064 u91 91),Z573,Z573⟩,⟨(R u28 Z1398 28),Z4935,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2241,Z6743,Z2241,Z2241⟩,⟨Z3018,Z7624,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z779 u32 32),(R Z4328 u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u114 Z1755 114),Z5273,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2461,Z6918,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z326 71),Z3712,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z983 20),Z4584,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1934,(R Z5466 u91 91),Z1934,Z1934⟩,⟨Z2660,Z7147,Z2660,Z2660⟩⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,⟨(R u71 Z1171 71),Z4794,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z5843,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2877 u127 127),Z7421,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z620,Z4107,Z620,Z620⟩,⟨Z1464,(R Z4962 u91 91),Z1464,Z1464⟩,⟨Z2271,Z6782,Z2271,Z2271⟩,⟨(R u28 Z3091 28),Z7725,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨Z141,Z3510,Z141,Z141⟩,⟨Z811,(R Z4359 u91 91),Z811,Z811⟩,⟨(R u100 Z1799 100),(R Z5317 u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2503,Z6962,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z342 7),Z3759,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1050,Z4655,Z1050,Z1050⟩,⟨(R Z1975 u118 118),(R Z5504 u91 91),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u100 Z2700 100),Z7216,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z515,(R Z3991 u91 91),Z515,Z515⟩,⟨Z1224,Z4819,Z1224,Z1224⟩,⟨(R Z2186 u122 122),Z6089,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2909,Z7500,Z2909,Z2909⟩⟩,⟨⟨Z655,Z4215,Z655,Z655⟩,⟨(R u62 Z1519 62),Z5016,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2287,Z6811,Z2287,Z2287⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7832,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3341,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z703 u94 94),Z4260,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z5197,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),Z6868,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨Z286,Z3609,Z286,Z286⟩,⟨Z907,Z4515,Z907,Z907⟩,⟨(R u100 Z1862 100),Z5377,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u114 Z2602 114),Z7048,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z415 65),Z3827,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1100,Z4711,Z1100,Z1100⟩,⟨(R u71 Z2021 71),Z5713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7284,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z553,Z4036,Z553,Z553⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z4886,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2224,Z6661,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z7601,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z4300,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1739 100),Z5226,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2423 u45 45),Z6893,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 Z309 7),Z3671,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z971 20),Z4564,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1900,Z5415,Z1900,Z1900⟩,⟨Z2640,Z7081,Z2640,Z2640⟩⟩,⟨⟨Z461,Z3866,Z461,Z461⟩,⟨(R u7 Z1141 7),(R Z4769 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,Z5772,Z2070,Z2070⟩,⟨Z2852,Z7364,Z2852,Z2852⟩⟩,⟨⟨Z579,Z4080,Z579,Z579⟩,⟨(R u28 (R u20 Z1408 20) 28),Z4942,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2246,Z6749,Z2246,Z2246⟩,⟨(R u57 Z3022 57),Z7628,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z785,(R Z4334 u91 91),Z785,Z785⟩,⟨Z1765,Z5283,Z1765,Z1765⟩,⟨(R Z2477 u64 64),Z6925,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3718,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R u20 Z987 20) 28),Z4603,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1945,(R Z5471 u91 91),Z1945,Z1945⟩,⟨Z2664,Z7167,Z2664,Z2664⟩⟩,⟨⟨Z486,(R Z3914 u91 91),Z486,Z486⟩,⟨Z1177,(R Z4799 u91 91),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2882,Z7442,Z2882,Z2882⟩⟩,⟨⟨Z628,Z4112,Z628,Z628⟩,⟨(R Z1473 u61 61),Z4969,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2275,Z6791,Z2275,Z2275⟩,⟨(R (R Z3119 u92 92) u122 122),Z7732,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3527,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u1 Z825 1),(R Z4363 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1846 100),(R Z5323 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2507,Z6970,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1056,Z4662,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5535,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u100 Z2709 100),Z7224,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z520,Z3995,Z520,Z520⟩,⟨(R u57 Z1239 57),Z4824,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2190,Z6257,Z2190,Z2190⟩,⟨Z2914,Z7537,Z2914,Z2914⟩⟩,⟨⟨Z667,Z4227,Z667,Z667⟩,⟨(R u63 Z1569 63),Z5022,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u109 Z2325 109),Z6815,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3301 126),Z7846,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z4274,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5204,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6878,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨Z291,Z3620,Z291,Z291⟩,⟨(R Z911 u84 84),Z4535,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1866 100),Z5383,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7056,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z3831,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,Z4716,Z1105,Z1105⟩,⟨Z2044,Z5744,Z2044,Z2044⟩,⟨(R u62 Z2786 62),Z7291,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u28 Z558 28),Z4043,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1346 28),Z4896,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2233,Z6713,Z2233,Z2233⟩,⟨(R u121 Z2957 121),Z7610,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3425,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),Z4306,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1744 114),Z5258,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2432,Z6897,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z317 7),Z3689,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z4574,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u109 Z1914 109),(R Z5454 u91 91),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2646,Z7106,Z2646,Z2646⟩⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,⟨(R u7 Z1148 7),Z4777,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2075 100),Z5783,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2858,Z7384,Z2858,Z2858⟩⟩,⟨⟨Z587,Z4088,Z587,Z587⟩,⟨(R (R u28 Z1417 28) u32 32),Z4949,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2254,Z6760,Z2254,Z2254⟩,⟨(R u57 Z3032 57),Z7632,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z795,(R Z4343 u91 91),Z795,Z795⟩,⟨(R Z1789 u36 36),Z5303,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2482,Z6932,Z2482,Z2482⟩⟩,⟨⟨Z334,Z3732,Z334,Z334⟩,⟨(R u20 Z993 20),Z4608,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1951,(R Z5479 u91 91),Z1951,Z1951⟩,⟨(R u20 Z2673 20),Z7172,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z490,Z3975,Z490,Z490⟩,⟨Z1198,(R Z4806 u91 91),Z1198,Z1198⟩,⟨Z2151,Z5866,Z2151,Z2151⟩,⟨Z2890,Z7481,Z2890,Z2890⟩⟩,⟨⟨(R u109 Z635 109),Z4191,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1496 u94 94) u125 125),Z4975,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z6801,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 Z3190 62),Z7818,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3534,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z845 65),Z4384,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1850 100),Z5331,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6980,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3787,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1070,Z4667,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z5548,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2740 u61 61),Z7233,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z540 u91 91),Z4011,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1253 57),Z4854,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z6329,Z2198,Z2198⟩,⟨(R Z2925 u118 118),Z7576,(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨Z676,Z4239,Z676,Z676⟩,⟨(R (R Z1605 u91 91) u127 127),Z5037,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u109 Z2336 109),Z6830,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7850,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4279,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z5212 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z295,Z3642,Z295,Z295⟩,⟨(R u20 Z926 20),Z4543,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1870 100),Z5399,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2620,Z7067,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z431 65),Z3839,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4734,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2056 u36 36),Z5750,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2826,Z7295,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z563 28),Z4058,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1358,(R Z4922 u91 91),Z1358,Z1358⟩,⟨Z2237,Z6731,Z2237,Z2237⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7616,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3443,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z758,(R Z4315 u91 91),Z758,Z758⟩,⟨(R u100 Z1751 100),Z5264,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2452 u127 127),Z6904,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3696,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4579,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1926,(R Z5460 u91 91),Z1926,Z1926⟩,⟨Z2655,Z7139,Z2655,Z2655⟩⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,⟨(R u71 Z1163 71),Z4788,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2873 u127 127),Z7394,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z596 u92 92),Z4102,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1455,(R Z4956 u91 91),Z1455,Z1455⟩,⟨(R Z2264 u36 36),Z6770,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z3047 121),Z7703,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z801 96),(R Z4352 u91 91),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1793 100),Z5308,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2489,Z6939,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z338 7),Z3755,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1044,Z4614,Z1044,Z1044⟩,⟨Z1965,(R Z5499 u91 91),Z1965,Z1965⟩,⟨(R u114 Z2694 114),Z7199,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,⟨Z1212,(R Z4811 u91 91),Z1212,Z1212⟩,⟨Z2171,Z6041,Z2171,Z2171⟩,⟨(R Z2900 u64 64),Z7490,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z646,(R Z4196 u91 91),Z646,Z646⟩,⟨(R u62 Z1507 62),Z5005,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2283 100),Z6806,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7825,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3575,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z853 65),Z4404,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1854 100),Z5337,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 Z2544 121),Z7017,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3805,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5568,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2745 u61 61),Z7261,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z545 u91 91),Z4016,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1271 121),Z4861,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6441,Z2210,Z2210⟩,⟨(R Z2930 u118 118),Z7582,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨Z680,Z4246,Z680,Z680⟩,⟨(R u96 Z1652 96),Z5047,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6836,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z699 u94 94),(R Z4255 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5054,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u62 Z2362 62),Z6865,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨Z268,Z3594,Z268,Z268⟩,⟨Z895,Z4414,Z895,Z895⟩,⟨(R u100 Z1859 100),Z5371,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u114 Z2589 114),Z7036,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u1 Z398 1),Z3824,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1097,Z4703,Z1097,Z1097⟩,⟨(R u71 Z2016 71),Z5584,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7275,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z550,Z4031,Z550,Z550⟩,⟨(R u28 Z1300 28),Z4872,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2220,Z6633,Z2220,Z2220⟩,⟨(R u57 Z2940 57),Z7587,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3388,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z733 71),Z4295,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R Z5219 u91 91),Z1706,Z1706⟩,⟨(R u63 Z2407 63),Z6889,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u7 Z304 7),Z3663,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z967 u84 84) u91 91),Z4554,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1895 u45 45),Z5410,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2634,Z7075,Z2634,Z2634⟩⟩,⟨⟨Z453,Z3861,Z453,Z453⟩,⟨(R u7 Z1135 7),Z4744,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),Z5769,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 Z2836 63),Z7330,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z574,Z4067,Z574,Z574⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z4937 u91 91),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7625,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z780,(R Z4330 u91 91),Z780,Z780⟩,⟨Z1756,Z5274,Z1756,Z1756⟩,⟨Z2463,Z6919,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z327 71),Z3713,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4594,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1936,(R Z5468 u91 91),Z1936,Z1936⟩,⟨Z2661,Z7154,Z2661,Z2661⟩⟩,⟨⟨Z483,Z3884,Z483,Z483⟩,⟨(R u71 Z1172 71),Z4795,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z5844,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z7422,Z2878,Z2878⟩⟩,⟨⟨(R Z621 u45 45),Z4108,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1469 u61 61),(R Z4963 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2272,Z6788,Z2272,Z2272⟩,⟨(R Z3092 u64 64),Z7728,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3519,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z814 1),(R Z4360 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5318 u91 91),Z1805,Z1805⟩,⟨Z2504,Z6967,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z343 7),Z3760,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1051,Z4656,Z1051,Z1051⟩,⟨(R Z1976 u118 118),(R Z5506 u91 91),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u114 Z2703 114),Z7218,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z517,(R Z3992 u91 91),Z517,Z517⟩,⟨(R u96 Z1228 96),Z4821,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2187 u122 122),Z6133,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2911,Z7510,Z2911,Z2911⟩⟩,⟨⟨Z657,Z4216,Z657,Z657⟩,⟨(R u62 Z1520 62),Z5017,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2288 100),Z6812,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7842,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z704 u94 94),Z4270,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),Z5198,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2368 62),Z6872,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z287,Z3610,Z287,Z287⟩,⟨(R u114 Z908 114),Z4516,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u100 Z1863 100),Z5378,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z7049,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z3828,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1101,Z4712,Z1101,Z1101⟩,⟨(R u71 Z2022 71),Z5715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2774 62),Z7287,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4038,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4887,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2225,Z6677,Z2225,Z2225⟩,⟨(R (R u57 Z2948 57) u61 61),Z7602,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z742 71),Z4302,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1740 100),Z5228,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u109 Z2428 109),Z6894,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u7 Z312 7),Z3672,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 (R u20 Z972 20) 28),Z4570,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u109 Z1902 109),(R Z5424 u91 91),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2642,Z7096,Z2642,Z2642⟩⟩,⟨⟨Z467,Z3868,Z467,Z467⟩,⟨(R u7 Z1143 7),Z4773,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z5779,Z2072,Z2072⟩,⟨Z2854,Z7378,Z2854,Z2854⟩⟩,⟨⟨Z581,Z4082,Z581,Z581⟩,⟨(R u28 (R u20 Z1409 20) 28),Z4945,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2248,Z6751,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7629,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z787 96),(R Z4335 u91 91),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1779,Z5294,Z1779,Z1779⟩,⟨(R Z2478 u64 64),Z6926,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3719,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4604,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1948,(R Z5474 u91 91),Z1948,Z1948⟩,⟨Z2665,Z7168,Z2665,Z2665⟩⟩,⟨⟨Z487,Z3939,Z487,Z487⟩,⟨Z1182,(R Z4802 u91 91),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5850,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2884,Z7443,Z2884,Z2884⟩⟩,⟨⟨(R u109 Z629 109),Z4114,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1485,Z4970,Z1485,Z1485⟩,⟨(R u100 Z2276 100),Z6792,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3120 u92 92) u122 122),Z7792,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z194,Z3528,Z194,Z194⟩,⟨(R u1 Z828 1),(R Z4364 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1847 100),(R Z5324 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u57 Z2518 57),Z6973,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3764,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1058,Z4663,Z1058,Z1058⟩,⟨(R u7 Z1986 7),Z5540,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2719,Z7225,Z2719,Z2719⟩⟩,⟨⟨Z523,Z3996,Z523,Z523⟩,⟨(R u57 Z1242 57),Z4849,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,Z6273,Z2191,Z2191⟩,⟨Z2921,Z7566,Z2921,Z2921⟩⟩,⟨⟨Z669,Z4228,Z669,Z669⟩,⟨(R Z1574 u32 32),Z5025,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u109 Z2326 109),Z6816,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 Z3302 126),Z7847,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),Z4275,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5206,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6879,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,⟨(R u20 Z921 20),Z4536,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1867 100),Z5386,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7059,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3833,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1108,Z4722,Z1108,Z1108⟩,⟨(R Z2052 u36 36),Z5745,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 Z2787 62),Z7292,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u28 Z560 28),Z4044,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1347 28),Z4899,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2234,Z6718,Z2234,Z2234⟩,⟨(R u121 Z2961 121),Z7611,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3427,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),Z4307,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1746 114),Z5259,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2434,Z6898,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z318 71),Z3690,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z976 20),Z4575,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1920,(R Z5455 u91 91),Z1920,Z1920⟩,⟨Z2648,Z7114,Z2648,Z2648⟩⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,⟨(R u7 Z1149 7),Z4782,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z5784,Z2076,Z2076⟩,⟨Z2863,Z7388,Z2863,Z2863⟩⟩,⟨⟨Z590,Z4094,Z590,Z590⟩,⟨Z1447,Z4950,Z1447,Z1447⟩,⟨Z2255,Z6761,Z2255,Z2255⟩,⟨(R u57 Z3033 57),Z7641,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z796 96),(R Z4344 u91 91),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R Z1790 u36 36),Z5304,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2484,Z6933,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z335 7),Z3752,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,Z4610,Z1023,Z1023⟩,⟨Z1952,(R Z5490 u91 91),Z1952,Z1952⟩,⟨(R u20 Z2675 20),Z7183,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z491,Z3983,Z491,Z491⟩,⟨(R u20 Z1201 20),(R Z4808 u91 91),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2157,Z5869,Z2157,Z2157⟩,⟨Z2894,Z7482,Z2894,Z2894⟩⟩,⟨⟨(R u109 Z638 109),Z4192,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1497 u94 94) u125 125),Z4976,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2280,Z6803,Z2280,Z2280⟩,⟨(R u62 Z3191 62),Z7821,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3550,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z847 65),Z4387,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1851 100),Z5333,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6990,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3789,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1072,Z4668,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5549,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2741 u61 61),Z7244,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z541,Z4013,Z541,Z541⟩,⟨(R u57 Z1254 57),Z4855,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2200,Z6337,Z2200,Z2200⟩,⟨(R Z2926 u118 118),Z7579,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z677,Z4240,Z677,Z677⟩,⟨(R u96 Z1640 96),Z5038,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2339 109),Z6831,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7851,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4280,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R Z5213 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z296,Z3644,Z296,Z296⟩,⟨Z943,Z4544,Z943,Z943⟩,⟨Z1871,Z5400,Z1871,Z1871⟩,⟨Z2623,Z7068,Z2623,Z2623⟩⟩,⟨⟨Z436,Z3854,Z436,Z436⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4736 u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2057 100),Z5754,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2827 63),Z7298,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z564,Z4059,Z564,Z564⟩,⟨Z1367,Z4923,Z1367,Z1367⟩,⟨Z2238,Z6733,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7617,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3445,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z762,(R Z4316 u91 91),Z762,Z762⟩,⟨(R u114 (R u100 Z1752 100) 114),Z5265,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨Z2454,Z6905,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z322 71),Z3707,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z980 20),Z4580,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1927,(R Z5461 u91 91),Z1927,Z1927⟩,⟨Z2656,Z7141,Z2656,Z2656⟩⟩,⟨⟨Z479,Z3880,Z479,Z479⟩,⟨(R u71 Z1165 71),Z4789,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5809,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2874,Z7412,Z2874,Z2874⟩⟩,⟨⟨(R Z597 u92 92),Z4103,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1458,(R Z4957 u91 91),Z1458,Z1458⟩,⟨(R Z2267 u36 36),Z6776,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z3058 121),Z7716,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3503,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z802,(R Z4355 u91 91),Z802,Z802⟩,⟨(R u100 Z1794 100),Z5310,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2493,Z6940,Z2493,Z2493⟩⟩,⟨⟨(R u7 Z339 7),Z3756,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,Z4615,Z1046,Z1046⟩,⟨(R Z1971 u118 118),(R Z5500 u91 91),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u114 (R u100 Z2695 100) 114),Z7200,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,⟨(R u96 Z1217 96),Z4815,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2180,Z6057,Z2180,Z2180⟩,⟨(R Z2902 u64 64),Z7496,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z652,Z4199,Z652,Z652⟩,⟨(R u62 Z1509 62),Z5010,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2284,Z6807,Z2284,Z2284⟩,⟨(R u126 Z3202 126),Z7826,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3586,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z854 65),Z4407,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1855 100),Z5338,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2547 121),Z7020,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z386,Z3806,Z386,Z386⟩,⟨Z1077,Z4698,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5570,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2757,Z7262,Z2757,Z2757⟩⟩,⟨⟨Z546,Z4022,Z546,Z546⟩,⟨(R u121 Z1279 121),Z4863,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6445,Z2212,Z2212⟩,⟨(R u57 Z2933 57),Z7583,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z682,Z4247,Z682,Z682⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5048,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6837,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32613 ok32613)
