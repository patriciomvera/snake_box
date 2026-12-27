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
private def s26447 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 7527046286976412385308) (lf 10805829783) (lf 10805829783)) (node (lf 14430036163) (lf 6272586616372495335436) (lf 14430036163) (lf 14430036163)) (lf 1892579)) (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 860199) (lf 8633995055385167888428) (lf 860199) (lf 860199)) (node (lf 5436465227) (lf 8560009908611962896406) (lf 5436465227) (lf 5436465227)) (lf 13355938164705535475786)) (node (node (lf 7674638256168252833928) (lf 1116987274916986924) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 8265105227498765598796) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573217428) (lf 8560036937906308562980) (lf 990910679573217428) (lf 990910679573217428)) (lf 811091)) (node (node (lf 48929945346057) (lf 1117019160754192486) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454634) (lf 7969669054559328321544) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711884953) (lf 8560262136579375169606) (lf 16711884953) (lf 16711884953)) (lf 3195149))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 10805829785) (lf 7822257242551085383708) (lf 10805829785) (lf 10805829785)) (node (lf 14564335813) (lf 8560199054298754662412) (lf 14564335813) (lf 14564335813)) (lf 15168209060)) (node (node (lf 7527046286980976582794) (lf 3441023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 9150666019036560490540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 7969849206241004863510) (lf 16040714443) (lf 16040714443)) (lf 7584194637)) (node (node (lf 29139004497941) (lf 954865384912748602) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 9150548947436481200212) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 8191327237512327004198) (lf 122610110881991) (lf 122610110881991)) (lf 8121147479)) (node (node (lf 119307817394325) (lf 9150287705672744402968) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564831) (lf 6494001586253917896712) (lf 1564831) (lf 1564831)) (lf 6510321741) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 8855392004271011168284) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 6125039689778361270292) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 131407277777063)) (node (node (lf 1433745) (lf 1035911484024225803) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 8855392017465150701620) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 8560262110191096102934) (lf 15101206735) (lf 15101206735)) (lf 131407411994831)) (node (node (lf 117110136316053) (lf 963886877818667092) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162708) (lf 8855491115348650704982) (lf 12148162708) (lf 12148162708)) (node (lf 1777753) (lf 8191246178216592326704) (lf 1777753) (lf 1777753)) (lf 958557)) (node (node (lf 6862900449933387776138) (lf 8633886957998994522136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 8191246156226359771144) (lf 13624713411) (lf 13624713411)) (lf 6510338135) (lf 3211559))) (node (node (node (lf 581639) (lf 3506539) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8560199058696801173524) (lf 42336231399437) (lf 42336231399437)) (lf 7584161895)) (node (node (lf 2214731785) (lf 1035913685531148316) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 9150666023434607001652) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8191327230915257237530) (lf 14295916739) (lf 14295916739)) (lf 13577312605488510992464)) (node (node (lf 10256777031044749778950) (lf 1053959969877868630) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 991285) (lf 1071939182538899478) (lf 991285) (lf 991285)) (node (lf 119311441764505) (lf 8191291221909447508030) (lf 119311441764505) (lf 119311441764505)) (lf 2105585)) (node (node (lf 990879889489084564) (lf 8265105198911463276568) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1679557) (lf 6493920523659648335884) (lf 1679557) (lf 1679557)) (lf 53332689952801) (lf 3277113)))) (node (node (node (node (lf 286731) (lf 3195211) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 8633850931400998748188) (lf 12819095707) (lf 12819095707)) (node (lf 15503909063) (lf 6272613637970259607564) (lf 15503909063) (lf 15503909063)) (lf 15772475619)) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046832165) (lf 8265096202707324796972) (lf 7046832165) (lf 7046832165)) (node (lf 5302214727) (lf 7674611229068567592982) (lf 5302214727) (lf 5302214727)) (lf 13355938164155175485482)) (node (node (lf 1812127763) (lf 963869285364187188) (lf 1812127763) (lf 1812127763)) (node (lf 7583703087) (lf 8486511192379956658252) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 8781623046772594769956) (lf 1761367) (lf 1761367)) (lf 2023635)) (node (node (lf 1677893641) (lf 1117024658043895920) (lf 1677893641) (lf 1677893641)) (node (lf 4094124085) (lf 6051252706886319079432) (lf 4094124085) (lf 4094124085)) (node (lf 14832787659) (lf 8781695123058330501190) (lf 14832787659) (lf 14832787659)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 15100813469) (lf 8855274910680699322396) (lf 15100813469) (lf 15100813469)) (node (lf 14564237449) (lf 5903633724897170210836) (lf 14564237449) (lf 14564237449)) (lf 61029942616103)) (node (node (lf 385041) (lf 126452897726475) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 8633913994989921583156) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 7674728322658879438870) (lf 1712209) (lf 1712209)) (lf 62129856929895)) (node (node (lf 83417800140907063963435012) (lf 1116994971229945914) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 9150593983432754987092) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 8560081977201117233194) (lf 122609976631495) (lf 122609976631495)) (lf 16712130775)) (node (node (lf 972865490711134356) (lf 7822194189957278826520) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17248428193) (lf 7969741112153366380552) (lf 17248428193) (lf 17248428193)) (lf 6241755165) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 8855401011470265925660) (lf 12013887651) (lf 12013887651)) (node (lf 13893214411) (lf 8560009907512451268628) (lf 13893214411) (lf 13893214411)) (lf 127008828350631)) (node (node (lf 1695883) (lf 1116976279532273688) (lf 1695883) (lf 1695883)) (node (lf 90673421238057828838834188) (lf 8634040095779488186420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432081) (lf 8781695096670051434518) (lf 14027432081) (lf 14027432081)) (lf 1080995317913600174)) (node (node (lf 117110136283269) (lf 1035944469373550603) (lf 117110136283269) (lf 117110136283269)) (node (lf 12013854871) (lf 8855473106447699329120) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769431) (lf 7969930285327948841008) (lf 66526963769431) (lf 66526963769431)) (lf 1711431637323710524)) (node (node (lf 33537319477275) (lf 7822257240352062128152) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161633475) (lf 8781587002582412951560) (lf 14161633475) (lf 14161633475)) (lf 15101321423) (lf 3408169))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 8855247897879028072492) (lf 11745419427) (lf 11745419427)) (node (lf 100344237589254090412032012) (lf 8781587009179482718228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175145191)) (node (node (lf 5436088337) (lf 810742494416699399) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 8855392020763685584954) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 6494001599448057430048) (lf 14430134419) (lf 14430134419)) (lf 13577312604388730732592)) (node (node (lf 14429659287) (lf 1117010364661170262) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 8781623061066245931070) (lf 16711885015) (lf 16711885015)) (lf 3318163)) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 1613957) (lf 7453151215494289850380) (lf 1613957) (lf 1613957)) (lf 12986944728738600452128) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3490125) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 7527082315773431414812) (lf 14966841503) (lf 14966841503)) (node (lf 15637995717) (lf 6272631652368769122316) (lf 15637995717) (lf 15637995717)) (lf 15772442787)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 401417) (lf 8265105209906579554348) (lf 401417) (lf 401417)) (node (lf 7449731143) (lf 7231916392896497319958) (lf 7449731143) (lf 7449731143)) (lf 129207851638955)) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 8634112166567665778764) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 7305703377987562766374) (lf 48934106488855) (lf 48934106488855)) (lf 1728691)) (node (node (lf 5972893705) (lf 6641530511643681980440) (lf 5972893705) (lf 5972893705)) (node (lf 4094074909) (lf 7969714090555602108424) (lf 4094074909) (lf 4094074909)) (node (lf 14161633435) (lf 8560262142076933308496) (lf 14161633435) (lf 14161633435)) (lf 3293455))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8264866511433774596240) (lf 8486421093999130017820) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15638077577) (lf 8559964871516177481748) (lf 15638077577) (lf 15638077577)) (lf 61029808136231)) (node (node (lf 385031) (lf 810731505138958360) (lf 385031) (lf 385031)) (node (lf 6862972516324592599178) (lf 8265060178308352278580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395921) (lf 8781541974282720559126) (lf 53331750395921) (lf 53331750395921)) (lf 7584210991)) (node (node (lf 99516339626131) (lf 1008918476045942860) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 8855491114249139077204) (lf 1466515) (lf 1466515)) (node (lf 135804653068439) (lf 8560226092389193351210) (lf 135804653068439) (lf 135804653068439)) (lf 2023639)) (node (node (lf 1269787) (lf 8855211858086892765208) (lf 1269787) (lf 1269787)) (node (lf 140750240481440) (lf 6494019600652427411464) (lf 140750240481440) (lf 140750240481440)) (lf 1810589) (lf 3440925))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (node (lf 3557138469) (lf 9150593952646429409308) (lf 3557138469) (lf 3557138469)) (node (lf 129206509461699) (lf 8781397857995132813332) (lf 129206509461699) (lf 129206509461699)) (lf 135805189808295)) (node (node (lf 1433759) (lf 837755301926486044) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 8634085131775761973300) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 7969714100451206758426) (lf 15101206673) (lf 15101206673)) (lf 62129856946257)) (node (node (lf 7822230218758660702340) (lf 1117009264881107028) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577257623) (lf 9150666047623862812768) (lf 16577257623) (lf 16577257623)) (node (lf 53332287332377) (lf 8560262124484747264048) (lf 53332287332377) (lf 53332287332377)) (lf 210014640652382)) (node (node (lf 85837127537679366701088780) (lf 8486421091800106762264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953868503918561476612) (lf 8560289124092278980616) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 14967038159) (lf 3440941))) (node (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 3288653861) (lf 8264979109117012951084) (lf 3288653861) (lf 3288653861)) (node (lf 121510062301387) (lf 8781650059574266019860) (lf 121510062301387) (lf 121510062301387)) (lf 16712016103)) (node (node (lf 11879456909) (lf 918828891043889196) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 9150593969139103825978) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632900) (lf 8560199065293870940192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507191877809)) (node (node (lf 1253401) (lf 1080987064931844192) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 5682263782215928414216) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930389) (lf 8781587035567761784900) (lf 136904298930389) (lf 136904298930389)) (lf 3514795)) (node (node (lf 6375612447) (lf 8634112137980363456536) (lf 6375612447) (lf 6375612447)) (node (lf 14295801989) (lf 8559955859918876213260) (lf 14295801989) (lf 14295801989)) (lf 9445746397716005191888) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 8633886960198017777692) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027382921) (lf 8560054939110678544396) (lf 14027382921) (lf 14027382921)) (lf 15637979301)) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920940892388130586632) (lf 8855473077860397006892) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 14966989007) (lf 8191147084731138834454) (lf 14966989007) (lf 14966989007)) (lf 1071985919098699946)) (node (node (lf 12013756563) (lf 1053941278180196404) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 9150666036628746534988) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 8191147093527231856678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 958517)) (node (node (lf 88520954929289) (lf 8264843990133075312664) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564859) (lf 7674584199774221926408) (lf 1564859) (lf 1564859)) (node (lf 120960373571738) (lf 8781650096957661364312) (lf 120960373571738) (lf 120960373571738)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 3422904355) (lf 7896161312436369653788) (lf 3422904355) (lf 3422904355)) (node (lf 1044949476048404616) (lf 7453178241490100633620) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 131407277777123)) (node (node (lf 81605370723245044590002182) (lf 963853892201398296) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 7896161325630509187124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716465226540220432) (lf 8191291199919214952470) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192090831)) (node (node (lf 99516339658901) (lf 1080976070084001868) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187605) (lf 8855446079352376918102) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571222) (lf 7969849220534656024624) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410315186392)) (node (node (lf 102814874558611) (lf 7822230218754297856024) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 8191147077034557440008) (lf 5033730115) (lf 5033730115)) (lf 14832804045) (lf 3178785))) (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 9150666010240467468316) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 7453367392674450538516) (lf 1679437) (lf 1679437)) (lf 9076843046387410583718)) (node (node (lf 1187857) (lf 963856091493089308) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 8855473082258443518004) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 7969876230037792391194) (lf 1728595) (lf 1728595)) (lf 62129856716849)) (node (node (lf 47830836387863) (lf 1035945571099918422) (lf 47830836387863) (lf 47830836387863)) (node (lf 135251876954262) (lf 9150666053121420951658) (lf 135251876954262) (lf 135251876954262)) (node (lf 12691900407449987498008) (lf 7674737351848366751806) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17249018097)) (node (node (lf 88521223397525) (lf 8265096191712208519192) (lf 88521223397525) (lf 88521223397525)) (node (lf 1614019) (lf 5903624713299868942348) (lf 1614019) (lf 1614019)) (lf 53332690051161) (lf 3309873))) (node (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 401447) (lf 9150422824656682041388) (lf 401447) (lf 401447)) (node (lf 990906280989769868) (lf 8781343815899115896854) (lf 990906280989769868) (lf 990906280989769868)) (lf 16712081641)) (node (node (lf 14026940553) (lf 1008900883859898412) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 8486457149184428113996) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785941) (lf 8781695102167609573408) (lf 121510330785941) (lf 121510330785941)) (lf 1085498367650955440)) (node (node (lf 18143619768329) (lf 1053968763756265483) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834534455803985946) (lf 8781316786604770230280) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 136903762026649) (lf 8191291226307494019142) (lf 136903762026649) (lf 136903762026649)) (lf 3227913)) (node (node (lf 4228112407) (lf 9150638986443679940632) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 7674521151578461880332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9445746397715736690848) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 7822194192156302082076) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 7453178237092054122508) (lf 15503777987) (lf 15503777987)) (lf 1925347)) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 7046750217) (lf 8855355984270085161004) (lf 7046750217) (lf 7046750217)) (node (lf 5436465223) (lf 6494001593950499291158) (lf 5436465223) (lf 5436465223)) (lf 13355938164705535475754)) (node (node (lf 1204243) (lf 837768496066019380) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 8634040108973627719756) (lf 16040452263) (lf 16040452263)) (node (lf 972894631594852500) (lf 8560054952304818077732) (lf 972894631594852500) (lf 972894631594852500)) (lf 679987)) (node (node (lf 5972893719) (lf 1080992562758418538) (lf 5972893719) (lf 5972893719)) (node (lf 104466155454618) (lf 8191029983444245594120) (lf 104466155454618) (lf 104466155454618)) (node (lf 9150593986187843240088) (lf 8781623065464292442182) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 15100813471) (lf 8264979100320919928860) (lf 15100813471) (lf 15100813471)) (node (lf 15638077637) (lf 8560226075896518934540) (lf 15638077637) (lf 15638077637)) (lf 15570862244)) (node (node (lf 7527046286980775231620) (lf 3473791) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 7527109350565335220276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 8560145016600784257046) (lf 14966972615) (lf 14966972615)) (lf 7584194605)) (node (node (lf 46731190542357) (lf 963872584167505978) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 8486511196778003169364) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 8560262118987189125158) (lf 122610110881943) (lf 122610110881943)) (lf 974951)) (node (node (lf 119307817394313) (lf 6641602569237720039448) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819243169) (lf 7305658325498614562824) (lf 12819243169) (lf 12819243169)) (lf 6510321693) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 6272613642368306118676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 128108608413863)) (node (node (lf 1695889) (lf 1053925885017407512) (lf 1695889) (lf 1695889)) (node (lf 33538124898317) (lf 9150539922645040398388) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948559) (lf 8781623039076013375510) (lf 16174948559) (lf 16174948559)) (lf 1080995317913796814)) (node (node (lf 99516339626117) (lf 1008922873824018516) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148048020) (lf 9150639020528540401750) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348821) (lf 8560181059691454447664) (lf 53332287348821) (lf 53332287348821)) (lf 893021)) (node (node (lf 1286173) (lf 8855247886883911794712) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 8560181037701221892104) (lf 14161584323) (lf 14161584323)) (lf 6510338127) (lf 3227943))) (node (node (node (lf 1122439) (lf 3539307) (lf 1122439) (lf 1122439)) (node (lf 6912532515) (lf 8264952087519248678956) (lf 6912532515) (lf 6912532515)) (node (lf 59928820162629) (lf 7969930269934786052116) (lf 59928820162629) (lf 59928820162629)) (lf 8121032807)) (node (node (lf 3288473609) (lf 1080949681804935196) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 9150503897146556252218) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 8560262112390119358490) (lf 14295916691) (lf 14295916691)) (lf 13577312605488510992432)) (node (node (lf 10256777031044682629126) (lf 1080981567373705302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120606745) (lf 1071964471306338372) (lf 8120606745) (lf 8120606745)) (node (lf 15101272279) (lf 8560226103384309628990) (lf 15101272279) (lf 15101272279)) (lf 2105569)) (node (node (lf 990879889489084556) (lf 8486466127796380549144) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931077) (lf 7010429357724455305228) (lf 13758931077) (lf 13758931077)) (lf 53332287299617) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 8855211860285916020764) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 7453205258689818394636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15504007363)) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 303113) (lf 8634031084182186917932) (lf 303113) (lf 303113)) (node (lf 6375989323) (lf 8560054944608236683286) (lf 6375989323) (lf 6375989323)) (lf 131407411962059)) (node (node (lf 10134659219) (lf 963869285632622644) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 8634085144969901506636) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721043) (lf 7305676356389798494246) (lf 52232775721043) (lf 52232775721043)) (lf 2023603)) (node (node (lf 2214797321) (lf 1117024657037197323) (lf 2214797321) (lf 2214797321)) (node (lf 4094124077) (lf 6125039683181291503624) (lf 4094124077) (lf 4094124077)) (node (lf 14967005387) (lf 8560226109981379395658) (lf 14967005387) (lf 14967005387)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 10805780625) (lf 9150422815860589019164) (lf 10805780625) (lf 10805780625)) (node (lf 15637979273) (lf 6493929535256949604372) (lf 15637979273) (lf 15637979273)) (lf 57731273252903)) (node (node (lf 647185) (lf 136348502523915) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 8855274923874838855732) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750412365) (lf 8781532967083465801750) (lf 53331750412365) (lf 53331750412365)) (lf 7584211051)) (node (node (lf 86321931657363) (lf 1116994971498381370) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 8634112170965712289876) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 8560181056392919564330) (lf 122609976631447) (lf 122609976631447)) (lf 2040055)) (node (node (lf 972861642219094152) (lf 7895981166252251250712) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12752126112) (lf 8191102041038283653128) (lf 12752126112) (lf 12752126112)) (lf 1843421) (lf 3326235))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 9150548916650155622428) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 8781370836397368541204) (lf 13758980291) (lf 13758980291)) (lf 135805726941383)) (node (node (lf 1302663) (lf 1116976279800709144) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307602444) (lf 8855401024664405458996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353741) (lf 6125039693076896153626) (lf 132506252353741) (lf 132506252353741)) (lf 1080995317645164718)) (node (node (lf 6641530511650192507012) (lf 1035944471856726100) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819161239) (lf 9150621011627589025888) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348761) (lf 8560226095687728234544) (lf 53332287348761) (lf 53332287348761)) (lf 2105565)) (node (node (lf 15944730714125) (lf 7896044216647034552344) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 8191327221019652587528) (lf 15235375299) (lf 15235375299)) (lf 15101321375) (lf 3195179))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 9150395803058917769260) (lf 15503515811) (lf 15503515811)) (node (lf 100344827939109294114947084) (lf 8191327227616722354196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16712016103)) (node (node (lf 5436219409) (lf 810742494416699403) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 9150539925943575281722) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 7969759139746015428640) (lf 1728707) (lf 1728707)) (lf 132507192074449)) (node (node (lf 14429642899) (lf 1035951068658057312) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399019) (lf 5682227753418909384712) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564384921) (lf 8781650082664010203198) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 2214846491) (lf 8486511163792654336024) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 7674512144379207122956) (lf 14295867589) (lf 14295867589)) (lf 12986944727638820388896) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 7969732107153134878732) (lf 13356277897) (lf 13356277897)) (lf 15638225093)) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 860209) (lf 9150548925446248644652) (lf 860209) (lf 860209)) (node (lf 7449862223) (lf 7305703369191469744150) (lf 7449862223) (lf 7449862223)) (lf 130857656139978)) (node (node (lf 10403111059) (lf 1035926877187244043) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 8855473095452583051340) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 7453277330577507614758) (lf 52232641470535) (lf 52232641470535)) (lf 135255098540210)) (node (node (lf 88520954929301) (lf 6862891440528599253016) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094009373) (lf 8191075019440519381000) (lf 4094009373) (lf 4094009373)) (node (lf 122060556353738) (lf 8781623070961850581072) (lf 122060556353738) (lf 122060556353738)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 8633995046589074866204) (lf 2617548835) (lf 2617548835)) (node (lf 15638143113) (lf 8781325800401094754324) (lf 15638143113) (lf 15638143113)) (lf 65427854647335)) (node (node (lf 385055) (lf 837753102903230488) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 8633995059783214399540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192721) (lf 7674755344256643710998) (lf 62128917192721) (lf 62128917192721)) (lf 7449960551)) (node (node (lf 117108525670547) (lf 1035940071326973963) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 9150639019429028773972) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8560262121186212380714) (lf 135804116066455) (lf 135804116066455)) (lf 2039929)) (node (node (lf 10404098780955983101962) (lf 9150359763266782461976) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 17181311136) (lf 7305676339897124077576) (lf 17181311136) (lf 17181311136)) (lf 15101305045) (lf 3473693))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499043) (lf 8634112140179386712092) (lf 99517413499043) (lf 99517413499043)) (node (lf 15772278987) (lf 7674638249566820237332) (lf 15772278987) (lf 15772278987)) (lf 9076870068535266394310)) (node (node (lf 1695903) (lf 918820095219302428) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 8855446060660679245876) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 8560009910810986151962) (lf 16174948497) (lf 16174948497)) (lf 62129856946225)) (node (node (lf 7822230220957683957892) (lf 1117009265149542484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104465551376534) (lf 8855491124144743727206) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526426865689) (lf 8781623053369664536624) (lf 66526426865689) (lf 66526426865689)) (lf 210014640652350)) (node (node (lf 85837127663781805736280076) (lf 8633995044390051610648) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459208065340948484) (lf 8781695088973470040072) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 14967038111) (lf 3457325))) (node (node (node (lf 684626317392527492) (lf 3506545) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 319525) (lf 8486340038001930223660) (lf 319525) (lf 319525)) (node (lf 112713566560397) (lf 6493947550754970746902) (lf 112713566560397) (lf 112713566560397)) (lf 16712081641)) (node (node (lf 14026940557) (lf 918828891312324652) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 9150666026733141884986) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 8560226086891635212320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419117745)) (node (node (lf 18143619768341) (lf 1080987065200279648) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 5903624711100845686792) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 8781623064364780814404) (lf 123709622493337) (lf 123709622493337)) (lf 3383707)) (node (node (lf 2080595991) (lf 8855473066865280729112) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8781316788803793485836) (lf 1630279) (lf 1630279)) (lf 8302034753247350751392) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 8855247889082935050268) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638143175) (lf 8560081960708442816524) (lf 15638143175) (lf 15638143175)) (lf 15571108036)) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 8560081966206000955414) (lf 16040730831) (lf 16040730831)) (lf 7584194667)) (node (node (lf 14161240211) (lf 1080962875944468532) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8265105231896812109908) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 8560081975002093977638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023543)) (node (node (lf 119307817394327) (lf 8486204919017992585240) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819325103) (lf 7969732104954111623176) (lf 12819325103) (lf 12819325103)) (node (lf 122059885199514) (lf 8781695132953935151192) (lf 122059885199514) (lf 122059885199514)) (lf 3227927))) (node (node (node (lf 1409392645) (lf 3293535) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 8265096193911231774748) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874766020744) (lf 7969687075554907602964) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 128108608643239)) (node (node (lf 1187979) (lf 1008889888475185176) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 8265096207105371308084) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771728) (lf 8560226081394077073430) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 132507192090799)) (node (node (lf 117108525703317) (lf 1117004866834595916) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074901) (lf 9150593984532266614870) (lf 4094074901) (lf 4094074901)) (node (lf 9076770979996205891734) (lf 8191210149419573297200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140754200477928)) (node (node (lf 10537361555) (lf 7896017195049270280216) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 8560081958509419560968) (lf 5033746499) (lf 5033746499)) (lf 14832803997) (lf 3211553))) (node (node (node (lf 73735) (lf 3391851) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 6862999537914772619308) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 8191237155624174780436) (lf 44535388921925) (lf 44535388921925)) (lf 9076870068535266164902)) (node (node (lf 1140957193) (lf 1008892087498440732) (lf 1140957193) (lf 1140957193)) (node (lf 96768634421388) (lf 9150620987438333214772) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 7969885237237047148570) (lf 5839167571) (lf 5839167571)) (lf 62129722695761)) (node (node (lf 10256524826167014998022) (lf 1035945568885194763) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135252682260630) (lf 1071931485957505032) (lf 135252682260630) (lf 135252682260630)) (node (lf 123709622509781) (lf 8560181067388035842110) (lf 123709622509781) (lf 123709622509781)) (lf 17249018081)) (node (node (lf 88521223397517) (lf 8486457120597125791768) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758931139) (lf 6051198665889813790732) (lf 13758931139) (lf 13758931139)) (lf 53332690051153) (lf 3424565))) (node (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 3288653833) (lf 7822338316140471222316) (lf 3288653833) (lf 3288653833)) (node (lf 990904631520952460) (lf 7674566193072293806102) (lf 990904631520952460) (lf 990904631520952460)) (lf 1925227)) (node (node (lf 11879587985) (lf 1035922479140667403) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 8634031101774372962380) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 6494001601647080685604) (lf 121510599237781) (lf 121510599237781)) (lf 1153054011731607728)) (node (node (lf 2214797335) (lf 1080990361923141643) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 5903633718300100444168) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711950553) (lf 8560226107782356140102) (lf 16711950553) (lf 16711950553)) (lf 3260681)) (node (node (lf 6375596055) (lf 9150666008041444212760) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511622) (lf 8559964867118130970636) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 9445746396616225063072) (lf 3162439))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 8264916049926136627228) (lf 14966595743) (lf 14966595743)) (node (lf 14430101703) (lf 7969687071156861091852) (lf 14430101703) (lf 14430101703)) (lf 1859779)) (node (node (lf 1663115) (lf 3473785) (lf 1663115) (lf 1663115)) (node (lf 401445) (lf 9150503889449974857772) (lf 401445) (lf 401445)) (node (lf 6376005711) (lf 8191102048734865047574) (lf 6376005711) (lf 6376005711)) (lf 13355938164705535279146)) (node (node (lf 1543675923) (lf 954862086109429812) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 8855401037858544992332) (lf 16040583343) (lf 16040583343)) (node (lf 990909030104334484) (lf 7969786163542802956324) (lf 990909030104334484) (lf 990909030104334484)) (lf 13651122103079349665842)) (node (node (lf 2214797333) (lf 1117021359777448042) (lf 2214797333) (lf 2214797333)) (node (lf 104466155389082) (lf 8559964864919107715080) (lf 104466155389082) (lf 104466155389082)) (node (lf 14967087307) (lf 8560289158177139441734) (lf 14967087307) (lf 14967087307)) (lf 3260685))) (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 10805813401) (lf 8486340029205837201436) (lf 10805813401) (lf 10805813401)) (node (lf 14027366537) (lf 8560262104693537964044) (lf 14027366537) (lf 14027366537)) (lf 1892455)) (node (node (lf 139275) (lf 3506559) (lf 139275) (lf 139275)) (node (lf 102816082665643) (lf 8264979113515059462196) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 8781505945485701529622) (lf 16040714439) (lf 16040714439)) (lf 7315497005)) (node (node (lf 46732801155093) (lf 1035930175722176523) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 8634085149367948017748) (lf 1482931) (lf 1482931)) (node (lf 135804250415303) (lf 8781623047872106397734) (lf 135804250415303) (lf 135804250415303)) (lf 974935)) (node (node (lf 720660063086346376) (lf 6862963498122637312024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17248542897) (lf 7453232278088559411208) (lf 17248542897) (lf 17248542897)) (lf 6241820749) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 8265105201110486532124) (lf 12013854883) (lf 12013854883)) (node (lf 12175328513094859710474) (lf 7453205263087864905748) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 131407143526599)) (node (node (lf 1302667) (lf 1080947482513244184) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 8265105214304626065460) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 8560289131788860375062) (lf 15101206733) (lf 15101206733)) (lf 1080995317913796782)) (node (node (lf 117108525670533) (lf 1008922874092453972) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819259559) (lf 9150666042126304673878) (lf 12819259559) (lf 12819259559)) (node (lf 66526426882133) (lf 8781541988576371720240) (lf 66526426882133) (lf 66526426882133)) (lf 892989)) (node (node (lf 18143888236565) (lf 9150395792063801491480) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 8560199052099731406856) (lf 15235326147) (lf 15235326147)) (lf 12913153249393488019486) (lf 3260711))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 8486313016404165951532) (lf 6912598055) (lf 6912598055)) (node (lf 44535388872717) (lf 8191291198819703324692) (lf 44535388872717) (lf 44535388872717)) (lf 8121098345)) (node (node (lf 5435957257) (lf 1116978478555529244) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 7896161328929044070458) (lf 7449485359) (lf 7449485359)) (node (lf 1761491) (lf 6125057710773940551712) (lf 1761491) (lf 1761491)) (lf 13577312605488510795824)) (node (node (lf 10268893331) (lf 1080981567642140758) (lf 10268893331) (lf 10268893331)) (node (lf 991257) (lf 1071971068376105040) (lf 991257) (lf 991257)) (node (lf 136904298930391) (lf 8781587032269226901566) (lf 136904298930391) (lf 136904298930391)) (lf 3195139)) (node (node (lf 990878240020267148) (lf 8634040080386325397528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1745093) (lf 7231790286609372577804) (lf 1745093) (lf 1745093)) (lf 12986944728738600517712) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3391821) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 9150359765465805717532) (lf 12819095703) (lf 12819095703)) (node (lf 14027382981) (lf 7969714092754625363980) (lf 14027382981) (lf 14027382981)) (lf 15504007331)) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 860197) (lf 8855392013067104190508) (lf 860197) (lf 860197)) (node (lf 7449731147) (lf 8781415873493153955862) (lf 7449731147) (lf 7449731147)) (lf 131407411962027)) (node (node (lf 10403094675) (lf 1008905281637974068) (lf 10403094675) (lf 10403094675)) (node (lf 7583703057) (lf 8855446073854818779212) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 8560054953404329705510) (lf 52232775721031) (lf 52232775721031)) (lf 1859795)) (node (node (lf 48930482233353) (lf 1117024658312331376) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124061) (lf 6493974564656153624584) (lf 4094124061) (lf 4094124061)) (node (lf 14967005339) (lf 8560262138778398425162) (lf 14967005339) (lf 14967005339)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 7822338307344378200092) (lf 123705863905425) (lf 123705863905425)) (node (lf 15638143185) (lf 7674521155976508391444) (lf 15638143185) (lf 15638143185)) (lf 61029808365639)) (node (node (lf 385035) (lf 774702708119928856) (lf 385035) (lf 385035)) (node (lf 129205167038635) (lf 9150422829054728552500) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 7674737329858134196246) (lf 62128917192783) (lf 62128917192783)) (lf 7584211047)) (node (node (lf 99516071190675) (lf 954875280517398604) (lf 99516071190675) (lf 99516071190675)) (node (lf 1532083) (lf 8855473099850629562452) (lf 1532083) (lf 1532083)) (node (lf 135804653068487) (lf 8781541985277836836906) (lf 135804653068487) (lf 135804653068487)) (lf 16577781975)) (node (node (lf 972865490711134344) (lf 8264916047727113371672) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17181425840) (lf 8560036922513145774088) (lf 17181425840) (lf 17181425840)) (lf 1810645) (lf 3375389))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 8634085118581622439964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772262603) (lf 8781388850795878055956) (lf 15772262603) (lf 15772262603)) (lf 135805726941351)) (node (node (lf 1433735) (lf 774704907143184412) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 9150548929844295155764) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 6272613645666841002010) (lf 132505178579089) (lf 132505178579089)) (lf 1076488969238724782)) (node (node (lf 7822122132367603810436) (lf 1053958870366240852) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16577454247) (lf 8855491120846208843872) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882073) (lf 8781587024572645507120) (lf 66526426882073) (lf 66526426882073)) (lf 2097372)) (node (node (lf 18143888187405) (lf 9150422813661565763608) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 8560262102494514708488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025162959) (lf 3260715))) (node (node (node (lf 9739988966106397196292) (lf 3441009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 7527109346167288709164) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939107644646129676) (lf 8560262109091584475156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1908967)) (node (node (lf 9731940489) (lf 810742500255236140) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8265105217603160948794) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 8560081971703559094304) (lf 1728659) (lf 1728659)) (lf 132507192074417)) (node (node (lf 14429708439) (lf 1035951066443415563) (lf 14429708439) (lf 14429708439)) (node (lf 33539064487979) (lf 5903588682303826657288) (lf 33539064487979) (lf 33539064487979)) (node (lf 136903762043033) (lf 7969903274725300846660) (lf 136903762043033) (lf 136903762043033)) (lf 3449251)) (node (node (lf 2214846487) (lf 8855446045267516456984) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 7969660049559096819724) (lf 117111747289221) (lf 117111747289221)) (lf 123710025179345) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 8264952078723155656732) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564335815) (lf 8560027917512914272268) (lf 14564335815) (lf 14564335815)) (lf 15638225061)) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 7046832137) (lf 8634085127377715462188) (lf 7046832137) (lf 7046832137)) (node (lf 14027448523) (lf 7674638250666331865110) (lf 14027448523) (lf 14027448523)) (lf 130857656139946)) (node (node (lf 12013723795) (lf 1035926879670681652) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 8855491109851092566092) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 7674638259462424887334) (lf 47834326425623) (lf 47834326425623)) (lf 991349)) (node (node (lf 84122774184073) (lf 7526974227183351070744) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 6125057697579801018376) (lf 1564735) (lf 1564735)) (node (lf 122060556353690) (lf 8781650092559614853200) (lf 122060556353690) (lf 122060556353690)) (lf 3195157))) (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 8855355975473992138780) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874766020804) (lf 6125012668180596998164) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 108203214782563847118798918)) (node (node (lf 647199) (lf 954846692946640920) (lf 647199) (lf 647199)) (node (lf 8633913991695816810634) (lf 8855355988668131672116) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396716473473078771788) (lf 8560199059796312801302) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 110620845065368920025317422)) (node (node (lf 117110136283283) (lf 1035940073810214988) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 9150666041026793046100) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 8781623050071129653290) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8121032793)) (node (node (lf 10404224882845061103626) (lf 6862999526919656341528) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 8560054936911655288840) (lf 1597507) (lf 1597507)) (lf 15101305037) (lf 3490077))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 8855473069064303984668) (lf 11611185315) (lf 11611185315)) (node (lf 15772246211) (lf 8781442893991406600212) (lf 15772246211) (lf 15772246211)) (lf 9076870068535266394278)) (node (node (lf 1695919) (lf 954848892238331932) (lf 1695919) (lf 1695919)) (node (lf 96768634470564) (lf 9150593965840568942644) (lf 96768634470564) (lf 96768634470564)) (node (lf 132506252353681) (lf 8560054946807259938842) (lf 132506252353681) (lf 132506252353681)) (lf 62129856913489)) (node (node (lf 7822230220957885309060) (lf 1008923973335646294) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135252682358950) (lf 9150639029324633423974) (lf 135252682358950) (lf 135252682358950)) (node (lf 66526963769369) (lf 8781650074967428808752) (lf 66526963769369) (lf 66526963769369)) (lf 210014640521278)) (node (node (lf 85837127663780156267462668) (lf 9150503878454858579992) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1459212463387459588) (lf 5534689831825006821388) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1008928926440472734) (lf 3506477))) (node (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 2617548809) (lf 8633913990591875072044) (lf 2617548809) (lf 2617548809)) (node (lf 990906280989769924) (lf 7674539171474529533974) (lf 990906280989769924) (lf 990906280989769924)) (lf 1974505)) (node (node (lf 10805715081) (lf 954857688331354156) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 7896161338824648720460) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 8560262115688654241824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153054011731804368)) (node (node (lf 1677910037) (lf 1117015861950873696) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 7969660047360073564168) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 8560199086184591867974) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 4228112411) (lf 9150620972045170425880) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 7231799293808627335180) (lf 56630687883331) (lf 56630687883331)) (lf 9445746397716005191840) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 10625756950164884619280) (lf 9150395794262824747036) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564253833) (lf 7674737324360576057356) (lf 14564253833) (lf 14564253833)) (lf 15571108004)) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 8855491092258906521644) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 8781442895090918227990) (lf 13893198023) (lf 13893198023)) (lf 7315742797)) (node (node (lf 7748434236364146507923) (lf 1116991672695062580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 8486466160781729382484) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 8191246172719034187814) (lf 119311441748167) (lf 119311441748167)) (lf 991351)) (node (node (lf 119307280507017) (lf 8633778871607937433624) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325087) (lf 8560027915313891016712) (lf 12819325087) (lf 12819325087)) (lf 1810525) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8486457122796149047324) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874766004360) (lf 8559982885914686996500) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 135805726957799)) (node (node (lf 1187975) (lf 1008889888743620632) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 8486457135990288580660) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078755344) (lf 8781587010278994346006) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 132507192058063)) (node (node (lf 99516071190661) (lf 1117004867103031372) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 8855473100950141190230) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 8191237171017337569328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754200477912)) (node (node (lf 12550643867) (lf 8264952076524132401176) (lf 12550643867) (lf 12550643867)) (node (lf 5570650179) (lf 7674737322161552801800) (lf 5570650179) (lf 5570650179)) (lf 14832738461) (lf 3244321))) (node (node (node (lf 188423) (lf 3441003) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 7527082324569524437036) (lf 12148056197) (lf 12148056197)) (node (lf 51132727140427) (lf 8560181044298291658772) (lf 51132727140427) (lf 51132727140427)) (lf 1908841)) (node (node (lf 2214731789) (lf 1008892087766876188) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 8855491096656953032756) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8560181047596826542106) (lf 14430150867) (lf 14430150867)) (lf 62129722499121)) (node (node (lf 84023517438318590189256710) (lf 1035945571368353878) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989973884518550) (lf 666609718516678668) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564384981) (lf 8560199081786545356862) (lf 14564384981) (lf 14564384981)) (lf 2105593)) (node (node (lf 86322065875085) (lf 8855392002071987912728) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295802051) (lf 6124985642184786214924) (lf 14295802051) (lf 14295802051)) (lf 53332690018385) (lf 3522869))) (node (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 7046832167) (lf 8265060173910305767468) (lf 7046832167) (lf 7046832167)) (node (lf 990906280989720716) (lf 7969714098252183502870) (lf 990906280989720716) (lf 990906280989720716)) (lf 59930564976683)) (node (node (lf 14027071633) (lf 1053936880133685292) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8855392030659290234956) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 7674593222366639472676) (lf 119311307415701) (lf 119311307415701)) (lf 1153054011328954544)) (node (node (lf 48930482233367) (lf 1117019160485757030) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 6124994647185017716744) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 8781587036667273412678) (lf 15101272217) (lf 15101272217)) (lf 3326217)) (node (node (lf 6375858207) (lf 6641602571436743295004) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 8781325796003048243212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859683) (lf 3211591))))) (node (node (node (node (node (lf 155659) (lf 3162443) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 8486276978811053899804) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 6125039685380314759180) (lf 15503843527) (lf 15503843527)) (lf 1859747)) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 3288637449) (lf 7896161321232462676012) (lf 3288637449) (lf 3288637449)) (node (lf 7449747535) (lf 6494019608349008805910) (lf 7449747535) (lf 7449747535)) (lf 13355929156955920744490)) (node (node (lf 1812111379) (lf 954862086377865268) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 9150548943038434689100) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 8560081973902582349860) (lf 990910679573102740) (lf 990910679573102740)) (lf 2023651)) (node (node (lf 48930482233365) (lf 1117024657037197319) (lf 48930482233365) (lf 48930482233365)) (node (lf 102816283967642) (lf 5903651732698609958920) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967087259) (lf 8781650087062056714310) (lf 14967087259) (lf 14967087259)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 10805813393) (lf 8633913981795782049820) (lf 10805813393) (lf 10805813393)) (node (lf 15638143173) (lf 8781623033578455236620) (lf 15638143173) (lf 15638143173)) (lf 61029942616135)) (node (node (lf 253969) (lf 117656804573195) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 8486340042399976734772) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 7453367393773962166294) (lf 16040845519) (lf 16040845519)) (lf 1957999)) (node (node (lf 46732801187861) (lf 1053944576715079738) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 8855446078252865290324) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 8781695105466144456742) (lf 119311441649815) (lf 119311441649815)) (lf 16712130791)) (node (node (lf 7969714099905612644488) (lf 7527046284777389129752) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248542881) (lf 7674593206973476683784) (lf 17248542881) (lf 17248542881)) (lf 6241820701) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 8486466129995403804700) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094792527882) (lf 7969714097152671875092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407143526567)) (node (node (lf 1433739) (lf 1080947482781679640) (lf 1433739) (lf 1433739)) (node (lf 90673421238059478307651620) (lf 8486466143189543338036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948557) (lf 8781650060673777647638) (lf 16174948557) (lf 16174948557)) (lf 8855513644349823500462)) (node (node (lf 117110136348821) (lf 1035944471588290644) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819259543) (lf 8634112177562782056544) (lf 12819259543) (lf 12819259543)) (node (lf 48934106603545) (lf 8560199074089963962416) (lf 48934106603545) (lf 48934106603545)) (lf 761917)) (node (node (lf 18143888236557) (lf 7527109335172172431384) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 8191291192222633558024) (lf 13624729795) (lf 13624729795)) (lf 15101321431) (lf 3309863))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 8633886968994110799916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114947140) (lf 8560226080294565445652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1621361844068098150)) (node (node (lf 3288604689) (lf 1116978478823964700) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8265096210403906191418) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 6493992592248802672672) (lf 14430134467) (lf 14430134467)) (lf 13577312605488242360368)) (node (node (lf 10671562903) (lf 1117010364392734806) (lf 10671562903) (lf 10671562903)) (node (lf 171531867422744) (lf 1071975466422616152) (lf 171531867422744) (lf 171531867422744)) (node (lf 123709622509721) (lf 8560262132181328658494) (lf 123709622509721) (lf 123709622509721)) (lf 3227907)) (node (node (lf 990879889489035404) (lf 8855401009271242670104) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295801989) (lf 7305577262904345001996) (lf 14295801989) (lf 14295801989)) (lf 12986944728738600517664) (lf 3162431)))) (node (node (node (node (lf 548883) (lf 3457357) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 6862999529118679597084) (lf 14966579351) (lf 14966579351)) (node (lf 14564253893) (lf 8560009903114404757516) (lf 14564253893) (lf 14564253893)) (lf 15772442819)) (node (node (lf 81000834017453136398098442) (lf 3391869) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7046733833) (lf 9150539918246993887276) (lf 7046733833) (lf 7046733833)) (node (lf 6375989319) (lf 7010555464011580047382) (lf 6375989319) (lf 6375989319)) (lf 131407411765419)) (node (node (lf 12013707411) (lf 1008905281906409524) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 9150593979034708475980) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 8781415882289246978086) (lf 52232775720983) (lf 52232775720983)) (lf 1859763)) (node (node (lf 5972959257) (lf 6346382606463792283672) (lf 5972959257) (lf 5972959257)) (node (lf 4094074925) (lf 7674566185375712411656) (lf 4094074925) (lf 4094074925)) (node (lf 14966939803) (lf 8191327260602071187536) (lf 14966939803) (lf 14966939803)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 15100813465) (lf 8265060165114212745244) (lf 15100813465) (lf 15100813465)) (node (lf 14564335753) (lf 7969669061156398088212) (lf 14564335753) (lf 14564335753)) (lf 56631493189671)) (node (node (lf 647179) (lf 810731504870522904) (lf 647179) (lf 647179)) (node (lf 129205167022243) (lf 7822338320538517733428) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192781) (lf 8560181045397803286550) (lf 62128917192781) (lf 62128917192781)) (lf 7584211023)) (node (node (lf 117108257235091) (lf 963882479772155980) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466531) (lf 9150621005030519259220) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 8560199070791429079082) (lf 122609976533143) (lf 122609976533143)) (lf 2023655)) (node (node (lf 972865490711117960) (lf 8633850929201975492632) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17181425824) (lf 8781397851398063046664) (lf 17181425824) (lf 17181425824)) (lf 1810637) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 8855446047466539712540) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 6494001592850987663380) (lf 13893198019) (lf 13893198019)) (lf 131407143297191)) (node (node (lf 1695879) (lf 810733704162213916) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8486511179185817124916) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079633) (lf 7453205266386399789082) (lf 16175079633) (lf 16175079633)) (lf 1974385)) (node (node (lf 7822230220957885309074) (lf 1080980468130512980) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16577454231) (lf 9150639026026098540640) (lf 16577454231) (lf 16577454231)) (node (lf 66526963769429) (lf 8191327243009885143088) (lf 66526963769429) (lf 66526963769429)) (lf 7449862207)) (node (node (lf 33537319477269) (lf 7896125281440327368728) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 8781623031379431981064) (lf 1613893) (lf 1613893)) (lf 123710025162911) (lf 3375405))) (node (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 1035923583015338118) (lf 7822257251347178405932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 8781623037976501747732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136905372803303)) (node (node (lf 10805715085) (lf 837764098019508268) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 9150548933142830039098) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 8560181050895361425440) (lf 48933972254741) (lf 48933972254741)) (lf 141303419363505)) (node (node (lf 7895918115861830975622) (lf 1035951068926492768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064422427) (lf 5534689829625983565832) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272277) (lf 8191291225207982391364) (lf 15101272277) (lf 15101272277)) (lf 3482023)) (node (node (lf 4228128799) (lf 9150593950447406153752) (lf 4228128799) (lf 4228128799)) (node (lf 13758931077) (lf 8191020978444014092300) (lf 13758931077) (lf 13758931077)) (lf 123710025179297) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 53328528777233) (lf 8486313007608072929308) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638077639) (lf 7969759128750899150860) (lf 15638077639) (lf 15638077639)) (lf 15235326117)) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 860169) (lf 9150593961442522431532) (lf 860169) (lf 860169)) (node (lf 14027448519) (lf 7969786155846221561878) (lf 14027448519) (lf 14027448519)) (lf 129207784521898)) (node (node (lf 14161207443) (lf 1053941277911760948) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 9150639015030982262860) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 7969786164642314584102) (lf 52232641372183) (lf 52232641372183)) (lf 958549)) (node (node (lf 119307280507029) (lf 7895909108658213191704) (lf 119307280507029) (lf 119307280507029)) (node (lf 1432179320012783646) (lf 6493992579054663139336) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122060556288154) (lf 8560289168072744091736) (lf 122060556288154) (lf 122060556288154)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 972891882010476680) (lf 6272586620770541846548) (lf 972891882010476680) (lf 972891882010476680)) (lf 108203214782563847118798886)) (node (node (lf 647215) (lf 954846693215076376) (lf 647215) (lf 647215)) (node (lf 8633913990596238000266) (lf 9150503893848021368884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12396644407632502292496) (lf 7969930271034297679894) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507192090855)) (node (node (lf 86321931657349) (lf 1053954472319729740) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 8634085150467459645526) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 8781650071668893925418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872496543863466164312)) (node (node (lf 10671595675) (lf 7527082313574408159256) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 7969786148149640167432) (lf 4765294659) (lf 4765294659)) (lf 15101304989) (lf 3522845))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056227) (lf 8855491083462813499420) (lf 12148056227) (lf 12148056227)) (node (lf 8634004080183119200394) (lf 7674701299961603538964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8781695141208057757862)) (node (node (lf 7600842271574581133446) (lf 963856091224653852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634470540) (lf 8634112153373526245428) (lf 96768634470540) (lf 96768634470540)) (node (lf 8855446076609906966672) (lf 8560081968405024210970) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856913457)) (node (node (lf 1237015) (lf 1008923973604081750) (lf 1237015) (lf 1237015)) (node (lf 135252682358934) (lf 9150666050922397696102) (lf 135252682358934) (lf 135252682358934)) (node (lf 12691792317210438565912) (lf 7674728344649111994430) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 210014103650366)) (node (node (lf 85837127663781805736230924) (lf 7896161310237346398232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14295802051) (lf 5682263784414951669772) (lf 14295802051) (lf 14295802051)) (lf 1843297) (lf 3522861))) (node (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 7046750245) (lf 8855274919476792344620) (lf 7046750245) (lf 7046750245)) (node (lf 936861435992506508) (lf 8559982887014198624278) (lf 936861435992506508) (lf 936861435992506508)) (lf 2040041)) (node (node (lf 11879456905) (lf 963864887586111532) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 8265096220299510841420) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400518164) (lf 8781623044573571514400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153054011731804336)) (node (node (lf 48929945346069) (lf 1117015862219309152) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834534455804051482) (lf 8191020976244990836744) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564368537) (lf 7969930297422576746566) (lf 14564368537) (lf 14564368537)) (lf 3211529)) (node (node (lf 6375596059) (lf 8855491081263790243864) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 7453160222693544607756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9445746397716005126304) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 10805829789) (lf 7527109337371195686940) (lf 10805829789) (lf 10805829789)) (node (lf 15637995657) (lf 8560181039900245147660) (lf 15637995657) (lf 15637995657)) (lf 127558517031076)) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 9150638997438796218412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 7674701301061115166742) (lf 14966972619) (lf 14966972619)) (lf 7315742765)) (node (node (lf 1220629) (lf 1116991672963498036) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 8855401042256591503444) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748119) (lf 8560199068592405823526) (lf 119311441748119) (lf 119311441748119)) (lf 8121147495)) (node (node (lf 88520954912905) (lf 8855139800492854706200) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564847) (lf 6272640657369000624136) (lf 1564847) (lf 1564847)) (lf 6510321749) (lf 3293463))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 8634031075386093895708) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8781343814799604269076) (lf 1663051) (lf 1663051)) (lf 131407277777095)) (node (node (lf 1302673) (lf 1035911486239457304) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 8634031088580233429044) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448525) (lf 8191327228716233981974) (lf 14027448525) (lf 14027448525)) (lf 132507192058031)) (node (node (lf 117108257235077) (lf 963886877550231636) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148162724) (lf 9150621006130030886998) (lf 12148162724) (lf 12148162724)) (node (lf 9076798001593970114710) (lf 7969885249331675054128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754200363224)) (node (node (lf 12550627475) (lf 8486313005409049673752) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 7969885227341442498568) (lf 13356277955) (lf 13356277955)) (lf 1826911) (lf 3277089))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 810742502000967812) (lf 7822230229749414133804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921869) (lf 7674755343157132083220) (lf 44535388921869) (lf 44535388921869)) (lf 66528037642343)) (node (node (lf 5435957261) (lf 1035913683047514123) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 9150639001836842729524) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 8560226083593100328986) (lf 1745107) (lf 1745107)) (lf 62129454063665)) (node (node (lf 10256777027746147745798) (lf 1053959969609433174) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 434201) (lf 1071933684980760588) (lf 434201) (lf 434201)) (node (lf 136903762043093) (lf 7969930293024530235454) (lf 136903762043093) (lf 136903762043093)) (lf 17248952545)) (node (node (lf 720662262378037388) (lf 9150539907251877609496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867589) (lf 6272559594774731063308) (lf 14295867589) (lf 14295867589)) (lf 53332690018337) (lf 3178809))) (node (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 319497) (lf 8486421102795223040044) (lf 319497) (lf 319497)) (node (lf 1695823) (lf 8191075027137100775446) (lf 1695823) (lf 1695823)) (lf 61030076604459)) (node (node (lf 14027202705) (lf 1080958477897957420) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 9150539935839179931724) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217476) (lf 7969741127546529169444) (lf 990910679573217476) (lf 990910679573217476)) (lf 958563)) (node (node (lf 1677910025) (lf 1117019159478976523) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 7674521149379438624776) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930329) (lf 8191327255104513048646) (lf 136904298930329) (lf 136904298930329)) (lf 3178765)) (node (node (lf 10805829787) (lf 6862963500321660567580) (lf 10805829787) (lf 10805829787)) (node (lf 13893165251) (lf 6125012663782550487052) (lf 13893165251) (lf 13893165251)) (lf 7181492323) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p26447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d638b84f489e71c5c27942a380f60a8a223c07d088d13c638b84f090bf0194747485191062142416c8831059212e448888e901b224440647af91221eba009c87b0025201e4448e688fe3222440347dd8fe21f723ebc7f10fad1ede3f887b69093212c424482f909620ba412c84b1049204642588108f6b212c3da485990e2217a429c87110a5203e438880e907f227442c47ef8fde20fa419c7ef106520763f7881c907b20f44334857907a215a41cc865107120c643288308fc321943f047bf90ca1efa3b2c88b0ec91fd644587f48e9322643a44893912e1d22447c88f0e912236446874890f322543a4476791261d22382c8790e09004e3b380128ecb1d940094eb386e607d417483969c47042402e8e229c43018c71042278106089a6ecc0831bb1376e0418dda814701fc051409f80fe027a22bc08508ad09be033826e8573020c15c42b181060ac2159c083056536960418da4856f020c15b409d80fe027204dc07f0135028603f80a082df01940b741c181020702337c7270cdd3ac615d833704bd36863b18da09d5f15a4622c7290e71302e60581c7038a2fa2605cc0b03963112756ce51043101ce03180729c87010c0318e42881701a42054eab8baa3aa627285988fdb20f43f64ea78e960eb2405c7ef1015372e0238dca9d1f0114747407382e201ca3d1c8890f453a96082817302b53a8e040820b1d293a8610080d69d3f059408e4e9d881214ea3e5c7cb05453a6e0c7821c8f1f0bfc366426780be099a05cc78f01713a662be85fa9d2f03fc24b80d69d2b03fc749c49901ad3a4626785fa9d1f065403947d980b602e402d87d89d1b1b6425c4e8b80f6369a744c7fb0ee91dae02d807d0ed638ba743ce5104393a161dd8e6e9d0716a443a4e8181fe39fa404c88b101139fe04182f301ad0c6e18d80d69cfb03ec1184e25817238940ae4e7b8ac617ea73cc06705ea035a73ac1f500f239d273bc5d7097539d60848da68993132406b4e2f8902016c7174e7380b60fe23c4c0b90f12222440984b880db016c002806c8f271e4c05c4e7180b605e40ae4e6f8cfe111a736c5e11b5939ae3bc88169cd31e2405c4877912221dc3824e6780b601b2732c05b007201b2731c5e109751fae43287ea8f8b02e43e2821c9cc30be43664e5f80ca083c291816e8fef21ec3fb48058fde201272ec23d04bd1e2e3c580b89b5b02e425d8dad0f11396e17c86f49cb308ec12f4e5780b6036c045806d1cab1de43c1429f80f60a7a729c89f0fcb22443f24e518f361ef23c3c81d0fde1e1a71bc07f01e20b4c71b4e4f84260eba726c74910fe22444474e2b817e032c71547718ee22092440c88311011e463c880b89c970e541d74e49905e212c452482191222082723c2290761391639285c10ea9226e44e889b1be9388607a8e209c63126c06b4e1d81da38c23e5c0b91c3a1f2a721c0ed00e5390611b863104cd1f0e43d87c28ef321ec3bc4e3f82f208626d3c05d017238940b147e3913a1f8a3c0c88b0f0121d638287491b4e21d271ece390ea938ee38a8df51c731d246d3889a9c6f013404d4e3591161f2a719c229076538c603f804301352a663558a988ed7201405c876b0f251e363c680b88fff21ec3ff47c78f8e20f44014e2f87760fe2716c3bb0a2e0ff2715c04500e538a671280b89c4f1f6405c479b90f61e6a712c79b10f61e323ecc78f1b8a056a3b4c7690fb11e5e44487968f5321943d44e2383e6056a710c19900e5387e03180728f4b222c3d247fb91121fea70ec88b0f15386e10c8e0f81721f1670787b88f3b1e7443287c48f2b1e5c44487748253086409487bb11161e5215ac083056938660e388cc9c2f1da43e34e1586020d62709c89f10b7224442d4e118f8e02e43b48790856b0bf415a4e0f91121e22706c067060208ec1374e0b914621be371876f8ede21ba704c5bf0bed381e1ca8e058e3a1d4c6cfcd9f0e6d1dce00e802f04bd1db644d88a10ee61db443488510dc609e431b4e03895211d2700c73102d20cbc1ab4dff87be16e427f4dfd848a091c38940918b7a02423b8c771110d37ee10983b29bf3168c10a85e69bef05a41ac4df58e3a1d526f9c1391be30c941a04de98e9217a46f4888e9bdf1cac6f1466f8eb219ba6f6c241006137ae2f3871709b6211441184f29bd322444214dbf89ba15842dd813b0a011f6e3a48dbf0fb5379e0a083409bcb1ca42b48de38eba1cf26f0c7b11047220c411466f8cde1ce2414c89d1051377e44187da9bbb0c7418a80d6844f092c17f82b28123089c04881e29bb70bf41584dd985f60aca6ebc5af089a11d26eac89b113a21a26e9c5e51ba3220444188449b9f0e0c1c38083047a0bf41594dcd8a5e14a408e4dcb80c603dc03947e791121f9a6e4c0c301a608c26e3c8011b8b21943ce4dc3864e0cfa6e0c0c9019e00c26dfc8831125090611f82410e2536f637a86fd05f236ee25380d69b731d7439f4db781ea08040cc82309b6b042c0a64db38b6a11f26d8c57b0e7d36be3fd8dad9112204a29ec2f90d9514de29e87090a6d36ae12e8257006136a62de874c9b4f22744464da584860ac26d1c2c70fa71d243e98871112936862da874c8983130426880d69b3f21f46cec89d11352ce66ce8b270a8a2ce26cec5490a9e2c7a270c4e109c600c2233c6a10b42119a39bc7150e6d) (q (ReplayFast.packedGroup 6 0x14e227ec1bd0b2911a6052811f00f201dc27e807d00ee1ecc3db880f109a17ac057c5410b5a37fc27f8933079e11a2052c11f0e2a01e403b80a5129202bc2a085490aaa178c4ad88c109ba36fc0a08dff11be244c49981d1072212bc3db874912f61a744bc86750c0611ce1f2861a815f02944a4871d015e1cdc43f88870f5e21243448d6d08e51a2605289490f5e047c03c80770bc213f60e884739db6237a057c0a5129222a403a807700f602bc36d85bf0b8217844ad86890b5a137c2ca859300a613f41e0810d006211cc60b824904961eb6398871288e704341e0805303ba11cc04e80bf018603bc0e08457055e33aa344c07900fa16b42ae86888db702944a4811f00f201dc76d88df0f5a35b40e888411b3a1b6a3d6c7ad0f6e36744268cd89db7051c09d891306c623026b6c11f00f201dc0ea8df907223c4266cc6db0bcd1a266b68cd90b2213fa057c0a512920f3c18d80a5129215744ad85c10aee23040578363122637e40a388de815f0f3c0528949015e0c6e26f85ad09fd02be4208d9d10861ebc0528949023e01e403b85770aba23044ad83630b82244c0a386db03a2237a052c4a9023e1c7403e807b0a9e029442188451042216c44084f309ee1cdc38083cf0cba0c6c49985af1bae25e434486870d3e1aac35388fb12f6188c37c82d308f9029608f854f0e3a01e403e807700f602942f080af11be37e44608edb09e613dc38084db12b63c7439b887f10fa1ebc42d8d9d03aa1d543a2838d072a1a1c4928f0712f13c761e784a90cba15ac21a84050cca25ec3b0861b0dfa1bd430183150d993b6e38e881f104a367444386db0e6d1ec641184f2815f153c254811f0e3a01e403e807b0b6202bc49287b10e6e21fc3f2882110b613cc27b87010e060f3c1bd87450d0e25e46eb874d12661d84257897a8f6317842a7865d0f62227c36d47b1895201e403e807b0fca208442d84f309ee1c0438183cf06360dec49987451bae118e3438978815f16c42f082130a9e047c38e81bd03c6012c05787370cba1b6c44f882110b613cc27b870109b2118c2cc46db84261c743a887550daa0e5476d897a88c701f403d831b1266113404c897911f61a7c343431b879e01f403d84630d0e3b4c4bc40af823e1c74454807500fa01ec43f887d1042216c6ce84f309ee1d5426c8701072a16641c1810f066600c422a844b12f224cc2318686814b153c08f807900ee01ec2f385bf0b82256c2728f1d014a21fc3d787e51042075427988df0e0616c41bd831b0b2902962a7811f0e3a1c54052800b000202bc03c80770e6e1b6c0ea88df0b6216540ee874d09521d844bd84af12660f8423e46db8f621edc411874909ee1b6c23184b907a61fd440a4f1d9e3a370e46f838d07260e4449288fb122609646e14f1d8b82256c27285bf0b6216540de89250712244c09c836511813c6e2d7874c9e331d843a64f17828a141278ac6070c0a00c2789c83f11190c6e0de892486270c4c18d4f11918205044894f0f86320eca786c6030c393c2e44683230fc60dea784ce4d0e6d3c1e1c9839111f6244c156832707013c16191837a9e0708f41594f018e6e220442e4eff8ec61d3277ec07f01de035a77dc01904bd02462de809101ae01fc0f14ef98b5e1662382c63710a61c1277bc04f01393bd60fe81fb191d34ee69d81f919313bce10280fd1d25222602e85171112371c0b1477f8076017406e8ef110f61e5c3bf4ef1839a022a777c6090d253bb617187910fda0e5a775c03907f23a267448e669dd3010c04e45d18ba213942c94ee7840e044c0e046b58daa189c35a45f98afa17ce2fc874b0be53b960fc815a9dc713942d585c70b253b8608681ff03b20702325c1c10236164a322c6450c961c4a3e5c07b05d20dcc3e54edf82a216ec0f14edd864a0cfa76dc761075d3b66251840a8fb71f6c19e4e5580ca083406b408d806a11947338e5501193b5e1d4874c9dab006470f4ed38c06186a768c2f90dda0c7a767c43303513a860328ea09d9b08643de87791ccd1bce379874c873b0e7406b43c5878a022a765c2f704223a526d4c04301ee38dc169809f074a36a2764c2111b753b1e3d087ef0b893b161d2874c9d871b2c36486090d2d3b062ae8ebf89ba37fa75ec5e3096d3aee1db83f69d731ae406b4eb780220fe2742c4a71d093ad61a783470e2536ee1828dba9d4b180c34b4c6188ca023262ccc610856316274bc5e3043539462ef850f043639440ae4e8f8a2e058a742c3050d9539d62848625081539ce3158e71876e0fe2737c4cf0df939a626386fc8f0b07ac1e2c7850f7e08621e1c3c507861c4a731c7590e7d395e1d3874c833f03d40cf80451c3d390644988490bc938b60238e1e913b05e4711435b82de1cc41aa435386a61c2c1ad47c78f8e0fe244cc7cd0fd60e5a3b5c4890ed5225e2428e62912b01f4737489180fa3a12447c2ed1ce9222e0308e409113122c716488380ee395a43dc1ed1d4921c60348e9690cf07b47384865890639ca150c07b054106ce03c81b2836b01e40da43f980c20fe2045c0770115110e03e844287ef01841fb43fd80c20ff21fdc06107f5058e02e816282bb01740ae415f80ba057a0b0c05d02c1056e02e815a888301f4220444580fa1112046c0770119023e03b808e88cf12bc233433d8e320cf227bc71709ed) (ReplayFast.packedGroup 6 0x3df64bd85e69ef73c9c2b84f258ad23c927bcc57b0e79132e2da84ca9eef08bc1d944798b7a11e249bc6a5126d3dd62d880850102165a71dc5bf1c753dce2bb85009ee31a9c3a94f6f909621fc621c71d0e6d23f604280830d3a3a9447e4c0980fe02047b741d58e921edc0ea44cb810a01fc26584789803020c6008c09038e072c6214c09980201fc0418bdf038a30227b7c5b70452078a49bc08501061a7c49b4f6b810a02042d68f6a9edb136c2a384f2904f1f744134edf80fe009400b80811dbe077a7b5c4df0b31333631c8712986f21e43b786e090df21bc43c4c0180fe020c0408c01199a073461b4f13853a3c4c3414f699c721d4a7b3c07f01060c6416b4f65810a020c34d86a1126f3a9449b4f6391da1a7c48c48ff91fe260c35188fc91ff1a6c34f88fe9d5302140408ea89ec316c40f14f5f844a0eba7aec77109e53d6e03f8081044a077a7acc0c701760c7a3d8c7b10ecd3d5e79384f09e131c547844f558e5215b46f14c0d839630327a9c2fb048609ba3cac79502b53d4617a8f4c9e9f013c04f42498492092c3894f4d847609ba7a5c5d5017e135a7a4c5ef0ba93d1e31883fa9e8b04244ad4f3f88ae16bc0e84f3d8e461d4a79dc0fb1e73080c06b4f3381f63cc610280d69d130bcc166823d0561393e7278bbb04fe346a716c0f51c59393e149827905222eb244dc89b10f938a620080309c4b117c22d8be49bf31b8c6f5c76f1109378674483f683032fb40c08bd49b8703f40778bea9b7301440a8497f8cfe110a4bdc849112525e604182fd01ad25b6082810917ad256e02e8e249293015401849338e5e1c4a049c31701260b5a492c2df046a0af415049138922189c1fc48fb83da38a40b048df87320cb41c048c18afa17d239fc73f076522a633086e291431d1c2b885c1103e218e6ce875090c316046dc484d8e8e17042358673072a393a3eac22f0b663cc239fcecb0bf519ce3a385431bd5183e35686e28ae3136c2a184f288d7136c23545658bce157e42488a488d7150c72284f310462282193c58103510b262d984fe855b1cac33982538eb21cea0e8c4e50b29055608681c0829f055400c814e814b01dc03c80a512fe3cec46f82ad04a6218c3db82c907220e3448989250eba0c9c1a0811f03a2084c1cc83ae88c71aac3a942c984a6118c43042538592094c231c46b055a1ed403b8f3b11be01e40e981d5014a25fc231855f12d911ae3da807900ee3cec46f82ad03aa047c2b28f231291118e79d88df014a25fc2b8857f1292048c4604253855a094c4a4871708c60b24449446384a6252445280a512fe01f403d84630c1e1cfc3ac897b08d61a844bc89330c060f8430d473f814a1cfc4bf460f814a19dc4bf4565855a3cec46f807900ee075408f81271e66244c385834088c71d141568f3b11be02944bf807900ee1504231896d0afe1594460895b0246136c0ea85799bc213ca231c745055a3cec46f80a512fe01e403b846303aa074c09182130eba23042b68f3e88c73cec46f80a512fe118c2afc2151e79118e3db884d0a820ab40528f3912fd094e1568f3b11be02944bf807900ee094c3a284630a8215c42af857912da256c46085c1042a37e40e987af1085118e12980a512fe3d142dc89330d421a744bd89790c0619cc2394253855a0b2444987d500fa01ec37f825308c50b2679d8dc2855b3cec46f80a512fe169c2d485a3129224cc4b685711e6d094e129807700f61c644898603055a093c12c82c911f50ab6052897f0cee1872129cf3b11be22a403a839307220e3447d8913124a0c9c1568341067e0e1c0288253021a00c430784550d2d3d16052897f07ca19dc7a1c4ff1e831c3430d4f3f92b6392c7224f3d8b02230279dc0a512fe16c479a4f398bce15a42e0895a9e6f137c6ff4f358eba1d32799c0a51bc625fa798c5fb0bea0ecc76583ae9e5f1d643a64f2d90f21dbc3744f2b81e6027a794c70f0c413c9e41288929e4b1ca439e4f238b5a305a790c22f0ec617ea78fc327070d11ae34d846a9e3b137c2824f118cea186a783c32706813b6e35387509d231cc429f4d6d8e620d5a675c3e509ba140a60bc3e50a0d17c63b185f08d0f1d7c74840a5814a0d846f8891289fb20fc3e740a5814a1a1c4a4859f09f91a1e0528edb11be168c4b684df0b3a1a1c380c56f09fd1a1e0528edb11be16a41ef89328ba31cc40b48356814b029427ec37b12d911ae355868488d3180c349437b8b563bfa057c76304520eba052c11f0e3a01e403b807b014a02bc4a4854f08d2305c421884510821ebc3f288211102367427984f70e6e1c0c1e7865d08d61d140ea837b09fa237c49285bf0c3606f43aa870f072a0e0a235c0af1292153c08f8c171086208427984db12b613dc1e7870110b6203405284690e2a22a403a807d00ee01ec425846b0d0e24cc4bc85af089a375c2c98ef90ba211ec079820b021a077406b81c111be0e6c7834cd98b5e11342c944fd80f201dc03d81d506f6237c49285b109f9305e05789490a9e02942f285c112b616fc08f846906ca1b6c46047b38f6a224a36dc73102d21a262b5853888d3136427284f312b620842e08468815f137c057446990861792057c0a5023e01e403e807708d23b6c46f821511820504489839103aa1ecc3db880f109a02bc2f285bf0b82256c39881690ac2))) (q (q (ReplayFast.packedGroup 6 0x20947b6508787a6403a842c4a921071a9c37a5081809a028a83fc7610de941f633490008d0317fc3598680a0f71a7c34e8a5c9ee319747b886f4a0f3133c37a4811865a0e641c1446d8112224c408846c945f19d430e4a2d945e41e451685a1147541e62d185a915ed28be2d2859f0b4e28ba83bc04d013941d62ce8f18a0e7290c2d48afe987f30fc62581c717e541c630086690c3941be7c7861aa0db125422b506b9e4e13da834c1270f61419e3968652a0cb17047be5063878e127422b5061886a012421d4a458a8a291282fc13300613c067808f909e2f157c2f24dd18bce374439b43ed8b720fb478b505d92e217044b1502b87c22dc27a5d02b1e95092e125823d0c39416e3978354a0b313a40184f998cbe3e6282bc3e1101d4156356865f1c09414e38184f2a0a30e543a94c6990460cec279466b8cd63f72595c7230d5a1d4236ecb310d5a2caa369c6dd0da631a2827c6ab0d662d22826c6ab0d662cb280dc6ab2035412e0188335209313a4389504782160d62822c4e902d63a423c4c0eb0f11408e3b090229e0b0e24782504386ca26f2820c36513813c6e3b08f1aa07f20944438c42a07b1aac702503b84b6188281cc4c70cea0f8421c503794b2049c59a50358e2a1c5c56150338c0219b430e50318d5a3cf2817c1ff01ad288e1c48391144523ee02e88faa05b18ac6cf4f018e3a197c780502b87120e44513502994360e345555027835210a40d2502584260eaa811c3190759408612182fb0571407e086815293af15244eb4e539ca61d4a80ec3890722288280dc6b315b13c2e1c48f0a83ab1c5c1c8812703a9406617f86c8a02f153c2a18acc9e972aa41c68a189ca307c472847cb83ea1f2a6ecc4a11bb101b6072806c8db7139436d48a18e4a22827a4c4991e9522260fd88888d6b124435a476b81ca1daa6ddc07f1b751d9602f87649e8f07dc0da4ea58b5e3a9279dc4911e8d318606f8c609deb0bdc79d4ef1840a3d22737c03b1de134ee77a8d3a912f1d7c737408d81be023244ac0e9112d2246246889491171224448488385d6222a01ac03511051c062d987009d5b12047564b718b7a2dc2787c7611e1d3ea61008fa89f231a6c7c845718b3e15c243dc05d10f536c63ad8db09feb18ec7fa48fd8d4a23f2113c68d044d369617d8da4a02b035422b501385fe035a808c4af0bc93e561148f94a01f0cb41aa4f6d824a3db26ffc4df1bfd403618383b2a017157427f45378ad614da804c71106b1401e0238e588d8f128417f868f0d8d3e9e11b8fa6a00b01440a94cd195161a8c5984c0d87220e4c5354c05980a30346684b7598522e040ba8b74a00716cc28050018e5e18043294dcf870e0b346e74dbb80c603b46dd4fff8bc612ea362c17b0212071c06e86c49dd303b47744ffd85560b627fdc4df0b29183630680309b3f1c746cf87509ff3167c7fbc54f1e113ab61dc845b088137663478f3e87a7090c6ec404180820f4a362c1ed1d5a056a1e5c08500ca0d441a48dfd0e260f2c01846c38d8603543624ff58e0e1c346fe8ff385ea09ba6d6c2e301d61b7c6d64c2f96ea05fc6174ff18a8e152c2a68b289fdf3bfc118493f9fde250c2a4893e9fdf153c2a289549fdb22ec2a78feb8e7623227f4c1db013925ee4bd85ea9fcf07b4073895a878b03741e24c05839a07146024fe58a2e22e27f1c78101151d9603d82370ec93f8630d8fdf8e1a14127eec6010c353f6e0be81ed04393d1640087ff1b8a1e34003815c97771c34383853a970f2eec5d6465b90121f0232bc65b0e0e195a5b9c71d0ea12dc604c847c96db07cc7a24b6b96d62dcc5b481c716e12dae5b58b6d03962e1a5b5c1cd038a2daa7ecc8490ae2179c08f821303491dde01c8e6707a61fd43bb4fc580ca018c7e24fd786be242239dc6771f7d1ca6394873a9fab049427b4fd389b613c27e8c27f1a413f3e3958c7a9dd70edc7754fcd84e209d45db4fc7819e032c03480651f8e17527e5c06900ca137429d4fc980d201940318bcb170614445e04fc789ca14ea5bdc18316f53f166148fc5030a2dbe0bd8b6e9f8b019461480631f872dec0ba8b729853062c0c4817f18513f06133879d02c53efe395873a977709c45dd4fbd8b621d32794c2591e520cfa63dc06700ca0c941ac4b8f80ca018c63d8b7f02f62e3a63dc18b02fe31ea7ddc6010cb13ee60338fb905220a2c67d4fb980ce018c5d08285172901b63bd880100da0fda7dbc68f0d22194a7dac2b9065a0e0a7d9c5b103cd1a6630486989f63190c7a64faf818603043664e1b83de386a7d6c1f30212058a7d5c1f9020a05d40ad4fa9832605ba7d3c2e704cd3e960fc81629f470fc402886209f43128434583cb08ad3e7e0d8843f0b2d3e76032816f004a035a7cdc06704de009c06b4f998e3e1cda7cbc4dd0f5937fe2ba8dfe9f2b16dc2fb446b8b3e11aa7c9c1e303c2012c04f4ea5889a11ea407c6011d490a9e30182a70d2911be352808910f2203c23745358e6214d27c8c6a90bfe1a027c7c3d907d200c27c6c04f01453e2e1c4886e9f131acc31b4f878cc22602393c7270e771d7439d4f8580fe020c12c82d89f07207c414851a9f0308bc1d74ea58cda186a5fcc7610ded17f604280831d4913f630d86230bfa093c34184fd058d2fd67c08bf908b62fd27c0c45f08c232a27bfc4af1c81) (ReplayFast.packedGroup 6 0x44d446d8943023e255449f85a709b63d767ae8736a3271d8418c86f6a32320847e9518f86c2462c486518d8b0237ba8c5c72f18f5462618383ac92e325c403380650e7625d41b08365121a22ec1928de706a637dc63d893f072a1cbc82a896a9fbf3f7c310518787ca0c6a8c2c3cf095210e28c1c3e5101d4606284893f12a2150c4ba4fa985fe09247da48678c9e44520b9c17310cd3e563b18f949b7708446dd4e6f81ba39ba0e8c5ab03a13d160858fa88aff1cac2bf44fd8d3e13f2713c05d1c4d11be2d4846e8fab1d8c3ea4eed83de3bb26f0c05d1e89219e0f6914080db05e40368dc510ce003c0018de096db01e45b6517f808e37b22afc5e50abe1d528bec3170622035a1cec65f07393cce17c8f329cc3398437a4b17a2fa2d643508b16a2fb1a6c34e8b189137226c621517b85b60b6418882b8a2f30d941b089b8a2ef451c18f517580fe021423d517382d60d628b8d119209145be0b28358a2db1c24385811ca2d703b404f51698c0a0f7430d51678e6214ea8b2c70f0e0e0d5a894c5b12251403638e900c8c9b193438951638c0e095430e424b84960ae28b0c1e703c604346dc515f80a60542894cea9225200c28aec607145d456e01881b90709438639890e09c831704720511d84ba44728acc25f22af08ec6fb515183ce078c0989150a2ab0a7416341d18b8e07428a9c6b70d2945460408030870f02040418386a29f453c59485a115fd453e2cf85a5161d450e0429142a29b44643d6514b893217528a4c59f0bd51eb627287ac9d573aac2cb514785e60be434a50ed85e60ac2630c20702dd0cae301861d0656015430d4c2f807a318215bc23d056d08fe387823f21d90626617818902ea2e028a2c29d1b453bee0158efaa2870f040184a71871e0e245385141820a057289fc2fd057144f638e8f08854319fc150513b8e220d0289cc35906aa08340b751378e1a1882874d12d209243a281ac71920694036392900ca26b05a46fb8d6d22670c0413750cba1961662898c3050d9944be28b8b6ca25b0c943d6512b889611d21adc35b06a544a62d884ed037644a48698598a25316c4881859508ae06ec6e05127836e165288ecdab06524472892c72f22321c4a41fc83f0d05448e1ac9121822e1c4a88fd11906a944760988340a0931cc4824432b8c061a5c72e861c86530ca41958030a2330cbc88c511b82ca069a88cc3310061445e5c2851717854456181826ea227076c0ee81aea22305941a9510f8e6213a419887128a0316ec270803102661402886c16906a5442e29a873122131c441aa4f0b8e323c2a883c1b70b31393e727829705260a045d05105821e044438951038b62164a880c66312d51f2e11b87ca873b1a84784439b87360e7287fc5b71dfd2a1e2a689dc8a8f2cd44fd8547168926ae54385450aa626aa543ca870a9a26a287eca8f1526151c4d9500d8e462cfa7b8c71d10fe227c7b887369bf31aac6fc8c428d0f15f43434e7b8ec608a42db8e7a9b6319e46d8475b8e4a146c3a8473da01a1b8a2bfc75b0afe1cf27bcc75b1ef13dce44f87529d33131474c4e4982763dca306c60b0c19146e724851aa1f715242a78a869bef1cc46fb50f98aa615144f050f7905a146a87ac1730a3543ce33c88608acb15943aa50f18cba1c9a54cc6b31531141e1ff83cc87bf0f7c28344c9897e1322414c829111943be1e78f1083c307840f1804b02a143b630d805504bd43ae06185d4a1d3139c6d54e03887e380a873c4e708020f32842c843113e4212872c30b0dc5438e6f58c42a1c3139c38950df844a06a2842c7250b82421286ec5c1165521ce4248872a1b7169458650d987c211d286bc5a10b3e2aba0dec1bd10214356425889f0ea1434e24f8456a1a322144298636a0cf180483350cf8c02187a833c40920cd42f685e86a50d3a2a2a85ecafb0d3e29ea83dd07b217a299a499c60112653346668869d0d3e29f2668cb0b0d4a2a52546ccd10d361a7c54650cd86160b1a224c44908e9432e24f85d4a193018c03281aca18f019403181aaa18b17fc3548682a187430c4de854d1589430e2aa85491375430618383aaa17f0bcc078831ea17b1a94559438587060e140418332866b0204041838486670ccc19a8030a177181c12650b985e60aca7bfc5a11efd42de3558b72a01713742dd900aa16b13748054a8195021a7434f869b15053c5e78b8750953b2a7434f869b15412a7e54f869d0d3e2a1254fca9f0d4a2c5a859c5c10a923c5c5b945078b7604ec2bb8506a12b04ec84a50b18732403a857c6ad0cbe1b82856c3e5213d42ae2e085491b3d42a6120825ea10f0cb48434b158ce21c9a54ecb590d462a7a540ca81162a1a9454e4863911a1c8c35685c110c52a0635086a31501429e2a08502a14b0e3c50450a385ea1bda850c38f1419421e8438380a13f1804334861aa13b2b542d18a1ca137426c51b85a114a1426e2d485a3161d217642e88510c6d426684c8ab10b52285284cc5a10b46284284bc5ad09be015402885049e7b1acc3408e131e79374e6e98c42a12b08940f350858ea242142f248758d661c8c3a84339867221d2849c4a10de942462e087509cb7396c37e4e619cc21bf2622c72f06b115b62b68c44a11f139429a508d8b221c4a7abc7171ead422638b90891125422e46f8399210d414e829833ca113)) (q (ReplayFast.packedGroup 6 0x19fc5d7421b838e086a8ccc7ff07f13c7e04180811e3d465e2e08969232b13942cd518f805a13ac77c8b6f96de164a8c3ca430b3e29421c2c031037e0e1281dc3f12075461616c917181e202728b5c3930b46212a8abc5e103e208728aacdcb0765454e4f784af13a944261af89de8a7f106c29f5101880a14ea87ec10502bd434611485f48087010c0d750b7927e259a81fc4a70ca540b6591855513b527ae2a7855313d540965218125143927b62a7855313d9406668d86f4a023134c37e50038d7e1bda1e8c03f07a13fee397835c88c71aa42318f909fd70e2c8aa4fd98096028a799d1710061346e2538f32970f346c5c38b9c9a37346c13d82751a0d346e68082871a3533160f981f71989351624184871a893f5e26e873102d214ea3aac5ad0e99146e392851b0ea90c262dd83088087010c8b54f2b809a3caa7e8c4a71bc53f2630491529edb043408885949d9b16ec2824bff839a07145ff4e978e124422749c07b00f233520b9c51102e53a3e17f82b89d1b3a34149828d050233ea746ce8d04e60a1468d4e8d9a0e09e46804c418e2e169c4254c35986a2f7261dcbed1876071c6234c35986a071c6204e49839a072c6694e3d808e42a26f3c0371ccd378e18286c89aff05ec0c5818f17013486104837f0c953186320826e983b0e54812456f8ade400a5b7c20b03812a0e0c28a8286c70d8c50b4a83842630a45b74a7f86960eaa4d6c487092230724d4c1ed135126ae0f6817b13533a1c0ad48f1937a17044dd489981d23a5a436c11318c1214624e83c70815213e1928051068120ee7fa8f510c411abe2268ef88b871abc2e18750906b05a40d6466b906a2a14335836114b920de24084b8906b19747df47e9865200c409683408cd719743f48a850e56094c5418edd0cd6198453f47e98cc6199453f8a8320e219ae397865d11e223cc3358a8304a62a1484f82571f1e37c409687e88cd70c9447888f30cca2a1412b866b126637c40888f8e8fd30d944d3476d89b6151481f84f28e0b0c948ab91348c6f051c6f845d98bb226b42a789a88c6b2a3c54b8551136517662aa85531511142e4d590fc88c7116c37043bd873e0eb21b8cd5b1a86307c6ed82bf1a550c2627084fe853f08841d083aa84c708941d542398bfe1aac38e87150eda348423190b703fa08e4371886b10da216c4288f910d0618d431b82e90a1a098c14f829d072e0c243f4429f85d207f41b8884b06d60a7a1b8c50d091617642e2883706131ffc47242398e3a1aac2ff876d08c642dc0fe8d210e2a0c2c18482790c6e213c428885b10da3e4434190af0916177411c87050a160ef42e2883510761fb4404839708820dac22e884a84730dc411c829f91320a7a690c5ff0d561c746fc873704f2434239ec6ab0e3a0ebc1ca846311461dbc39e4d1d80aa450a642c843113e179436a875098b703ac746404188b601025e0c48f1d752dde24185111d7525c607c806304223a4a488c08305f6035a472c48907760fda3f2c1fb1d1d0f461db84ef07a1196634790188b03180c34a44fb8b5a3fea0d3c77b1ccd062627d81a70312150402c88bb06c2196448685808cb3019c03289288b03170403480671136197432c8663122113ee0d383611211069e0d38967031213ec2c088b889f73f5c0d3c1a70e760d7c48e41a78312033c06585d500b222ec03380651fd61f9408f873b06a60d641ca871108d625440d384fb0b291f967f581890a8222ec033806500c6069410987e51a3a089447285a30bce21046ce89291c891f962c08189819e032c2ea805911760194031897103561f945bb8feb0a9606225bbcde312cd1f96032806303561f9445c855503111f9603280630356019c2a481890fca3f447e44971804200548c3815102a60194031897093131a3c22b41a781960194031802112fa0e640d3497d80ce01941a949058b4240420d3c1c1044a04ec2bb81a68a2b16ec72440598a2a0d8402c48ab89b6146228ac8bb0e62242406780cb0baa17045e088bb0e6224242e080cf0196175402c854900ce019403188ab1a422eac64285151252226a28ac9090a2a152432e890502fe22ba482c9090b8215dc4c48904915722ac3978910915718c4816405980b21cec48e437781c23b3202cc8bb06ee1cec3988d1d019e032c2ea89510b3e259c8c0806900ce01646908d7f1156227c6f388211eda2322455c71b0ea218c4397897c80b322ec1bb873b0e62347406780cb0baa259c4a884db230222ac38d806500c6016401080150b0605c44c484271bce1d543a88b77108620842b8811f024e239411281a496ef0bc42cf85e50bce121c07481ef0172201c3df87750432070c093815316ee399462d4de78b3e0194031889f114a20847ec49898b3e01a40318989113e2294410884909e246142f249898e36019c032875512530e541a947e58b8222e21bbc7310e321c2445d80cf0196019c03285d51bce1cec4b38353072a0e647228929113e0c8c1c487e506ee06c44c4893b0b7216524c4c71b0e0e168471e86a113123f2e1f28f109bcf1cac68ec5c112cd2f06034806700c62f0413f8d1c92eb054c0d54971844a06b24b5c55d1f9525562df889a928715dc8c3490d80ce019446dc70f0e0e0d6245dc8bb12ea0ab44b848bb8046463c4b591010e3e0d841b2890d11760c946f98de70682) (ReplayFast.packedGroup 6 0x337c65d8cf30d8a308a1c3c5a70b522be2190c40d0c35094e3948903071623b2014c3e10c45007e190801f0052077e0a08df08053077c7b380290cd6007c0ef832104a619743b08df30af20e1c1d6839517661c54425889f0e3a1d4c35386f6870f007c1908df30af2077c5d98edd049e37c408f80290cd6094c1838855119a20ac47a83870f6623da466cdf31e3e24841c387b3124521562fe8df3129a0e1c3d989609057094c38a914483bf00a400f8f850bfa2a0419082531be23b746f9811f070e077c2bc87b30cca253a3d9c71509b615143d885a70b4a234a2bccf1f11de23441c588cc870f0c9427289330e09077e129866512c900a619085af06da08bc3b181de803f01fc01280170102007c0148f6b1ec2054a0efce9906410746603890680530c84112801f004a005c7b58152803f094c38a80850102077c1098f6b180a007c6008f670cd62ec45d9882b0af213942cd85bf03a20e1c483890f0a9e00a21c3c085010213942cd85bf0ec219ac7b582530e2a19743d983870a9e23d48b58de9113e12a48418b728f6719ac7b582530e2a251449887b311f10e1e7b5838683a33dac0e8838711b920ae4158391173d20ae467839311d915e612982131ed63014600801f1ece2ec45d985190af219ac4158855121520ae7b58bb311b220ac42a894090571c54093882b1ef624ba46ccf6b11b221562e083869057049c79385710f6623da2bcc90f128a255c49888dd11f2136c09385790a410e1e38a80299efa16842cf892c803f301419082530bfa0e1c48d822f1272260c34e8f6b129e1694109871512e6153c00f896509b60894471839120d1007e49c89830d3a3dac4a785a5003e02140148017004e020427291290b36238c2df83911ef90e1e60285fd1ed60324063801f010a00a400b8027010219747b28c01070e3aa427291290b3a1b242cd85bf20ce094c32f8915129625bc470854f0e3a32141c88c40870f30046028f6504a6197c7b582130e2a14641c38915129625744b7893509b6167c25785eb12f631a44224387980230147b283868a3314642a2854f12ad14664a0854912890e1e30085fd1ed6094c06480c7018a0214040865d0d920db42ea859d0b62166c30d84d90e121c441e78653070e0fcc42a87350e2a212c4158f571282251439085c10a312156605839110a9302e467838911a130162d78321045e0db2600c22f06411ece3d9852097633d6c190483f895e17aa290c38f0112049c0eb41df80fe02040ef82531ed614845d985fd107e233c48c8c01176219f433f8c04980f15144854c058e2a1c747b388ed07260a744258903113e414419a48d584be41c20e8cf6b11aa02042a2854f11b2074446e487589b6151427945219ed601fc04081df0192031c2fe88751236260c471894f18022ec409385209053049c61f45218cfe1b2461f43218a420c8403f8081180a20a40ef4c05864220fc4148c05119e30047b388ed233a240c14e85fd1231301619088291be123be78f8393071a3e144774c03980a30ea5d9cbb30b4e16a42d1892d099625125d9c8d50b4a167c46984cb11b92ec6042807f0102302c5d88ccf039a300a5d8c08500fe02046058c38973f0e3c46648c787ca3d04380487787ca42d243ac66504a521561298665123520fe1b082528e530e241c788ee8cd724dc47e866a8a43094c3328365118d0c8606280bb06420dec118432184522152129c0c50176094c1bd872912ee0c84290883f046221562d8836c907f232c7b589530aa201fc040882903be20fc10a88e690533dac00f807f0052009400b8027029a20a40a8483f80fe02040ef8c470246239a290cf6b010a02042c1851d0a42166a414c5b122a10c867b585fd0e520dec4bb808501020c842df919686431ca44c2825306f60db42d7893d0d3a16c4473897712a61c5c19084db12d210244c08875113e45ac8d1890086db0324062808501023aaa190c97712a6167c38b83f30192031449e869d1052175420489810e4617fc3598875113e216c43b884b0d060c841b68387125520a62cf8717010a02042cd8f750e221394473838712d224ac2a18725071a20a428c472984a60324014865d21e21ca420547e180fe020c16c47cf85d2389a34cc08501061a6227ecfeb053a20fc3e744f98d3617f44c244f585060a541478cfa84a70a5c06480c70106009c32e85fd09ea094c13784f9233a0ab44c2898112563a343f08f8512020a7436684fc8fc3005c0138f6704bd13e627a84f88fa30f848ba44fd89fa18a43138d0a89fb34b43158d0e84a713d432e84f909fa1cac12944fd860e13d427e84f88ddf072c60344fd89ea26042fe8985004e031c13780c90106020432e88110ec23d9c495890107160a745cf8e610d66109427e44f98cba3efc7c344f58cba40045d9865d20021f8418385fd002e009c040909f20e21bbc1e7824f1ece097c7df8811064a2614480892b06821a7c7f5811f0fa21d3449988230b3a13e426c84f512a51f863f08bb320e23d9c2fe80170106009c12f82ad1e3e26144958901053a0a4c5d847e18176005c70f81710c4a009c5d986cf20e2199c42a87e11ece097c19b8366976717f406480c70d912e7e5d9862b173d468e32e8f6710c23e1e7c3898ca34301fc04182d6a33f17542d58598a33b020c46f519b81be117c25c4baf973e)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c5f84c078cf60ae2602c085003e2fa45f8843117d6300620f843517cd2ece312862b0d961bb45f84bb180c603dc06b437780f202b40008bd7072e0ddc5cfc36903860702019c0d9017a379c733827f17b600cc5ee823b228501ae03580fb035e05c407f8beb01b22e7c2078be71c5e0a5c4028bf10efa379c30c8bda973f03fc5f580d917ca39943ba87f11d592e460f782e3100d26b61a58be306060d241a885ed02ca059c0328171010a128406b80d9135a2fb40cd8bd90fd62f7c121868f17223ed4323908c8fd707bc03d82e90172386c3f581c31d660e5c5eb836903812e463478fae970f01ec174878c935b01ac2a081af01f625ee1488be08bdb059c032847f12c22da42f689ad170e2f9c244849112f62fa45f98bdd010a0c0c06b4b8780ca05a44b085ed035e24545f58b69082e2dee14b8bf0922b120c2408485090e2f9c5f48bef17e602144288d1b122a2f822f6c96116d205a42f68beb090612042438be717d22fcc428864f16e709fc5ee45ed88fe05a40b3841517ce123c2f68bee92c306744b04a8385062fc24b9c2e105ce2f847408bde8bdb17b42ea4961833225844b98bea92c305a403284830902121c5f38be917e602141e3885112c21cbc327806f223d26b60b489ad00e206ba4d6cdc301f6120c240848717c22f9c5f48bf3122a21424b9c97301f206ba4b9c973035d25ee23f848909222fa45f9808501ae0be413d8be092e7059c032847f08322f9c244849117d22fcc04280d712e30c0c17c8bdd12df09e45f04961810a12142438bef17e601c4764494985220a5c5f08ff517e10f0e1e18948886b10d44b08be0903319ec223443581d20eec240806301ee10ac712843517de25bc40c81ef03da07ac5f18bd517ae06740408bed1d923af45f988170ffe0fe4318834b17b920664b78171085638940d180e90902178c75e88190f7e08724b7c43517de10ac7128be501ee03a424084331c3e2fb400c8ebd102e1ffc4728b770a122f54107816e886b10ac71280e90902178425b88170ffe10d4472496192c207bc0f68be317aa0d2c2c2496192ca018403e848101d2201c409843301d212045f689611d79259616e82df05c20b945ef8bdd17e6090c6304961885638924a2c3f90c562fc2498c23b17b624961468bf09243121c5f9491397b60a261448be0922303dc5f0841f05122fc2418c48f12422fba333c52b0b0b09e45ee452b88b62fcc18186411e9a12e61428bda88b720c4353852b17aa16145f084b902e209e45ee849101ea10ac5f28ebb10021ffc6e2881700c6057c0b0896d03d207e40fd808117c62fbc180897101ae2fac24f845b18b516162158be5092220c42198bed1d7620046e283a317c6060c0fc8160897303d470f80f508562f94418849100c600740238bdb04e22f742198bed08623aec5f587fd0ffe1b640758e35102e12e425d845908c217745f78205093e434c488867b124a2f7a295c92317e60664333858517c2372c5ed873107462f8c1398bdd06923fd4389852b10af1d3c5f7458597e6124441880f5033210ac5f283b707ee1ffc40b84a9040224c436c80eb18b62fb425d84610bae17741188bef0b1e16140f248318a1220c45ea86678402199a418c5110345199e07a81991daa05ba21ac50d034710cc5f6407380e62fb40d1829317c2372c1fac28d17b501ce03983f30a821974254843480e7007c07a806309060184024866700160eec5f4885700e61284489862b07ea2f741818ea101ae2f540f4820504062fbc5f185dd1b5a2f8441887a10e6a060c41985589227120c48948578092120c5f9862710ae244e1fd85111c422f5242bc667001e03d44008dc51c3e38840b88bd5100714440af4667928a2fcc31389130daa200c42b87350ccd251607a848300e60fe41fb862b0a1214442868bdd17aa2fbc18182010332129c7ce4073803e03d4031848310021ffc6e2881700e620c45f08945129920c607a806305f2346c06b8ea117de07fc5ea896d0fc901ce400883101ea129c5f7850d0bba1cd4039855892af0e8c5f1494d81d61b7c25d49458bba2fbc102893581ae0c0c13e8bdc92630a4c497c43317e124b634786cc8b230e8c5ec859103da05ec4b6815a924710c45f549218912120c5f48beb010a25c248dcbd9020207bc7648be2922b193c31f8bdd121f09f45f8490785222da2481cf5317bd23e61438bda91ef1ee40748dcb02e206745f685e304391f1e3e388f585022fc23e3c42b17ca107c2188be7135a18c41db87c7110518f65f7858f17ad14b631e8ccc8a4b0cfc6f8805102991476292851d0e2514a6294852d1bf906460c88b9102fe31f20c8c19116f518d60708e3e8bb3176431a48ef8a661c4a476d1191ad9238e398853891c316c4893446188b6317c2308bea88b7119422d8be88f0f05e40b0408b81be117c24087870115237625288670c9e00bc20548d983da14440b048d189063ffa3e7c07b0f9d21562438854919f116c41b867f119b2054404844280a7014c0a9483788b620da42ac0e5097639ac73347878f0e12e2415cf531ea20b623d9c95b1bc2003c1fb47298e52340414b8b948e530a2c1468bac89eb3b6c37b428f86da035a13bcb8704ee13d43948b8704ee13d45cb4277970e0a24147827717411ca613e8b948d8b451c35d86f68cd730a45418fc28af3) (ReplayFast.packedGroup 6 0x7a473287750f2e201c03c800717ae056c1038bd4911f07fc5f3892517ba106c541420380f601f45ef892d17d107fe47a8beb124a2f7402f81e901a6034424181ff17aa0834103820f04022f8c5eb8bef17b20bb403c80e90f1a1ffc4478b69187e1b3c101850d17da24bc5f98b6d0c4a1b2a5b6c3f905060edc5f8842717c924be47a8beb111e2da44928bdd00be07fc5ea820117b203a4241820717ae01e40f4820d17c60bb43c687790ffe3d043188e67000a0fe2101c92517ba07fc5ea820d17c60bb40f4820717ae01e447a8beb04022f64074820f17de017c61f86cf09061e343ff80d301a2080a447c8f517d6120c0ff8bd5040e2f5c03c81e9124a2f7402f820117b203a41068be305da1e343ff820f17de034c0688c3f0d9e19645f6850d04070fec79d86250d962fca0ffc8f517d6120c4928bdd00be07a47438bed03fe2f6407482030a2e2fbc108820b17c62f5c4b682ed00f21e3471387ff02f22da432cc43308522fc47398be4840723d45f581ff17b203a4241820317c608245eb865902f62db232cc88f11ea2fac0ff8bd904062f8c1088bef0bc2120c074806d16d23a1c5f6892517ba034c17782e717e62f7c21483fb17ca1ffc40b84b7097611843678658911f080c5f1820917ae01e41088bef11ea2fac0ff8bd9090603a44928bdd02f60994897420391ea2fac0ff8bd9090603a40368b691d0e2fb44928bdd05da3184315892e83ff23d45f58483124a2f7433381ff040a080c5b48bd717de2f8c0728517111d3a1e47a8beb090624945ee85111d0e2f6433381ff04062da45eb8be301ca223a743c8f517d607a407485e302fa3a1c46c48f5924a2f747f588f491b305f446c4feb9f8610c45b44fdb882e2f9a7e1c92516e5092612482b881c7039c0718fc197b201cc5b44f878c8609ba793c17f16d13aae0bd8bd8924b24945ea820d041e2f8c5f78f271d563e1c6964f27924a2f541008bd9017e05c47938b691c3e011c5ed818f051a24bc5f64f279e4e24964928b6902fe3aaa76ac7a1100a0fea492c9250c4a01cc5ec8fc10c82190c5f98be71daa05f40d14ed588562f940398bd9124612441db80e91daa0fe45f18801041208446e2896d0fca2fba7e0c26b02ae3b465f8842f1999249605f80d11e9a09bc5ed801b1c3e05c476889249f5f12445f94ed180e62f64219842b083e10c45f68be517ce2fac46c8dc716ed3aae0688b691d563d3471f4eab9d7a2fc43208bf31da22f54106820f1d553b4675e8bf10c822fcc3218be709223ebc5f782051da22f627d7cbe70a2e18940f48fae9f6b371c0b04faf82c21e844028eda9f0f059c05f80d11c3e006c023826f17b619044924f7b8402063c5ec4f6197da06040c6820117b13d060c58bd9040205fc5ea4f2797aa08040c58bd89db7145c1fd4ed196d23b4471f4ed583d20bc42488ed50a2e2fbc1058bd712da01e47134ed59bc223ec03d800b17be0ff43128f529da33af45f88b6901c203447d88f4d17ce18943208bf309223bac30c8be49d7b0a5c5b44eab90ae2f8a754cf5107553a36166831e9cdb12942054243848639b42174e81893e2fba680c1f9170d10be5ea807317b2317c07b82f517e2007c033826f0c4a1cbc6808e1f02e206a4813842f083a2f945f58be7076e120c1fc88011b8a388c0b0815b17ae145c0818bef0062082c305903f176139de07488d911a220743d04d019a022fc2736cbf1003e24c468082f504de0d4407f80670832387c0b38165176200c424d860b0ca5316e491842b17ca0d441a48ff50e2601cc5ec834b17c6317c0748e6d00e62f64074835106923fd4389811706962f8c07b82f51ea609bc5ef801b083e316c70f8be702e2059c03087ea9cdb1894321864117ce2fcc0308483076e0bc41fc87ff0f1a01e43a78bd70b1a2fba735cf511c7f0a2c5ed4de981f63a826d6c0e50316455a418c41f17e116461db80e90906018440b881d0ffe0fe43128f5317be01ec1758c5f0f2514ae5f885e11299116e7fa834d068a1c4c2158be5076e0c04418807317b210d45f483f9100237142c843f587760fe2039c3f517ce199c22d8bf1051a0a4c5ed8be11ea201cc5f58425101d0fd61fa86670a56116c5f8801f00c60a341498bdb17c2011c7a8865106ae100c88c43f588b62fc40cc8e2d07e934b63a78bf29a1f1d3c5f14ccf883a2f9a333cbdd11ea116e07a841f17ce116c6678bf30cce2f8476884331a1e018c1a982010332388400b80191a36442c0b74d0f8c8220aa685c42b17c9333e1d1866717c114ae6678bf1083e2f9c29583a317c1340602383f4999f0e8c666c29317c1060e288818302c131f620e8bec98d30dcc0da4c6183f20174004878d1b4e1f0c00682668013001c0048fc08f131b643c44c5f83da07bc5ea834b17c5147608a9120848b03dc5b480ff17d6030413f8bdd048a316c137424581ee2da413f8bdd018214745f3824504dd147607d8bd901ee2da40bc81ed00f6016c07f8beb01b2030c05f806d0a2e379c2848bef0eea1df43bc8807103a2e1c1758be317e63a143678e770ba9091606c80f716d203fc5f580fb17b209fc5ee8245048e00bc0bc80c3081614745f68de70bc61dec3df8fda98b71204241848517d22f9c5f7852910a130fe2428e6c98772fac07c841716d230e614a8bf098530844347919e9817)) (q (ReplayFast.packedGroup 6 0xcc4176431385c22fa400782eb17be1a440028331069a0bbe276871285db412473642e1800a10fc01582e110ce2fca170c00f05671a9c234400f800a003c5f982eb17be4084178839917c502b61598162801f040c05684a5094e12845f38bef17d2003c5ea85170fca0ace6e388e4801f0014089811706a20d2c5f18fa9001d08ce198811306960e0a056c00505ba0094015800d015a0ae45ef82df17c22ec45b4826f016319045bd40ad804a0b740108005005a0064015833309da09bc009c6470c99001616e8021004a00ac0068bdd05de0b841738bf317c22f7c009800505660c4c364400597ba0b9c5ef82ed17c602b41bf802d004a008400c833300260bbc5f9802b0d1a00145f780b109d2412c298811c816313b4614400597ba0b9c5ef82ef17e61a3c5f4867b05da2f8c056837f17ae0da41708be1001a009416e801317622da40108ef517b218e45f580b702063d1c3d387ab0ef2202c2238445000a0eec7128be7081e15645f640ad97ba0b845f0800d004a0b7400982ed17c6008406b82e717be00ac18b8dda802700845ee863917d60b9c5ef82e117c20bb45f182ef17e602a416e81030056129c5f7801307460ae41988bd90d1a1784891834f13562f52009c2ef17e612845f484a517ce0eec2538bef004218e45f582e717be0b845f082ed17c602dc05880ad020600b400c802506d20ccc1bf8bd71e8e1e9c3d587ff1016111c756867b17ca373c5ed8233002600dc5b4842b128918e61778bf3001a126c4b945c589421a2c79f459197ca104461c4461890e12a45f48461106619fc1dc88cc85d3121c248848d17d62f9c5f4808510e1003e1748bde800707e402e80e502f2000c2c887750ef21fec3cb878702b61424003800f048a2fcc46e8be7090621945c38625120516460728e66800707e402e80e500020014001803702b62f6c3d0879b1ea22014312886517ce193c5f98245890e0bc43c6405797ce015c3188bdd0b221ab444a40578bc207c45f383b709060fe440087ff1072205c44a86d517e210cc5f6850d0b8900e65f28be7076e120c030808501ca003424f803917e618e45ec805700c603dc5d88e791cfe0bdc5ee8bdf17c618c40f79199170d015e042849f00722fcc31c8bd917ce2f940068b690c7e18943188bdd1ea20bd473c8bdb00ae3d4c1378bdf005609142c583cb17a918fe24180e503163baa31cc00d00e603ec31c8b688073127c5f38be50952003417c8bb116d210e421b803917b203ec31cce7916e500e6376800d093e0be45d88b690906039401c86251dd605c40bc8bd500ca397c00c802d022e18e4892403980720edc241806101ca1b1c7428bdf17c601ec0f782e90f1a1e2c3bc8e6502e205e45ea8e6b1cbe2f740818764897b1fbc4028be50bc6039425e8be700c2120c46883b71d761b3c36c83f90a1a2fcc3128bef0d8e3a145ef8be300f607bc5c887b91d3512f62f184bd17de12140f88895129a1b645f88bf30c7e214428485c4897b2f942f184bd083e1df45b48bf30072063436c8854897b178c0728bf10dbe253425e848708b22fcc7d0861a8efb178c10980e5095201a4183841f08222da45f2818d1cca1dec3be87bf103a20cc042891b043920ce07284a917d2118424084b69063129400682f91762007c418466785f238c22acc0e1031a399a2abc49100c20bac03d855703fa110c5f1455780f60bac248855700c203943c88e171cd6220c5ee455780c203943c98805100e1dd4006862510ca3b6c1fd800517aa1424733817102de0cc408b8932888703941d18bd903e2383c6d641ff85ea0c7c24f81ff17d238bc3fe88090542222c5ef42a1859a38fa103c2eb054107fe31281ff16d2081c7358bdc840f080c0ffc00d00e62f64602843517d2127c73c8bb117ba0be43188bf283d337841fb41c9801a0b741728bb117c1010670b8fa6801b23d45f580e503fe2f9c4928bdd001a12145f7820f041608145ea8bd717b201045b48179113a0a0c6e28bf10ef6199a0aece6517c901060ff8be718fa23d45f5800d090a2fbc1078bd5040a2f64105896d01ca178c0be89a8801b23d45f580e5124a2f740f4804108862f647e18b69040e00345f1820d041208445ea8bd712da2fbc2f0817b111e2fb42878e5112b605740e482ef0f4220744198895096e15642ab86a118821c747b9488f9f862da40ff8cce801b23d45f580e500823f0c5b4820708862f640ff8be7124a2f7402f81e905da02e43df800d17aa083c5f785e1043a10747bd8bec801b24945ee805f11ea2fac072820703d20bb43c687c303fe2f9c133800d083a389c409c17d17d9081e47a8beb01ca07fc5f3892517ba01e40568bd7040e08241058bd517c62fbc630850f18f9199e732841117c9110e4928bdd0cce080e13f8b6881cb03940748fc0808318940ff8be711ea2fac4928bdd01a603444478b6900e62f6420f8413083a2fc45f28bed0c52178c5f9820303fe2f9c4928bdd00be07a402088510a12110c05c88390ba617145f7444383fe2f9c1e3892517ba0bb41738be317be08241088dd8808323d45f5892517ba017c0f480d117d211841dc84b7102e205440987f71012201c020844305ce0b845ed867b17be2f8411e82cd0565223e447892504ca2f72447c1ff17ce24945ee888f125a2f942088a82925b3d844928bdd00be) (ReplayFast.packedGroup 6 0x103c20d8be517e21b5441b40ab801e02d46e2877b02ba2da40558bdd01722f8408a8181083630e208ac0e31cca164205cc02b001a045417a82e9022d02ae0ae8b69016a37143bd827b01722f84055811482bb02d43d0881d00e61064209841d17b22fac5f28bed0bc620cc25e8be1022a20c449040b9801e0a0c5f8841b082206040ae40b5801e2f541518be3034e02d40f6811517b22f840398b6901720c040da41a7801e2f54081815b034e3c9a151c00f17aa040c01081f91f4a056c28481a716d206040bc841508362f645f58bf1122a04540fbc29517c1069e039841d10262f6208ac00f17aa01740028103005a069c17c82f505ee0bcc5f98bdd17c62f7c0fc807b022a1e340728beb082a105c5f886291f4e385c20c879f16d2060477241f58f3a3e9a0d3c00f17aa00140818021004a003406b8bb101b203ec5b48bd902f207b40ad8e271b8a00040d341b5801e2f5401581fb03e62fbc5eb858d02320b84137411797e6193c13741158f361f0c0b18e751f4d003e007811512e22fca08ac00f03ea2f8417982f517be2f7408b87c1022a18947d34115822e1f0400781f517c20bd45ee82f317be04544418be6822b003c0fa8be102260bdc5f1811501aa00b42058dcd10ad045e0898bd7001e07d45f082f717c60bcc5ef8373022e040c3d281b483eb241c007827917ba0c0403990c0822f003c06a811317ae008401281eb03ea2f645f180731dea0c045b48be1017309ec5ee400f804a0034007831317ba09e45f08bb10405003e1898bdd00be044c5eb8079000a040c5ae847f022e003c5ef82a317ce13345f984a709422fbc5f481f7077602e43c687930f521ffc4058f470366122c472844708820dbc1ba862f0c661112266cbdf0f8e080a151c31317ba045c0078bdf08fe017c0898bd700f20014251849d094a2fbc5f48bf303ee1e4c40582a311211116289867d1d05045e089811701ca2fac24c84950b35110e1d18bd8801f0c4c5ee811317ae003c0f5801197b201cc101400f88fe00445f1831317ba017c0898bd700f2001405c87910f1a1e4c3d4883d0ffe202c0078bf3088a127424f849517ce2fbc5f5863109160edc5f2827917c2133433d86b517e210ac2218b68899b040c01582b906d206d2245c47f07f111160898bd700f2001423f831317ba017c05c87a90f26202c0078bf30f1a1ffc081802b17d2111415c83691e8e122a222cbe908fe01e4002805f0f26202c33d844489172fbc2518be70c620fd2222c47f088e0a8e1dd83b917ce2f94209841115062da2007c47f020600ac25284a709422f9c5f78be91e8e0eec007401186262f7402f811317ae01e408a8005020600ac1ca81f500220ff422287a9091611fc25284a709421e4c5f38bef17d2202c7a383bb06e60a8c223448b80220c4c5ee8117022a0094245852d17e209f6006827d05062f845d88b6889170094010800d01ae11143d4801107fa044c5eb81f5072a0c4c5ee8117022a040c016802b091614c45f484cd066631a45ef4531805a0044298863917ce0ff40898bd700f200140fa831317ba017c08a8117004a008400680d709161e4c40583bb10321b32298c01107fa044c5eb8079000a07d41898bdd00be00b408a8117004a008400680d709161e4c40584450f520e54081802b17de14c45f48f4706e62f7c199868d0cf61c4c22383bb17ce14cc736453197ae133426ac4570b5e1652266c05f0cf61a3c3e58bde891713345f7848f09162f9c5f48e6d0b8a23ba266c00d0c722f9c2418beb099a12245f444cd8d96133426a8fa10e2614c42ea46398a5e39b2222c01107fa044c5eb81f506262f7402f8079022e04540028021004a003405c847f01ae11145f78639090612045f38be90a5e191442846398022044c5eb81f500f200141898bdd00be0ff405c80250042003423f80d7088a2fbc5f58e9501f2124e5f0827b16d11116242848f17d62f9c07f8c3b17c10ff60108025001a036407280d709362faa008c021004a00345f9801101b2039406b8beb0932215a151c67b06662f7a008cbf302262f5c0fa831317ba017c03c8005054611143c8878d1c2e1ffc24985090c722f9c31883fd0022099a31cc52f10ad124e42b831317ba017c0898bd700f200140fa84450f1a1ffc3c88e17005a3b645f3863108b73adc1334445822a044c2498491091a2fbc5f38be91b9a2142151c72f17e6044c5eb81f5072a0c4c5ee805f00f2045c08a8005020600ac389860906662f7c11b837308b60a8c33f8be90c72111405c4639805a0084012800d08fe121c22b84c917d5116e08187cd088b1ea40da433387060ae2189c11317ae01e408b8115000a0d440b2834b0e262f8c0fa831317ce018405980130c122fcc119902109222f7c19987910fda3aca199c01901b2387c4a48b6886270d2c5f18115022e0d44389816b005a1924736840b17e6128c42b42e18c921944389400f888e0da46034005801e2fcc002833105c20bb6276801285c3001416e80b3805609ba007c00f000a0b7401586a701663bbc13740b3801e0bac5ef869105ca2f841788be30d4e0b845f38005016e02cc05482dd020600ac1a5834d17aa09bc312865305da2da4218845b17d50bb60bf8eeb02b62f946e286190ef6379c5ed42e1801e00141708be905da2fcc178831317c50bb6016864f0d16))) (q (q (ReplayFast.packedGroup 6 0x205c3ff83f907f60eec2868e8117d1057602f8be70d4e045c32b8bf1003e00341498be101ee39e436a80e500e62f6408a80570ffe2fbc40b849f023b20dc5f4405f80be101c02f811717e2125c5f586d500e62f642518bef0bc204745a4841d0be5047602f8117092e1a9c83f405f822e2fc4666811717e2007c0e4807317b2018c00680f71cfe2ec473c8bdf05ee2f7403d823717c6017c0f7841917d6099c07287c30489045e08e815d17c2259408b8bd508622fac0398bd901ca068c08cc48303da05f4288811900161eca08cc17d023105760398bd9180a06040ae8bf2830310c45f5807317b20034418816317ce10d45f4415d88562f942188beb00e62f6420f8be700ae10d45f7803917d1045e491815d022e2f8421581a703022fbc2978038834f01cc5ec8c0117d1060608b8be100e62f64602800d02c62fcc20f842b17ca01cc02b8bd882c7128417c8bb082bb01cc5ec8005001a05bc4b0819d17da107c2188be717d610d45f48159022e2f842158c5b17ca2f741db815d17de14341fb82730ff623dc5ed415d88622fac039841f17ce2f6421a8be9022e2f84215803882b32f640f881eb0c79045e08b811d883e2f9a08bcd0b086616144b2807317b22fb421a8be9076e120c072818f02322f5408b84b8823307b428881e8822f00140318085008e08ec01883c9079504562418e70817301cc5ec84830942129c5f48bef086a14aa059ce6b0166128c5f080b908161424297852917aa060408a87750f2e09bc180816103f22f8a05cc0e5005e0ed41df83c717ca2fa42408f53222a2f7c5f986d9119d02ce20d8bf11cd607da055c18b01c2016c002800d01562f8417a87eb05d202c65f9829705162fc45ed86411ea102ae1838c1c814f317c10e4037806e15645ec828701f62f8203ec6030c4101060208be117e210c4483406d860619047cd404197e201043208bdd0862080a020c49b17e21bac29e401185ea0d2c5ea817f00222f9c1378625001a02c45f982e91dd60384221401185ea0d2c7c38bf1085e3af2007c0ff0ccd00265b4800f0022003400482f91d290046042801f17d22fc42448fda801f019c5b94009920e2f82002c0ab17ce02e45eb8005091e12240d38bee800b02e45eb800f17aa00140818021004a00340048bef0022010403e8bf3023a129c06b806d17d6370c75180f917b22f845b481791fcd01b603e8bf301662f740048bef004200940368bd900e6346c249406d808201f45f9811d00122fbc08b801101662f740558be7001e2f5402e8005020607b4036895b0f1a2da40be87ff02b901f60048bef0082045c00880b917ae02ac5f3800f17aa001408180190042009400680a717c23a8c5f5811917b207b40368b69176203dc24f8e1f17d205c403e895a823301040048bef014e2f84008800f17aa02cc5ee8117000a02ac5f3863118c2255a053c0b30b09010600880b317ba02ac5f3800f17aa0014020811917e618c46308be305ee25ba020c01101662f740558be7001e2f5408180a701c62f8417c82f302c62fcc5ef879f0c62010208cc011001e2f540028103060a0bfc5f18bdf03f23a2a008c0b317ba00245f780ab17ce0044071811717c20be41798bf317be18c47d3865b023100460078bd501662f740ac81ed002105660558be7001e2f542888bed0a1200245f78005020605640da8bf3023a0b847558e26836b02cc5ee80ab17ce003c5ea805d000a18c4151878d0ffe1f0c22d415980122fbc05c8bd703ea05645f080c101662f740078bd5000a040c00c8e2702e209ec70f8b6882b302cc5ee80ab17ce003c5ea805d000a0be41798bf317be18c403d8e111f4d02ce0048bef01660bec5ef830317e601ec00282f517c2038c0078bd500ba0c045f181f90f26202c08cc0b917ae02ac5f3858f11162fa2059c11901562f9c0078bd502060dbc5b480b30c4a0fec4008dc502fe057a08cc11900122fbc05c8bd701562f9c0078bd5000a00ac189815906de2da42c78be9036a1daa189c31316d20dbe05c8bd70236003c016801900420094015826f224a18ec7684313801e2f540048bef022e02e45eb800502060a8c3ec81ed03f22f645f185871cad0b862538ef0854700245f780b917ae07d603e81a78b1e2fa208cc00917de045c05c8bd7001e2f540028103004200940068beb1de612645ec80d703da03e45b481790b1e2fa403e87d8822f0084012800d01b2039406b849917d500260048bdd034e0c040078bd503f602ac5f3851701722f5c08d8119000a040c08b8da700f601f45ef8be906fe4084348834d0e25045e0158116834f00245ee802b034e038c5f082f5022f045c0dac62504dd069e5f180ab17ce040c0078bd50fca1e6c0048bdd03f6145c02e80051b4e2e1c5ef82fb023a34b2004c27917c202ac5f381a717e618c40da800f17aa07ec28b80050206045c0048da6836b02ac5f3800f17aa040c1798bdf03ea1f920d3c27917c2003c5ea81fb01562f9c28b800502060be41fe8da7023b02e45eb802b00f601f45ef811d17d1057632c8bec823b1a3c0df82b8822f02ac5f3800f17aa040c0108025001a036407280d717d6126424a8bef11122fa205cc1b1001e0cc405ac4ed023902ae0078bd500ba001408180ab08fe128c24e8497094a2fbc5f48beb17e607ec03e80e50f26369c40e850f17da) (ReplayFast.packedGroup 6 0x3c42052c70708e5027e1578f8f1da501b61c58aa480d708442ea405f889a1a5a02dd1870b4e168c594404981e6026a020c70f0e0e0d5201bc6a30d5217fc27e4033860a3ce2008c0f1009a027c71b85bd1e320c7a007c00f1a520b04683400f858a0afc681400d8e96079a004c2f504763d4418f909f00aa37c412f4007877225fa002c5af08f9000e36186cb09421a5a000c00f16d22dcc000800f16d2000c5f182e305e202c45f04003801e2da40018e3e8003001c5f0800f16d209ec5ee800717c200040078b69000a23e2003c0010082003c5b480ff17d62dcc0038be7001e2da4242848717de2fcc32780b2800f003c2418491091e2fac5f9800917dd001611d80410182003c5b4826f000a2f8414a8bf11f6219047d78be6800b0104060800d01fe0ba45f58bf30906193c5f340038082030411d826f0e5e02f405d800f16d200141a283c305222f940088be08003010405e80bb001e2da4002800100be2f741a2834d05220a2c5f08bdb0476015c0088be480032f8c01b8bdd0006001c000803317aa07e402080d9001e2da40248be101f62f640bc87951ccd000e0198bd503f2010406c800f16d2016c403878d0f721e6c001803317aa07e402080d9001e2da402d8005001a2fac6e180ff17b22f8444e8eed17ae2e7c31a4003801e2da4001897a80af08ec1e140038082003c5b4803317aa03ec0018bd8806f00cc13083528067029401980370fce010402b80fb17b203fc0078b691cd60d2c1a48c5f17c601ac1b4839705e22fcc32780130c82147c21d406b801e2da4020805701f62f641a58be301562f7c735826b062e43b201bc04100ae03fc5f580fb17b200cc01b8bed0a462fbc2f0805f17ba1ee406c800f16d2062c0534037806601040078b6900ae017c5ee8e6b0e5a1dd407d8bd901b202f405d8005031a00dc7328bdb17ca08ec1a483c280af01245f04033801e2da44bd800f16d200cc5f1834b16e500ce020805717ce0014006816f0bda05c406180c100662f74035863117662fca035c04101b2003c5b4827517b63bac1418be50c322fc2019c04101f62f640f7805717ce003c5b480ff17d60014006816f0bda05c406c805b1cd61894775806b17ca2fa401989ad0eea1de45f987e706ee091202bc00f16d2015c20d8b7a80af0014006816f0082003c02b8dc3035d015e002800d02de0104007806d00ae2f82036c00f09520014006816f00820c1c115810080af03ec0d740418082012600789068083003c5b48be100922fc4020805f17ba190c7354041814a012402b804117e602e4007800d00ce0bd47cd8e791cfe1a6446f8081010a2f7c5eb8be90cfe249c1b98be306960e8c0d2866b1185015e05c800d00ae2f7c04180e080af003c5b48b7317ce015c0078b6917d6038c5f48e2f0ffa202405c804917e20034036888b17e503e63e18fa681cb0bcc74640e38172003404280e19cf2029205ccbe7014a038c18c804900ae11fc06a80cf01922fc4006882b0c822fcc0728beb1d2a2fbc05c8bd90746343a05cc00f16d203840c58eeb01710396071804917e2003c5b481ff17de155c1508bde81c7012406a8bf1063e003c5b4805f17ba38fc3348f508173108c5f2405780ae02965ee805f801e080a02bc625001e39ac5b44049801e3af201ccdfd04dd003e007862500be00e40248be08073017c01c8bf3022e2fc400f8063001a015c5f5849b1269015e02f800f0c4a015c5f3803917e6045c5f8801f00c6003424180e30606035c25080b917d2205c039c3bb2331017e08b8bf101ee3332007c11717e2007c02f8bdd001e0304061827c801f015c5f3811717e2017c5ee862b00722fcc00f807317b2018c00680a501c62f8400782f902c62fac06b8be90906129c1dd8bef07f236bc44a40e397ba045c48740a580ae2f9c08b8bf100be2f74315803917e6007c0398063001a01245f086df17d6126c06b83050755012602b8be700722fcc08b8bf1003e01cc5ec8063001a003c17c816317d6035c5f480e50906129c1dd8bef07f207c42f088010ffe1efc40b821d096e05c471280491c3d017e01c8bf3022e24c488a4057822e00e45f9883118162f8201cc11717e2007c031800500721894314862717ba2f9c7a98bdf08322fac07284870daa015c5ed8047047600c41da83bf078e2f944678be880af045c5f880390c4e2f9c488811717e200e4312862717ce10645f5862917ba3d4c5ef801f00e62f640068413083a2f945f685e308c2127473c82888073045c5f8803905022f7201cc0f9014a017c5f3849100722fac2128be5076e0fe4402806100e62f647a98bdf05d6317c3c980e317c23d4402b40f980be045c5f886a7003e018c002865701f2011c11d80310c161cbc32940f98d4e045c02f865717e200e45f58bdb00ae090c1444057822e2fc401c8beb084a2f6c02f8be709222f941db83f90ffa38d407c801f001a2f7c48982351cf20bd424a84c317d20c7c15d8206807305645f6805f17ce045c5f8829317c21b54072807317b210a45f2811500ae1ffc5f78817007204720acc15d014a017c5f3811717e21b54072849100c2007c0398bd911a2205c40e87ff07f20fec1dd850d17d22fbc0ac849f03921e4a0aec05f17ce045c5f8829317c203dc36a80e509221a9c00f807317b2003432b8e7902ba2f942148bed11a2)) (q (ReplayFast.packedGroup 6 0x41ec1b980891126227c3da909115921cc427287ad044e3e8446f919503623b9c0e9868908850fe633a84c703ee0fe21fec67507f911b6020862087fb11b456b872306d22b441cd8761091a245c48c91930dee1bd47df831515be198c24584911df611bc30d83fd0e1a3c547fb8f0900a2429c55f446fa3261d8437a8a671f7e2b7c38a84a907ee28641cd83cf08de0f8455944918c461094108448b84de3d44303861c88db427c83886690c021cbc02a91931cb2195222dc761063a19d480843f78ec23ef21cdc3f70ec2245c48c8675232607dc24d84d30e9a16c47a5839b2045110e10a89c083ff16fc38e846d06d22b440ff83278a82152422141ff83fe2b74236836915a2116c56f875d064e2acc35085a1095e17942af884710820e543b78d9d21ba2b5c393865d23121ba2193cadd06d22b446ff8abf0b3e136c58a8ad721ba1ab444f88a50eb6208442481570ae2179c08f817504260c9c4e0445b83fe2b741b4846d15a21044559845b10fa367486e841888b73e6420cd05715ad104656e836915a21684257845b1ba507fe1b4846d15a21d842468411091607fc56f87150832179c1098f0f07ee41ec7b7884b0cba421220cc715091a0da45688843108a2204621865d09260fdc20c41ff891612341b48ad121e619e44e084931cc60fdc83d8575157e136c0ff448b86d22b442a4854b15be43cc4e0441186d211b456884111382122c2a490f315bd122e1b4846d15a2122c4208d9d1c8a0e5481183f889170da42468ad10bce084c78783f8882316bc7978410822f081408b447f89be1452236cac90e62122c4e08ac908da11fc24b8adf093212442a0836915a2153c55f84dd093a245c48c8fd7080244640b482370071127609f83e70a0512661b48ad10b3e168c55f8dbf1431125e3ac856c8923122c4e0847f08da2b241b48ad10ec23d5456f849309220c5424b84992106367a24cc9171232198c56b856b036a41c224bc1690e62245c48c8ecb01e64434700823704dd12463b08dfb0921124e8c981f70d4e12a478b448b88fe11b4564848b082112363b0848c8923179c4208d9d09e912361b48ad10b3e1d5455f448b8ec23aba23fc67508db2b2456e8de515be11b432e847f0cda2b5a23fc36915a22cac35688a31b3e1dbc2a0854f157e3afc55982038d42080a236cde515be2b741b48ad1122e24642368ad701721ab46cf85410a9e155455f89c119d60f94097813f08e73c5430d446d8e5a1024222c6011f76194c181844486d30da456f8f7906d21cac56f44358e2e1ec21b4d0410afa10d41b485c7159111863b185b70e7e02ba1b4c461157e1c741b48add09b61514117846d02ae06a408f86651eba167477f446d8ec6151426d84350b7e392c28d44618ae6245c48c87d488b7199456e4445894e1b2221ac763088a10d456f4447a2c20b6a222c57b086a110e6f78ade886b10d482044418b6e434221ac5ab045e2302217c4a90bf1105624d803286d30da42be89c11b6210461b28ade86d336c456f84cf06d217cc117904086d3133c20a8adf0ebe245c48c83690df610442178abf0a8a2b242e685cf1bb9104620a8adf0ebe0da437a865d188621f46ce85bf1bea0e541b28f8113810da620a8adf0b560da42f783650821106683d884a86d31a9c20a8adf0b7e1d7c48b89190bf60da432e842f157e367c2a98418885f1d7c20ec5b30e99106611789c0882b15ec337875f0cf2133c37a84a71cc1104634389c087fb299c3518add20f60fe633a836f098e00a41f0860704be013400243f794ce0e2c1c98aa9037a28621edc6a321990f2e34d8df887930f245ab86b316b10f2635586ad16a90efe35689f0877716bc22583db08f50ee6396853a872f1fa409e8df086ff17fc7c443778ba623821bac393011216a43e982ca86e71a948b5436f87c23c4217fc6970d260bfc3654369a0321bf2197cefb20090c5e1918389067900e61ab8359060200e2174c6ad05d10c4e19290e8860b168c50142f987320cb42e841b582d21dcc0da911922b10bde1f08dd685d71c1476e41258e32167c2a8812505d61c642cf81250fb50bae38187b0846b0a747824211846a0842174c6e310d236743ab42e1830e2262162c70f06620cbc83742c191c614d40b58e28857b0e4c1c68a7885471c5c83542a182c624fc4644007891a001a14acbf5194d0a2600d802b02990a0e07780a084fb19d4786427187320ebc0cc835284cf0b340238e891e0e3972122c29d015502763c791310701012e025809c848713b42758daa846f15ac74e423585021ca2108c72904fe09cc5ce4207840e08445c6827519d1084614382711715081e6738b8904f63392101c4af0dc107fe2cf87170ece1ec47be882d21e907de3b083190df907d635d8eb88393213c76e41b580a2011c0d541a78b6617ea0d1c02d003a052a0c8caa1152e12bc54241639fe2058c2a98555163506364f5902c8303021424f8f30801f003c60d8c15057a30620bec35f1599058e7f88163167505e62628db282c73fc42a88b2082bb05744f789df0a8627a20aec15d21f227620aec54f13ad05660ac8c7f02fe2e4a0acc18b02f62e0a08ec3611385045e6e485d481e71c24388835681c71a042ff885c81c3034413740b995ae197c56e40b39afe0642058c3930d4a11b2055c69b2189029e1f285030e1a) (ReplayFast.packedGroup 6 0x84c0ab8013008e01dc03940a9811e34ac6ad8d7509021f3a047c483038d01de07682d680eb104c80040738352387a030c425082635ec2148d910a22004c63381730f4220144728d8b0426055c02381a91b96387c72180c118463d343bf872f057616347db83d2802710940cf801300c2055c039810d02f601d403b812b07c23ba42bc407782220cc40238e1f018224cc7a6407580e60434081801300c207b4214841302b61e6c3de80751b0233742f188990436070c60f80ed07c2012a03ac10303da03a408683310476120c0f58f531d260fb2039c0630476347403080130852104c212804700e6387c0b88f8f0102031c7a6862500ee01d46bd8d8b09120b7a03ac0a900fe01d404080471c3e05c403080130852104c074810902320aec04740a9818e3d34312807f0102011c70f817100c2004c2148413084a02a405b82df1af6063c15d810885bf071c4008dc511b2388c67141c787f60fd42888d8c831f02a4047cc1f1aea337422f81c70f0a023a084c0c71e9a02040238e1f02e2018400984290826401c18f905702721b3c0c78e770bc6337408489a8831f01fc0408c251b1a338c22f81c711a501de0318047047601cc03b8f8f018e3d3403a80830102387c0b88d1d002601840f681570852104c212818f064a04e478f8357072a096482b82e305f603a408c82e505be35446a38cd70a22042405642e585ca34a217dc07f06e2307c6ba845f11e50b960738cd51a6604242f189a885c701fc04180810b1a308c70c8cde823307b424181191c4e0424671418fa342097a03bc06304761cbc13780c71f1d01ce11d806300ed01860098429082608ec031806100e6217c085807781763e3a039c07703de0e54212823b00c632ec65785cf1936120c0748dcb1ea205c4312872f22ca441468e821d196a01cc3de4077884a08ec031818f197632bc65185cf1936120c899834d068a372c6d4862502e22fec0f58d1d078632d404083f518ee20043df821a80c3004c20984250476018c03b818f197632bc651848322660d341a2862500c207ae088893280c301840738d1d078632d4040808307ea31dc64587ff03d615b20c7c063031d01de0318077031f217c085834906a202ec02b4077882632bc2128cbb00260b8c0f780e7085208ec0318061090601dc0c7872f1e9906560ca810b1c5605ba0c7c1ef072a039c66085cf22ca44140c78f8f043a01d45c887b880ef011c06082fb1c3e217c64581710b9e01ec3e240138852067c67a841319de004c0ca8c810a2205c42128cf3090608ec031807701b33fcc89983aa80ef18941fd88011b8a3eb40af8cd3020602047c740138826067c677842519e6120c2148cf5008e08ec0318dcb1c3e390c67680bb018203646078f4d00ee3e3c0818331021604340888c8119a6004c28881f319f20b946d345f995aa0c5c57845f3871a0e2450e422d845a04022f7cb3916a22d142a18b348bdb413c5a645e58a8a2a1a294c529146a168c58645d380ce00c413784ed12650bb61769114846719b480041bf8942262205ac0851ea61cbc88c8fb7204208cc0df80b48b9f33042f18cba8b9b0e244ff45c989ca14e22e2d0730b4e169451b45b5872629ba2d9c4df09da05322c8c4870f1116366988c23057e352a2c3cd930dae35222c2c5ab0b92165a2b6c07b05be1e32271c4e30295157e1988e9e849b0aac308824c89d315dc79b410f895e1ba2022c56b02d206a4022802b09d2043c11b91348ab3198c55e455796621a7457e454b8c061c4a251c409094514f621288348a6b1a6c34e8ab48a6700b400e81528a631b4c62986d118a914ae398852a8a5f0054010806312e901160b481a9106a01140a9452da2c641ba190c417064114ae29d830181e60c041cd42c9818e44643988e1511d9048e26e82c8824314ac812812302422b0a295c9df1342049c4e245298b4216a452745238d5a080a28dc59f1429145657d869b15f91086387833120dd1036210840d17750cf6413833c8a271c2c38882488a1b40a41c48391145104fe511813f142914265b78598827f288c1c68aa4825f04bc09f8030843707ac10d441581fa10521bfc72306fd08de396823689fb123c76d411981d2046227ac0e911a113363929090897b112c8c744418ec6110225cc2cf217d128e2b08fd6893b14345e044998aba33aa1cec71f0739125e031917e89270cc489141d58b4e0752248c5af225512362da8e9888df3b1c8a044438ec2396a20cc6930d2e1294809441181de3bda1fec0ef1fd10fe60288dec8437037410d43ed84de0b74713401185a600421eec0510062052c6dc83dd06110826104897887371c2480443698d7a101c83e43278b6a131486c422789b21c3487784f083ff168441f40b987d645a430d870d0c0e3b341f6905e813b0da456881ff15920c9c04e8add044e2b7c1b48ad103fe2b242e08411156602e46cf86ad0831089e0ff8ac906d22b442e0809d15ba089c55985a1095e17944208d9d21ba2c5456b42278b5e3cd205cd057017107fe6f28adf03fe1b6c820409d87f20ab456f81ff07fa1a9c1b48ad107ee123448b89190cea0b1411381f722c612a424d90b315921cc427287ad12663e8404e9131222a4654773835c844f246448b8675058a0fe455982ad15be1c740ff871507fa1a9c1b48ad107ee28641cd848d14ce))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2eb80d501a214ac2ea403f80ae19b401986750cee001c219841f0862004c29b803e80e70c941ab403f8476445489985d704de3fcc753830109fe01d404580b70bba1d3c6614033847619b47f980f6800f08ec3368ff3008e03d4336823b01ba44548998ff30862001c64f8c8f00e63292003c23b0cda44547a98057008e03747f98433083e10c400981a9000e32546498c971856321c6488c9d1a8a00fc1db84ef07aa1fe43f987f70fda1fec40b874f1d66045464c8c7300661ab425a40078cda08ec06e9115083e10c40038cad00e632c2003c057086619b411d80dd035244547a980470862004c03b8cbd196e32a46448c2d076e13bc01f83d50ff21fcc3f687f10e9e3acc65c8c750066001c2c78cb2806711641fe858f006501de06e8057086606a43368047047644547a98013090603ac0398c33198632ac646803f076e13bc1ea87f90fee1fb440b8eb3096e31e422c846507fa2ff2039c0eb047609bc16e86d900e6206c3b4830f057601da06ec23b0cda44cc7f9819f075502de3a78cbc816b1c4c030c4ed00c102a611b84e720b1022e65f8cb9193202dc6634075993e323c65080b7194900ce5fa829500662fda02bc0471c3e03047a6866d00ad0186275803080af011c70f80c11e9a00ee30080130c3500ce2328cb2802700cc0238e1f01823d34300842b008e00cc70f80c11e9a004c031823b003e00ec39782ef00ad00ee1988f8e806710ac009801f008e08ec0318061006644cc1ec8f8f223201d40cf803b06ad01d611d80d9006701842158013003e10a411d806307c23e3c0198ee90256437a019c42b00c608ec009801f00e201843978047082640041ec9119072e097c323807502120d5c01986c107460b5c4088e8e80eb018c023823b0856004c00f83d922323e3c030842903d606a201dc42b007645b2030c42b0026007c11d806302ca3e3a01dc013003e011c11d80630c2e0f647c7811b0076387c06091251e9900ee11d8063008e0f8430b8077007610a40d483fd02123fcc7a982d68077004c00f823b00c6022a009c429084a08ec02380630026018403a8c671b2232ec7108cf3030e00ec66f80810117044c7c7403b884a011c7108cf30696358c0f78c670476071401d8c2301da022c3d187b90432039c6a582d30011022e0e2810703de06ca01dc1c5020e037401d81291d620f1203ac075060608ec023806307b2022c04180de811708ec03a91150c4a022c05a84130852004c03080a9090603a4040807f01ee30c465a8c9b191631dc5fd83f501d600ec15f81cb1fc61ff207bc04701eb388453f40e980ea08ec023806308420f6418185d280eb022c05a806108521094023823b00c61be403a8f5304de031c0608e1f10c2185c1f285811f1e443c0b28cc1196a326c6648c8b0cfe1b645ac8b410a8a2cc205bc6d90bdd02d605a83c1047601d47a9826f01aa0f842c08456816b0f0402380630476450c042911905d9022e11d804700c60bd41ec8119008e10a403080b701d2004c11d8dcb07ca0f841ec80f700120aec7a880750c8e2184169841300c6022c36780b5045e0e8c71080f317f632d489283b908be146449e408b80c603d47108c3117f632d4084803b18ee072c04540f59892303c67881090076392404540e999ea388466040b78026372c1f083d901ee002415d8f5100ea18941698267082610a403080a909060f3c10980e9016a1b3c35e8fc908ae02dc27a84bb112a33046cb85d702d2059c2ea40b7902e20543ff878107ea31647378c20816b011c11d8dcb07b2099c17a8063204e059468e8dc11d8502a621280471af6360462e8caf1c420d2c6778d5b01d2061c2f181ef043a1eec3c08a7f01ee002416982bb1cde307a039c4870db212ea030c0130852104c21280470476018c0308c671b2235ec0bb851121fa1e841ec83e1100a23946c580852286108405a82ed2002160480a826e80c310a4209823b008e018c0308ff31ea609bc8999115018e030406a8e1f02e20f641f085811f1e115c08180731b12350c6958d5b090e03ac047c1f90f9d01ce039815f02b614440fc8d6680e7120c02e87a10f362014047851111ca34bc6a380731ab9023e02e8d511a66359c039c0eb1a010186030842900c618941368073090602a43d08805011e13f41fd851119ea365c07a8180815301d43238061002610a4023823b00c602a405b8e2d02e205cc87e85110212338a0b9c109187902de6248cf5020a05dc40140a99c463eb40b885111c5a33d2039c0750c8e09b43128061002610a420980470476018c6778d8118ba03d40bb83d9016e042466e811903e6388c3d0881d100a35d42408697020a36040bb806300e6143c0544119810a037e21085d280e704146c0817700c61a5c6ba8073015336142538119040a3bf405480df183d04666dd8fd1183e1b3c8cd407382ee01ca084c3d901023e3c08d9124816f0f841ec81770e5e055c04181bf08423e3c8928d7506ae046c2408ec919ba33146c2850f00e717742374061802610a4209804700c607b403080731ea6189403a8647016e21ec3d0879b100a1ef40848d8105c2070c0e68c1f05a23872084c6250106120c04784fd07f60f0428891250b16365a05bcc6d18ba120c46c85111da901ce214821302ae004c03981a91b9501ce009807300ef37c480340738852) (q (ReplayFast.packedGroup 6 0x172205ec64b0b2d02ce6ef8316814716fc7ca409b81463e34026807c80bf16bc226805f1a42165a034c8730405019e3af907880cb042c0b740638a3a05ba00ac0151bde3f3c084405987460d4a01fc4db0869008e3b18f8080431d8c7194015807e0054033806507362434896802112ce0d9445c402181960dec00a80cf121a0194033839b225a17541a983951be2047c01f8023117602f40318059119200842e085bb0462056202cc065002a019c1a98395231600fc1bd88bb0a9217041b2889b0cc622fa01fc01500461d2c1bd88bb027200fc2a0856b1be225f476e890d2316047c0d0839507320ecc0108e8900b21704235889b0cc6251a02cc9590cc6381435386b30d2a257a01fc01502720dec01f811501c900fe00a90c7023e018c03281ad042604e4011859d06f622ec0348067022a25f476e8c7b072a0e8c38d8e4f0cba008439b8887109217ac2548619086d008608c8950802b0dec02c8023019602f40108015007e05c40c4896b02a23f142d88230807f0dec02c818912d6057c032856b0236089429740239e320dec01f83e510ee02cc45d80cf019a032c05e806700ca018c00a8023063e041c727825f0cda04e40898231013617541d5839506361504216847d02522e3c0ac905d095e0d9449d41299192231482a88be81673ca40c4403f80ce00fc3a68065074e0d4a01fc03f06f604a40598021002a06243a68147029a37c20a3c0cb06f6033c2ea88bb00ce0194864829104fe051c1d28352828f019c0318e4f19d2346421685e11a2900fe094837b0196033c2ea81471176055c01f806700ca018c2f08bab04f22ee4762835282af019c0318b8b04f22e34762897c828f04a41bd81470b0602cc06780cb004206840c48f070682070438885d50b29051e1bd812901ca02cc06780cb00d201940318b81177e051c28b85d51795051e07280cb017a01940318021002a051c118814d16ea22e20a3c06300ce2ea48648279176e0e8c4be40e5a30242da01fc12906f6033c06585d50166084c1bd812902ae43240b888bb00d2019c031816302c2259c46b821702e603945d18ba7085a051c01f40e582e6058445381f100ce018c0bb842d01ca393c33286f312c505de0348063177a123c0058265007d039605e806900ce018c2168e4f04222f0c37980e501ce123c17388fa82e7019c032806302e50586033806500c605840b9cb7d16fe0a042168b8482c7019c0318bab178e0a042168bd082c301a4033806500c6145c5de8ba3085a0a0488b415780d201940318021002a0534150858316ea2e045df8fe51795051e3318bac825302cc1bd8115004200540a68df1017a032c1188160822b019c032839b025102ce0de80b3044a084c1bd88bb028e055c45a8fed022a1c742cf806700ca24a42b2415786ca051a08ac5bf00ce019408a8df107363b842ca4115822a06220a3c95101660894464837b1176019c032835f123a0e6c1a9890d1be20e54896811f023311ac4b340b383860dec45d806700ca018c0ab83371be637c463d811f06a61cc41ca81470166046423588b482af0dec0ab8015004205440b0cfc502bf23241b088ae820f041c13f8fb882bb16b478e41478b06051c0c4415b884e18820abc05900d201940c4856b1f8e14da09cc5770282431a094c06900ca15ac8b3411b80ca018c2b581ac8233019403188b91212235c09c81a4822b01a4033806507363a42089c14722763b32084c5690af60622083c0631f7209cc07bc279172d03d634d86a90dc103b61438ba881d7282c1c88a6881d30e2c1c68a0c81cf343413f8bb481bf0bf428940dd87d616e47f040d98cee0f942ba87390e963d0a053c577014d02de303823b0c3902b687d8a910a8a2a2203dcec903021a4a02ec6d50dbe354a02bc081205d011e0448000800f00ec11d80070cda44ca01fc1fb0a2e3ed427e4007807619b4003819f1d51002e3d9800b03d100ee003819f047600ec06c40338e6214ec5dd871100ed004e28b80ac800f08ec02b91151ea6011c13780c11c3e16040b882dd01aa03448998ff3000e055c00982611be2098c46f825f075603cc01990231d4e084c219822f0a061974218841f0cee0b5c29580871dd2175422c8475087e01742f780b701ba06c40f983c9007e022c3598b3c80bb037c02e807b1b2a35f46b881fb093a371c0c1407b81ce34dc6aa8c711ad6361c03d80eb020a07e4288848312b5039e28785dd158a0d8459d405d82ae039c36c8d3b00ba05843d0880501d217748278b3681d334f45bb8d4081cf039c6b08d791ade31947d583d10fea1e62073c1fb0a1e05843cc87f50e9e315c6ab83d11ab1037e06e80df0db2357c3a78d8e81bf34e43a78d4e81bb364c6a98d6918de34d46cc80eb020a121404740b78bde143405b83c915c22cd452c812718dd02de38e873710fe22143d7885b10a6022c05b874303a60dfc52a40b78d022cb452a81d515b1022e1b0809c80f313842824077a1c23cca03ac16302b90176288850f1a81015e336803a807f00fc28885ef0a1e35046bc86d91b0d00fe02e80570a2e363c6708d99007e353a02bcd7719b6360c69f803f80f21642003c01300ae001c01f8fdd0476011c031826f02ca031c239403f800e00fc11d9133002600ca01fc013000e3f72019d1650c35001e0198007047619b41378433083e) (ReplayFast.packedGroup 6 0x16ac172400988b6197444b801f037e231c407872f20e20da416f80b91df60e848af800906a90b962e585f683f319748b4801f0c361c3438381f8858b180c887404d8a9e151458040058cba013400f916906e60012121cf53222a1a5205bc01f0cba0b92026c733016e001400f865d08b607246f88edd04ae0c7402682430b060b14172c11b0306186a162c761003e1974016810b04420b141a942439dba072400f865d03960ccc1ec861a809b3b7412b81c908b6197400f81bf0e620bac026834d1c3e041c08d82c5080210e2110c2e5048500161fb800507ca02dc17d4005844202dc399865d000a030c261833d0652160c121876107fe0b92194c65d0986030c20282430e6207dc77d87730652147c1e0433d8986030c32e801f037e1ccc311861d07720fa41ec870d0e0e387c089858308761d84172ce6d0de9044e0b58038800b088405b8733000a044c22d83d120ee0d2419e886d0e66160c172814f1df605bc1008c030cc60d8c4cd4349867a02dc11087330226160c1e8845b003e19743b9840b0652090c38382c50c360fa41a4835287a3197430e870722ba3c3405b801f037e1d8473082c506990f0e137911521450f0600f865d0482125c08d84388773007c32e862322ba046a089c33d02250d760b5835c822702dc3b083b908b61cc4110865d003e06fc77d832902da08c408980d714fe0e7c1ad43298cba007c0df83288773007c32e86230c3a3c341f481831cc205ac20643b78c0e09bc02042a78ad64402138c26f222a0a9a110c0b705f60f9439a80b70cba0bec1f48333145e0d24110833d1df60a540e0801f08b61d841db870904e2130c37a81090942166a138c65d016e0bec1f48333145e0d2414a845b0ec2007c13886c501ad0a561d0829484e302dc17d83e9066628bc32e8349003e1d8473082c504e10ede05b865d05f60fa41998a2f0692088419e825f003e06fc22d87610e6600141948355072a0b141cf8e550dea1ae41208a2d1ee21c544108227217a212c80e85588667007c32e834502ca060a17dc33d08b61d8432e801f037e186c311870d0e0e181c1a28e3d069a0b141cf8e550dea129421c40b78e5e197400f81bf0c02203c1f49071016e095c05a40b7816e0da43b0845b05be0b8e1d082e2816f1974300837f101e0da43998005003e06fc22d82df1dee0e8405b919303ee0c648b186b705f60ccc16b40b7901e0fa4838872f04be02dc1aa439795ca152457343858256446a1bfc72f0d7e09b432a435999a2153c85e419d948a28ea05cc80f07d20da4838865d003e06fc22d833d05be097c1d08167016e3fea002c36f0c0a1c1c32e802920ae007c0df8005020e01366f8810b06510016026836f0e0e1c3432e83e1098e00a482b801f037e00e405c819d087a390c002419d833a160a05cc01f0cba037405c8358833b0dbc30287070e1a05ac2938497207101361b786050e0e1c3432e83e1098e00a400f804d087a001c10e8496809b0dbc32e802920ae007c1a2856b06de181c30284c720ae0f840b2819d006240e4026837790a211da1acc10b029601441ac4375a0ee0b5a1b9cedd1be204d408343458e1e0d121b8c37321090d6600f865d0c4618741f88182869b0d541379115062a2fe21a4c0b7222a464c12f43458e0e0ca219ec33d1e1d072e12b81ca867b007c32e81eba32607dc0f5902286530d641ab80b722650c7688a8f5117f104be303812e862702dc6fb430f861e2c742a689da861f154c2a289e28613169451843038b3e168457c43018722049c21a415187ae054217ec86d06a50bee3b0849b0de2134c02b83b084e31d841d683af06a60c546f4422187321d8400f865d04e20eb41d78353062a0c74110819b1d420afc21d84a50de90bbe117868685db055427d849f05c106de10f85b1036e3e4a173c4e506ed0b96331818c834f15cc11781a685c7087c1d742e189be16b4284810d0b310b7e3b0801f0cba044c80180d6859302fc87542c587420e7c15f42c189be1c4a01dc03b08710afe26184d301ad0a868c8889e852b059c1a942438876418470f41498292090a0fcc1f90a090a3e2d3851a850f05a42728236819b0cb41cc80cd1021099e2e3908e84cb1a941ba4243826a00c2114c5ab0bf617d42e580e4843b0cc48b7421b8afa01ea10cc26b0169085e24991388413443c029420589b6049c19e84f2829b04340a641fb8d56080a091c55b0245071e3b18e46820b1d8c7bb407b845230240e38440802707ec0828012802b005403d4079802a01e202bc01500ad00ce00a8032816b005405a4061802a018203bc01500ed02a600a80a883f300541fc412f802a04ba0fac015059107ce00a841883e3005429641ef802a10820dac015036907ae00a841483d3005410441cb802a0e5a0e3c01508c102e600a80b8838b00541ee409f802a027a0dfc015058906ce00a8242833f0054306418f802a0b020c4c01503e9061e00a83848307005478a4181802a0a3a0bbc015061105ce00a917c82c700548944161802a456a0afc0152299056600a911c82af00541894151802a14020a3c015065104e600a911882530054264411b802a3e3a048c0150121046600a8eca822b005474a4113802a3772084c0151b79041e00a8daa81af005406b40e5802a1302018c0150061033e00a84e0819b21b41ab40cb8b7e))) (q (q (ReplayFast.packedGroup 6 0x11541e644c596522cd42578afe878f0f1c1ff82fe8987461416a44c1926e23f447944718b2a166c238909309a90f9e06783e6897b2d2c2e08b3e89772d3c2e08b42896f0e0485c83aa86fb0df42d7836d006112d63568b46894b14644a989770a8625a2158c2b104f512868658594893b1d2c1d481e2857b1c2c38882bc891b0e4c1c58992857b14fc29c405d803e020c02e848d130503a607482bd1455126e24d828b04fe33f2206c529081a3c221eacb6b04fe0f5224dcb9904e62e9a246cd8d091a34ca24bc0d501860c7a0f9c60303e50836300820c83d707ac78743ad9c1a3d441d6447b8b7211ea13dc0030d2903ee07d917681db03b47e68b9b04f63412076cd1701da33fa0f5cf6703d511c6238906c84f3125c13c827f176d125e5d482911a2d12564fb86a3135d123633f8d9a823304642fa4489887a1d9a118c0c101a208c214bc38d1349039e073848905021232073c29704fe039c693867f1a3d124e148828b04fe33ea232c4650eed12365d78ba4891712541e64489978a2ed433f8bd280bb01746cd8d510db236421a0c29d151d03f607e84d6867f0cfc1a080511b69121e26d884d0869099e2b18266890b060c09c8f9688d711ac2d2859f1615120e2a79148890316b443b447d95ee152457a41798afa415c1f08327098a05e44288e1d086d0fe62d28a7c84b30fe455c85491575051e12c8f851e520cfc1ec83e9028d11de08d8620805319d401444739372153c4de446f87163fe20a2c1450266060a235cafb0b422c92230c69f1ff1117e354820288bb3e4422e80f4880b169c20242398d3608e222cc66d20cd086633a821886570e2c19541a78ec6069a052c67701490df62d784bc81bf0df406f40e38d66038a058c5a901611116192852485eb0bd4245409f8106027a19ac5a90a41061e19a818688830c9489a42398cc608e20acc675037d050e0ac8142833b06742a78549147110f621e838d0b6910f6510838b140510ee21d83930716289a21dca75071a282221cc4390a8a154c4e5443993921534572443193a616a44ce42ed85c2115c06982ec87cf0f9c38044298a8217ec03a43e787ce0f5c0a480cf0add1086560838915d110661c5838f15551056716915480bb01742c34009837a0024555838b14d110362068a290716282a206c38d072629da0dbc0bf036d10262be8f20880b16944ca43fd8ec608bc24643c18bca2c7c2a989e686eb0dd44fe838b141d0e1e55e8545158d0c261e0838706110fee1fd8a130b4a28421fdc5a70b522aba1f5c3eb147e169451943eb8b4e16a457d433386660faa1fcc54f0a8a2b121fac3f51482168c59343f58b3e169c52743f1960a1a745a043ed835e042c0d643eb95fa16a452043dd89361b221eacc3517fe1bbc66543d182363c421e0c38714790ee61dc8a07071a29ca1dcc393071628921bbc36120f50d0e86b8abb0b4a2ac20a1c33f0686050c0a3437587260e3452d43738aee0c6a06ec3eb01b90d8e2d489d0869b0dd416a434984460bea19ec0ef05ad0cde1708f2286031c743a941f98b4e0c02075c0eb03f20e4c50d43338b4e169451a420587220812195c393071e283a0f7cf5303dd0ca629a809c864314543508556851f0a3c50985a3157500e6387803885d70bac5a9869d162502ce059876683f30cdc1c780ea81bb16ec32e80dd0c4604cc0fc41638f5a181c0b1431d8b4238e42664235853a08d47cf868484cf3b8c8318266860727dc34f89b085f729941c58393154e06f450b42eb8d361a8458842e586062c242d28b2284470e3c1c4839114e606f450341cb83962c9c2d08afc8397167c86d40b993da2c9c2aa89dc80130e3c1c480eb037a29da002c0050012088c05c8edd04ba095c00f80b7005a072a16fc39f06a5088e332866306ca27ca108c21106a508661f28622842f034405f831e841b1c1c387870d0072042c0b780d1041a0eda108cf45075d07de0948377087107be13782f505a902e600280090cca198c1b08ad880e70d9408e40198182035426b4009800a006403981ef003e02e41f483d9027218043978009042d07be00f80b907d20f6409c86010e5e19740f7841304323eea0f7c01f01720fa41ec8139000a1cbc32e80090422088c0fb916303dd088e10e810683ef180432e872f001219540fb80b907d2007c1ec81391f76191419585890c02197439780090caa02e41f4801f07b204e47dd86451d2e19747628e4e83ef001405c83e9003e0f6409c80090cba1cbc7dd86010caa101c0fb42118cba1cbc7dd86010caa101c78681f79bc6416a004c72f0c0202e41f4801f07b200220f7c72f0c0202e41f483d9003e04e405a40b98cba3f72039c6010e5e007c32e84091f7609ac01d811b058a1114822403b8076187a033c25b03de02d200cc6010e5e007c32e861b06420fa41ec8fbb001304e410c40058cba001400484cf03ed0026004865d000a225c3af84cf1cb607246f88edd04ae02dc085801909160d4c2d58ec4803337c40e48edd04ae02dc085845b0e5e0da416f83a100e50026004865d000a019c267845b0172129c3af8e5b01a612847ca86b91df63c0c46f81c10b090026002875f099e197444b806708b6002405c861d094a00641998e1f1cb6122c10840198cba225c267801907d241841dc84390afa372a05cc65d0ebe396c00f80d70446) (ReplayFast.packedGroup 6 0x295c5268a530a4628ca055cc4310fe216c5168a8106ee0cdc46f80eb0a4a0a6c055834883331884215861c82b740cc0cc837b145a14fc0278edd000a056c23b840506220edc2ab447791be3d4c020855682b70eac0cd809b22ca056a0ccd03306f614fc516804f1dba001438a8199060e0bcc38e873710fe0ca42a4884a880b2a0420242f3a33a237c7a9829500820d4c0b282f3055211da179c2f3092e42e45d88de90036054c0d7419986f614fc516804f1dba001438a83ab0456066438e873710fe156c16d834d1dee4084236455b95020cac4254553a21a05a470085d122ca09bc1988621018e046a0ccc3ab11be3d4c1a9819901d914fe3b0853e8a9b0efc1f5854d023908a639e808a83df3d64114413b8c4207bc020402ba042144c15c802b06b504768bc8553027604721dfc3210aa6047434d86a113a504ee282813b077d156609d808a8aaf1884213861c8aab0ca4784854d9e961cf428645499e96151e1e5850c8a7f19d4517915d0e1e1c1c1e183548a6b1884303913e89f708bc022413b8d561412021c13b044a010c27d452b9d4e17c227dc5bb21290ca61b0832889c306f400483cb0e3a02741c78534893b072c1e5846a8377438c0dd4473865a0e6484383d30e0e3e5a1e9c32d0732237c1e9838286ef0ddc202c32b22790fee310862306eb20ec020434586ca0d844d142ed85da0572195c37506560e442e64337a2f244f41b2840485670d841fd426986c24262111c573066d083e540871504c61c741ca873710fe22143b781bb1096072c81e846a837706f4111800881e30e6489f409b868a1872027c07d07ca013a02cc20f09f5013e1bd807d1e1a3b740028059009e09f404d842b20660fa42fe83d902720acc3019147060e16c40dd87ad1dae06dc24b831f072e2ce4056827b0baa03c414d8da503c606c4134842386c20d0a134c6a307161c546d18f2d0a0a3c2c139828b0d5a2eac2ee8ace840f45e42a9836108e5061e1128834813701f4399837b00b2013c76e83e90bfa0f6409c8f0d0856150430180050f5a01d411281ad035e29fc08f820706c2108c2f1834315761db4562404f809e01f43998edd06f6016478683e922e20f6481986750c0617f4002809b030e057c1d18ffd105601d4058d1110235013e02c837b0c0601f42fe8f0d1dba1ccc05882db0822013c0c3c3d902be0fb403a40b186f6016413e807d1e1a0014336809b945a0f3c30185fd0e2a0fa41ec815f030e06741cb8b39015a0c2c1c686a30a0a1a9c349843f01621ab4270405984d2026c03e8f0d0cea40cc02c81bb8c06451c2fe8fbd04f60aac167811b03761272134c09b00fa3c342159033084e03ee16a8f5301d9016603e83e90bfa0f6409c86030136130c1558077023640cc7a9837b145a3c342158427079e3b7400280b50e361cdc43f882101da0d841b280fb07da059402c40fba2f23f4c4dd409b84d23c3433a8603228e0c7c07880fb00fa026c1ec83e920660dec1e785fd1dba00140af8fb30e3a047c39b887f10fa20846ce8361068613dc55e8ac11572437455d42b38bfa0e6446f82af05f509a604d807d07b20fa4786842b2066109c33a837b0c0617f40db815f030e14ac05fc5b107d2046c03081bb0941026e03e83e907b23c342159033084e19d41bd83cf0c063b740028269228e03ec18f83ed017e053c04d85fd0c06057c0c382b1005607040b78c030cd6266c4cf899505662662134c07d1e1a10ac81984270c0609a4015824301d909a603e83e907b2061c2fe8f0d085640cc21386750236180c1348278830f0e6446f82af030d14ae07682699b4a09a413d445f86c214aa159c2b31f310bee1f483d902c1088e17d8389071e29c41118a7508be29b217dc09d00da14b422f82fa8a7316ec31081451fbd14de3038183012a45ea29aca8b152a29d41c48ff88a5f0f94204452d94ba0e2c551406d80da298a159c8850ede21fc40682b28a5714ac53486a51569126e1e785208847108c215849a87db10ac21381af07da014a295c6a10d462972176c1a305d9140e2818a148a53149c2a9852907220e3c501452994be0e4c5094495892a2842293c52707220e3c4c7452793460e4c4c845038726140a292c09d0722429404e45038722298a24ac39307222972233c4a91c110ace2338203087e0aca204c66d219d058e3d6860502c504662ce8a2d08121d8c1178105004615f408c43eb86120ccc11c83ea86070c0c34d8494886b129428184351e121c844a04247848e060c063826e8a4319d4311451d8a1221aa28dc0d100c914667218dcb05ad04f6096813d006114565788aeb0a862bba288cb4b0cc22d42287c5a10b3e29ea284c85b10961c5c37f8b3306821a0a282c71510dd13be5a18b4f0a862cca1e8c25703060f420ffc4ef150a1a84550406980d207fa262c87905461dbc59a84c50dc911e62de806108963be4881910703ba452c23c450392d2254c252803e8a032cfc5778245168513f622a803089eb2cfc5978543169513ce5478aff0112290a277c6a50d462c621c1c2fd070513b60c4869488ab018422a44e1809a2be2253c94b0a8a257207ac0f51c063c0223ac4a705fd01260248474872f0e5c2a2854f15d913561e0854689a71ab44fa44b5899e167c2f6904f09690d06599834115d5133e82686dc89931c2438383cc88ab)) (q (ReplayFast.packedGroup 6 0x394051889a852f123414b898e859f268c4da838b22790ad6281913c851f149c89e427791e226f448289b6809b013423e42378b3e0c12054c169046e02a4135839a80870f7c0214269988a042c89c420b889a375c25f82ff0e1a1abc66c820b2295099e80d809c84cb0d941b089be84b3001489e424b843a00c2124c0d702e60ef201acc13006a2e6a123c361051d08e604a81371f65034e06880d30d9905de22590e682a305440bb423588ea1a4a116c403078d08a6213842d16e104a606b81290891083e1b082588413025c1f18ea4840b08145368393143d08161c5838d140108061b98a1283e70d8482141d786c22b3a091c5730a7a048a0e3c98f0b52269a0ddc363133506362d582ee828b0c8c0a2406d94e201b206cc5fd03e5029605280d882c71a7c11a41618d423dfa0adc69b0e79002600480ea828b169c10240e38e46038a08ec30b04c9043e10a81d6808715dc02140ff880204e2077c30b021d03b62df842e81bf1344038822c817f1c1c10e8182817305a41f2820881571c8438f895c809f3d9449c40418e0e1c3c1aa803902ca091a006d0330019003e1b090c2801b00341f2800f1ed614e2010c70d028a3b32006c00f0082012c0278733001e00840208399073e003416d82d5234209247218f530496109c03d80ed017e01d2020c04f001e43fc055800d0e66010406f80748083013c01080ab0632003c87f804101720c1c76e8005188621fc44288210ede0fec1e780ef02b61c74784818d09ee3f4c19d809d07962b2a077c0ab009e003c87f80df87f616c41b680be8173003410040ab801e008416a91a105b60254399804f038e3d4c0068e430156160c03a80ec815702ac05c80bf0c4102e6398870f06ba14da055c2a902c20bec302862080430034007804f1dba001406f8395073e0e641d0802107460e9476f80ab063e047407f80b90e6616dc7ca842912a902ae33a845b0a42457404d8f4f0236042c7d9402181be0e841cc839f001a003c0278edd000a02ac08e80210173010407780b880430084007411d82c630240728e7a81bf0034007804f1dba001439980df0a7e02bc02080750171037e0dd8307001a003c0278edd000a1ccc29f8a8104ce06f402080b90bb2037c08e41bb809e003c0e3800d1dba00141fb81638082081c05c40df87160e3c1b289b4817f0fa41ec813902c502e65408715188606ec7264041839611ac11c82e4801b003c006804100970e947de4041801a0e641cf80b90096003c10d804f1dba092416a80df2042092c6fb842b084e010413c400d801e086c025804f1dba098c19b800d00832ce41b0809d04720e1a006c0b9001e098c1fd8f5f0fc2010419b871d000a1cdc43f888510421dbc002804f060e003c025821b093a1c743f082251dba0f3c1f483d90272056c784818d09ee13c408f84d9001a409c167816502ce02fc29b90bb06a21c4a0c6c4cf0dc610820adc74506420bac7e983f1073a1a6c581404191be20441548f5303720bec02082f303e102e6025800f0436013c76e8005037a056c38e80ef01720c1c10740ef95022ce41cb80ad07160c2c077415b8ad61cc40b4818700720662077c4230ab102e6540849d09c23c22025c3f7001f40cc76e804f001e0f94025839905da250c007c0b90096003c1d283a3060e0e641bd804f1dba00140ad854d0e3a03ba0adc04b001e0e941bd8a2d07320e540278edd000a19d4517831901361c34302832b06ee3b9c1ac8e3b08e102e6025800f07463b74022871d074a0dec02783990742001405c80ef16720edc11440ef945a155205cc675145e14848ae83c301361c34383860507d208747738dc10baa11c2007c04f01de012c007837b031a02ac05c86ad0e3a28b41cc83951dba1c541df91790a9e04fc7b4400f80960e64027800f02b6092629a82d482b7003c1bd80ef009e02ac76e800502b61cc40b482098c4200e63868038801f012c1cc839f009e3b7400782db05aa10441f6824a801f012c1bd80ef0e3a15040558a2d009e0e641ca8edd000a1c541ac82b502b60cac7c68209001e3da41b08a99013908260b4842b0c2608240d540ef80960dec0558a2d009e0e6476e80050e2a310c43f855b05b60b54774913f2042181c2ab80ec81571d8433a852122ba1bf41e1842504ed012e05583e50812188c17980ab07ca012c2a080ee8097001419480ab07ca1024621887f07f602ac1f28409040202ac10c83e506f6013c76e826905b60b54310870d0e0e0924060823100960ec43a58fde84d31c54134855a8653250c05542f386ea1882077cea7226e13fa055d03306f602ac179818d0e6601d40278a2d1dba001429f80b9065208041df80ef060e047411c8f4a81df0eac1188dc905b6468416a80ef1d42144c6b643298e6602e451683590a521764185811c85e70dec29f80ab009e15045168edd000a0ca418382f3066e067459c8397071a15641dbcb3906421a840264337a21a38047f9415b945a06740ad8b38865314fc1bd804f015628b476e80050756154c115819d1672056c16d82d51dee3d4c236415b86b202b41c9830b0ab102ae819815b06f6013c76e80050a7e310c442876f06520cdc1db80ab060e151c100c32d11be3d4c8078731070502ae0028edd009e0dec0ad853f01560b6c16a8f5306a63a9c1d580ef04023fba1dbc09d0722) (ReplayFast.packedGroup 6 0x224000832f0a42026c0b2805281f31d847de8011014e40d433a876101f229ac56682ef156e0dc450e40f9814e00440978029153e40d41c380f8825f116c33a836920e2427c3008efb06fe046c06b826b052903e605387490ece212c3db87dd1046227c06986a7201a13343a88a9316422c1c5258251024e0cd42ef905281a719d43b086f70dea0c5417a8295057d00a622d86750ec209f4301823b0d8a0a5415f80f8802319d43b084c720ae0f84014836f1cd21bd42218ed30e1a1c1c00880d31c7a07da053c6751f96029c8b4812e82c700dc3b0873b02fa0d5433a81590b82037403a908510423ef408bc58300ea053c0908c6b0ae2045c10a8c4681bb42b410c8fcb1df61c1c0b7408d86ee016a01bc08d01ba1cec0b18ad5152e2d444a1830b04a2016c8a781bd20ae0f841058af1169600dc5a741638e821d1c4a1805b229e06f482b83e104160f7a0a2c2510289023606e873b011a2b5454b8b510e320e3c128830b0d460ef46d187490a220a6c3eb87dd20ae237c1658b0f0bf2021c044811f14a208947d9408d8e7602340ff8a9d20ae0f84105416194d61a8c570408d811a1cec8c1903520ae19b4397816315c22b341778ab70b8205841908c0d1022237c84581b91439058e39d80dd230640d4336872f0312058c19083871022237c0dc908a82c7415c0b888930e92223443c882f0fae36743b78163130e262c59a8b450bde2c6426d8e45099a419472081f9095612c41784163a0ae058c5498b0704a20c2c16384af05361b9435386ab0b022d0a0b1d0570cda180439787250b82391426683950d4e1aac119865507e6101c13680d704560eac183816304a20b1c14d88df0b020d0427788aa82c72a14547854302c1023639d80dd02e2250c81a808d14d62b84566836715b62b0c177830b0b821f7c33086ad10c6228426d82e90f2e3eac3ad408da01a0cdc449888d105e36740468b57166a2d142f782f30b82133431688aa811b21e43b7808d15262cfc330829e811b212c80685c110c62a6c59784f504a2136c01f8127190a023206ec73b05820d540b1859f01ba0ce41af8ac281bb0e9439d83550582058c2d0817d06e60edc196835f213a2b6c55b80dd07250cb626989f5099a19841c842c186e61a8c1db4163865a058c160432d819a0c82160c075206a05f42e0884b0582415c1b98161065905f60be89e8865b2adc57f89d521122c1a160d00d07c60dcc33084bd1909058e16083e507e219747698473074a058c1b9866115b50b06190832d11be0e641e9838305823d4a1f8c3e3074b1cbc1d2852e87c70dcc1db830b07c62b3456d86ad1c1643721f1c71906be27a443189f4801302745348ac10012118207ac737110a1dbc07a434387c20f941a141b98372027a1efc3c907be167c59a8a8f16422cbc5758b33099a384c12243df87922a744258879113e216480690d5099a12f425d8b451526091457743db953a21e442c884b113e0f4c1e482b5099a14045494163953a1c6444687e310f22164425889f07924034266875115262d0c57785bf0b5a058a1ebc36115a50f1e20c836114d10f0e301827a86270d1434f808a847f167c1b08ac080ab1cec84f866920e2015411f825f06260d5205cc0b90ac206d215acb5715422a745ac835d079217fc7898af280db0ad489e81bd00d90b3e1a286a3059e06f414743bf86be2ada1dec30b0d46368c425829b10d6439435386ab0b022d3a1dbca6b06be26ca1d2c4df07490ec60028c431bd600143a186ad20aa1b8c1ca830704c509a62258268874b425c8544397988622143b7839720a90e76190838f05f226ca1cbc6ad072a43043734337871e0cdc54743938d5a43741c8cdd521c90e3638c88628487184c010423b8476090a1c4c61b0c3a015403b408d90961d247ab87d701190a7e185860e853306541a9426989d612442d7914b0b25085e397826882eb01d410b838d14a2268452181751495085e03a8af1139a2bac0ba8aee834f3f640d74189842e0a7a091c4fb0246069a07cc1890de9023643587c906160f6c37482cb185e02343c180f905310e1e60690a085830cb4397860905810dde274909a82eb167c26d87250b8205d21bac4b31c35033619680cd11be0e643978f5307050dce570835f13f50d5656a835f13dd03860708df085e30bc470d40e1864a1cac3ae8fbf1e4a19c4070417582ea06140bd8f830ae105d626d85e70ce621140ba90f6846f08dc54485a7140905be89c8e0d1e9a0d5c068816e85130a24070c0e12266411c89c40e186ae0d54070806482db0e840b68352850b01947d940f7850a124c07b8b94850b0a14139828b17410d8e28f8eb486bb422c39883d286630cc48b9421593be2ca410a8a4280bf11342d78cd90b2e1c24386871110da017c1ab423d85ae0b6c11e80f086b3212c7be889f16a22cac5a5406995e22bcc0348ae286a311441eb8506867721b4250405990da0164175433993de167c4ef4337871e0cec54d8a9715262a8435688a0865317cc556839114550c8e561838915d50c861908a6b07162ab2190c38f071229e218cc127062d0c1626d81f885430a8426642ff8d5a30da179c4db067200fa177cad5202e2b0a176c50f07f22a22175c5ad05d501262dc804908f50bae26f84a0846b3364226823485cb0d9445640e586c2242a051c395073e)))) (q (q (q (ReplayFast.packedGroup 6 0x11c047873710fe17043d781d31491023e2e08b44808f37441e48ae1206e31c2005c097011e002c26783c90e6e221c4248483027e011c89e400b9aca365465e8d7d1a9a07f428b848f061a002a04bc24700b5023e81a808f027e011c7848359097a038c25d408f896612b404780971ba20f246b5408f811e025e2e080970d36038c58e8ac703aa291a04bc08b1685023e6e883c9198e023c69b405f817204ea023c69b0a62293404e8127164900de00d825b07de025c06e400980d61cec03a80a7001200dc002807304ca310c356888521561dbc1018365139d00de51680a700ea160c81a814f019a05f419481210b82045c635881f104a3d246ce889318c6133436883728013000439d808d00d601d42c1814f07c202e40238121006e08240044047800a01cc13286ad1b3e16fc02f85af008d01ae240806a81bb01f48bd40d38e6204e40898030819f05ac03681f504dd01ae4a1806a81970e9c1d483531ea6028205cc60704aa1882054c70d2076033a035c0cd230616b405480590b5a0f940ae820d1f46052c17085571eda043424f82eb00d603447a6835281530f9460b84ff041a3e8c27140a783e60d52050c33d0699027e71680fd086d023638e872502f901b63988330806f01d40a785830242002403086030469004610d83fd0afa00dc11787630021015638e873710fa367489e859d06120ccc3b1839708ce2caa029c71d1e12150438a884b113e1ab417f8b2b2062141425485bf072a0c1c295404781ea022a021c1c7037610c4122845d138d00a672b80f280230044082831f073e0eba008c57d018207bc06f400186f60002007c22f0ace01ec091400987921b0c63740018002002401480090086003c2cf80110002153c398800502b2310c43f8821044e011c2a58312808f00143b083650e9a16c4147400f801e000401491788087000401481f2802300240078001002200a62b58053036a0032008c005068a081c03986a3227a0e3c1b282ce801f000476088770932003402185bb0346014477d84848013002483a8001001e0024053820f0ec200140238c4310fe216c008812f0e3a00a4069907b013a1a9c78483490bfe1a0c14d88df0656381c7af404786c20002004c00f000200241eb80471286083c12383b103ae415c2114047800200241eb8047041e00141b08a630d4601b2004c0090b42167c2d1800f00020d841a182011286083c11f83b1013d00260008047041e001402a845f20ae0f8438e873710fa36741b0808d0d46082c004408d94c229a486e8a6480ab0004023820f001e05c4002805506c2310c04688850ede028407581bd078d0286002830b01de0f2c374809d09520bdc29681bd0929027e557905715790236621887d1b3a298452f88e911d629a439090ab0b8239143b685c30d62374c6e881cf06e901561078258808f250c007c001000a1cec0f9800f188621fc44388211092011c03987610cea056422d801101ba00348bc85830ee63bec6dc859f18da089c499822109523cac6e98483184a3ef42e08185039a265a023c00f000a310c43e8d9d110a1dbc38e81f3068a1a8c0238ff91e1245e41f28055101e099202ad0af0bb62caa023c345001e00146218887109222143b7838f008e099482b836504ed011e351829e80871cc405c400180021cec02180a9008e0d5402a867502d215ac0da809a808f010c05480010e62011c0b4856b036a04bc01c8a2e808f010c054876100021cc439d83b70cea023478d8047156e028419088df06ba0b1404f40a18d4a40d444987b51f7a271450e81210112043a023c3b72212011c352835f13a9011e1c7845b0ec2032c7de89d5029e048405080471341032e38c8893104a04942a88fd5049e126a046c21909ba12642ae8efb04820712021c0010e7602340218354811b1674000873b0b3e0234065887715850236000873b008702340218053229d032e43b91088153000439d80a915aa2a5c5a883550e320e3c12883bd050e1442054c73b00021cc40548a6b15c2058418580cb156e12bc0b182f9064203e481a80b9894602e20b1cae1156e12bc535830b02c21cc4240903501f20c8460688df07320d748588a1d055e0bec301807d101e08ea07ccf2d10f219843b78adb034e1b92065c73b14d600043988ec120ae40d456d86610d5a4394435884b0642237c7a990b081531cec000871901f207fc0b181b902e205a417c856b036a0e74449874910f21ed43ee876f0152032c1128187035201bc09581830331032e1288719008a084c06581f7066a296418584af01de1b9432e86610d560a1c7868b5483ef28dc18c8ae281972cd457f811d148502a639d800101f2058c0dc871902e20e740ff82f911261d243ee88490ad605a4550819114f2032c1128187035201bc08f80a9062e2a6c14682fe819715ac0b48731008a084c06585e883731cec07c81ff0e3200041db838f06e60d7c185915310f23cb43b786610dca27d40d3c6a708b1058e240800081f31cec000805305821cec0008053076e0e3c82b871910f21dbc1b9835f0616134c45489f480a70f8482b873102d215ac01c81b50c4100de70e8283034d000639d80370002014c04680430022453a029c001006e1cec0ac801101ba453a000c0370ec21cec0b1867508b6029c008812f01f22ca45878ad5152e3ef452880a1024e) (ReplayFast.packedGroup 6 0x8940f3823d025613f2001c65d0e7600040038013044a3c3c23f90351ebe098c3a58307062200641c281af035a04dc0b3804102e6007402f800307b20f8408d820f0bde0bbc09c914f0042444c25c8811078614541e48b171f1500868a781e310560b640d8824d05360aa458b8f0b0a29007612a86191ea200c474b83ff0037113c1e64003800e06bc09b8041070a05c400081c300be0f641f0811b0272003400d84b90786000c1e48bcf0516342200dc2bb105600d412686c30792349413a8bce8033109c02f883b05a60d4c0cb81e680270004009872f0c0240cc336825500cd004e000873b000e004c00d9163003200741d091330042390c142809b082a1d2c8b040218096393a00dc01300020334003801b1c8610cc21580b901ba096c20a8dcb02a21d2c223401b8002004c39d8007003600740258001000e1cec009801b003a0e7c03a8583004202e41378278805302e416a807d01e10086000801b0e76160c03a861901f5007603a90351e1e023405380cd07560c4400e809905a612e4006805f078605f48a783c9162e0f3c2e090d505420c8a00ec3af0e960eac0f1882b05f9006e0098001000e16ec12183e50a7240ec05c815100f202a421681330062006c76283a1003a0774175401d8b76078c11e810105ae0d440f4401b875620ec169835310da078a00cc3e50042186a009c001000e004c1d38fbc8027004c1d48fbc8027087c753801303b61284384870d00c600a2009c2d71ea60d4c436806503c9002e30d860500d100267a991330701001e00080070cea07aa003c0010012004c0048601000e0004819880f04b60f6400e4009800e002400d802f0c0e057a004c009000e1cc40358001001605b400c8169008a0e6c065822b054e092200cc00700020024005806d02361cc4858816d1bca01ac030825b013a006428c8e1f01e20304015401980020024003800b02da1cc4858809d01423794036806b0236018412d80310802005487384e70c3602dc03b80570066063c21b8eb5003204541d5405780021b0c0038de5011e10fc004806b0a82015c04982d307560e541b182bd0b7e226c58b89f91e7a27d2049c06b029e001c0368731216205b40e080b280af053c0498056814308c473e82b90141023e04783c881670f544c883611341027600380010012002c036811b00d63794030825b002a00c4200845481270d94090408f80e61ab41324061829e002c006807d02420f243618c4d04e6314202bcb790316312a004c0070012000201bc0ff006500261f090570172002400a8177003b04e403b40158e1a1814069400984b600dc1cc805e800f00040038009002709548194009800e180439780010cda019c819400780d600040048007005e00741ec86050a66186c3108015010e004c16680470755004e004806b000e14cc1ec86050c360054043802f003a004c023c34f068e02d2009c0090002001c017801300160a5401688df0382005474b80b3075d00560008007005e004c005860507b200740168009002a011c078822d09f9011e000800707b200bc009800b001208ac302801500ae18841668295005a3a5c753804680af204485882a500ae113c1ff84c8808f07042504015852a024c05083531d2e05cc0cd8db707fe122c21b40138002001c1ec86050c42004c16883ba8027001c017802d003a237c1be400780d600248c680970002001c047800b008e0a54009801500d2197403080f100fa096c1668031076605943a5839b010e407c25040698c36188c383825b049501860008009000e01ac8c68097011e011c1cf83c3002a0e641ca800b206a01a403040879d9e0692034c20f0e3a1cdc43e8d9d06020d841334061a31a0ca41e48b17109621ac0308307010d018614a834d0766030c164874b08ae02f200ac01300020024003806b231a025c047804707320e7c1ca800b052a084c115809301ae0a6c07886031da601f400a865d04b604e403080b508a61c6c2cd846903621a9c034401380020024003806b231a025c047804700160a541f4811b02ca236c1cd809d00260fb4813861d203e0b341d980b38e961282009c00100d600248c68097000e023c023811b013a03c414d800b043a1c6c0b2839b11b60e641cf8395052a084c11583a3002a035c229859b01b211a40d88ee10d4e01a41498281189e34446898c8300263462034c069041e3812034c3291ca60de428a8068813b463404b808f0016087438d816511b60fa41e78399073e0e5413d84c3049e024c813811f203e027418380b301a2001406a40b3812e40d410782ef0a2a0ca458b80b281ab025c068873710fe208427b84cf1c09034681a832907922c5c262409d812605941cd834d07660b243a5859481270e8c050408fa31a40d400d825522c602e400684c30cba0fb415482ab08220ca41e48b1705b6212c183886b010f1b8c58c8b45063a2d42023c00b06a60594018811b04b6017a005cf5304de0304188834c800f00041f080b9000e0e841cf820b0b5e03c40498128800f00041f080b900d6002402f825b027200c402081650c360d5c1a9871b04e20eb47a98f4d1ea24454003874b11be034406a82dd05ae0eac20585d5010e002c7b681aa8017084c0b283531ea6098432e80f3020646340b88541085a068486c855f087e06c4005850d008e0f5c5a84047812e)) (q (ReplayFast.packedGroup 6 0x230a00ac0850106039c4c240138002032406280bb018e3e6c04080851f3a17541cd859a8013000439d8005800a0d941b088b0800b232c1af891e80073d94027869d130500060028003000218040ab8edc800b00040018edd0392095c00a81568007000476e81c91be2001409683d1000207240018df1000a04b40cf8edd0e5e095c336811b020e3b4c2018fbb046609b41ee803a800b000c00083251be2085c13581c90e5e083405a4003808200040018df31dba0c946f8813102de004c002872b0e361c1c08f80510c6e006439b88850ede050c0a382570066002401782b71502007400d82ed039612d4872401b95021cdc442876f10fe208400d8f08803b00143b180af05c6028a00dc583003621d41b289e713ca27840fd89ce80371b0c2678e051a6a0dac1b289c8802700040a38003000237cc31b8edd064a37c4098816f0e56006402883d1002500662a0807b00e9004e00080031be23b7402881310286095c004811b016e37cc76e825700660c946f8813102de1cac3838709049e18dc0e190ff005e453c2c186c307920adc0db85b1067635cc5b38cc31a6a12840ec81dd005633dc61381ed02f600f416183c480130dec23c400380460014009800100360974001845b0ec219d41e883ad005a04b41088395073e0e8415f86f504421a9c2a08e04800700c4000801900461c7400287150042004c00d8257049e047c0a3801d025a046408d8003002200240148b39009a02b408e819c80130c940044029950244f439b88850ede21fc42d882111021c5401a840d0772081421d846309ed007638e800504ae051c192833f041a00cc0148a8107d600741878439078201d4285838b00a500c601180050042004c000801b04ba095c0a3814107ce0f9401980030e3a00c42a0831a80632a0439b840d003a21fc442885b0ede0d940214023808200dc2a080210002051c00c80310026006c12e8257064a011c0018049025a06240c18023036602d438d804500130e6400484b703260d4a022c0e90089008e3b18023020a08bc1cf81ee80930f240a381ff0b8a095c10680330a16135430d80e90cba1474872400384ae051c3018003006600ba023c041006e00c400980010036095c00c83d9027a0dec03a40418026000400d825d04ae051c22d87610cea0f441d68211005a04b4088810d073e0e841cc8ddb041a0afc276810908e100de01080190062000400d8013006e095c0a38325008203a41cc800900660d4c001804680830dec0a385c504ba095c1928041025a06240c18003036602d438d8045073200241a980479e8a12da022c5c503fe0f240aa85090942227c3a583ad20a20842001c25d025a060c30d8257000613f2020c257049e051c192833f041a00cc2c180290c361b0c1e4865d16ce00aa01bc0210002051c00c8031003642040098257023e0f3c1ec8617023604f40858033005203a436183c906f607fc2e28583054613cc61340318002051c00c801b04ae004c0a0803301d204d412e80b7006100ce192839900120e0a018c0010036095c009814922d20064010825d07ce426c09a83d1028e0ed40a0820d07ca42041278059063610b420d843309fa0f24361803100562d845af8b5b16ca036c0bf846480570f6c015403187921b0c5b18d7107b60ad41de8190805f00a428d82b08043004c000801b04ba095c00c814707c200840178031006500d654684888067097412b8147064a0cfc106814d06de1c740028da1102201d40148737110a00743b7874307ea12d48728236805f00841f080130002006c12e82570032051c0178031825a05e409e83d1031209a2017c3e104ba0c9419f820d029a0dbc30d865d04ae093c0a38da11022160c03a805b02ea00a436183c916ce0f7c015c2b5077a2a5a014c2b104760b7a010c3e10026000400d825d04ae051c0a4844b009100761b28303052e3c2200dcedd0001006600080130e560294192918d0511004e6f8800080171ab417f80ed21a9001e383803880030dec00040038cda214433a822d1cda11a2000c0010006002c00382870025001e001800b02d21cc400080070cda15ac01c80190172188489a825b006d00662b5842b030d002e00180010016458c0df80130c020e22009d1630026188c30d825b0029004e1f483d9019e046a005c0010e76029c00180070cda19d4009900b0172002c12d861500320b9c2d884e502be443c20090e708aa10fc227808f0d8605cc00d818f0b1e027c0f0401b8a8210cc216801b06e600742578bc90522353200ec3bf13a9006e03982651e02022a00cc25b01720264114902b082e00cc0b583bb0061002e02f83990015004e001861307d20f640af400b8172188406e80950029000e0008007002608940018601101e19b400d81f08007001c00982250002000c8b180192266002c08d801b825605948134019a2c6098c17a80b10015000e00380130002000c037842b0172006489980bf008e0004001801300de10ac05c8007003244cc05f8071073e0e8406b841f044a021c1cd812b003600c200cc0b9044a3d7c131805f0e963fcc169829903cd000e00380030096001c00982250002000c11c8019070a06b40c1834f06960d1c07b8255016900660008007002608941d9874b000608e41d0839f084e106c05c802904de185400c8047034a0e6c0ee84a08033) (ReplayFast.packedGroup 4 0x17f4040881100fe005c041802700123d9c156825f00163024265800d127a24ac48f898511ce2404044829d04a23042005c0010192031405d80c71f36005c0138f6704be086415685fd01022044366800b1eb628bc11280910e0e00e433a800d032a0052005c4a504a6007c04b800b227a0d847b1400b9256247c4b488e712a6051448040098002020440880050bfa007c04280130ec615fc1178c090446002481a80e50156006c00e832700aa0fac25385450016253a00ecda10005006e286815b1e95004e00080c9018a020440885d50e763dac7ba85fd094a025c00980030b5e1f4200cc4f91319004e00f801301ca02ac784813f1e960d8480d90aa80272604194891f12d226341c689768013009400b81530192031c366807f0102247c4a983c91052239a002c0010012180458a8005064a1eb40008009162a001419289331be2005c0098c090b65004e58a8001000a032406280250baa460c7ba844480130004012800900261d8c604841d0889004e00480011f0a17f40648025018a02ec0638f9b064a0d6c8988395004e038476e80811022007c009801900360b9438e8365117a230c45988b70d3e11ba00dc98112562614480897712a61c8c1c5869f0d661c5c2cf8f688033000405d80171c3e17f404280831f2e185400a836501ce))) (q (q (ReplayFast.packedGroup 3 0x12944b4895300b603a401f4003800e000c00080090bfa032406386c908b1000e0008005000e00240018c09230617f400e822f0ec62c540408811003e002c00d9057056644f41b081d08017032406386c9004a005c0a9807f0102247c4c2898d11ce254c35588288013005c0138f6711a9000e00080c9018a17547ba8007162a000400484a5206a020440885fd003e025c0058c4310fe415c001855b227a46842868f4b060e0f2a005c91f12d2239c00c830512a500267b58000800f001400080c9018e031405d8f9b00121cc40b4800f000e0e6c7b581810b62009400b81530ad614ec0d5841f0826186a004c001000a) (ReplayFast.packedGroup 2 0x25dc24389528013415c33685fd0192031c05d80850d920c7c26b9001081e0172003c0031be2047c00281df231a37cc0008f1f003e032406380c501760214013808108823e6c25285d50bfa3e1400386750b360e6c0ca8197179a09fc6914007894a007c0128017004e23fc00380ab06da0df42ce8028800f)) (q (ReplayFast.packedGroup 1 0x1c0018df1023e00140ef918d1be6000478f8325003e12947c2893320ae13642608a2d06da1d2c4078009001610d421e8c430ee2089a005c4a512d2) (ReplayFast.packedGroup 0 0x28007000600047c2818d0021001e0028007050e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26447 : (runProg 6 (evenMask 217) (s26447,get4 s26447 0) p26447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 54] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h84 h91 h94 h96 h100 h109 h114 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s26447 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z4926,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1793 100),Z6920,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 (R u114 Z2535 114) 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5264,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u7 Z1981 7),Z7200,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2740 u61 61)⟩,⟨⟨Z386,Z4248,Z386,Z386⟩,⟨(R u71 Z1172 71),Z5718,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u122 122),Z7499,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2945 57)⟩,⟨⟨Z555,Z4704,Z555,Z555⟩,⟨(R (R Z1495 u94 94) u125 125),Z6760,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2288 100),Z7828,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z790 96),Z4969,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1855 100),Z7025,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨⟨Z297,Z3883,Z297,Z297⟩,⟨Z1046,Z5310,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z7261,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z2786 62)⟩,⟨⟨Z452,Z4384,Z452,Z452⟩,⟨Z1235,Z5759,Z1235,Z1235⟩,⟨Z2220,Z7627,Z2220,Z2220⟩,(R u57 Z3021 57)⟩,⟨⟨Z585,Z4749,Z585,Z585⟩,⟨(R u96 (R u91 Z1585 91) 96),Z6807,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,(R u62 Z2362 62),Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z5018,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1893 u45 45),Z7069,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2646⟩,⟨⟨(R u71 Z321 71),Z4031,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5379,Z1082,Z1082⟩,⟨(R u100 Z2061 100),Z7288,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2863⟩,⟨⟨Z482,Z4556,Z482,Z482⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5811,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2242,Z7715,Z2242,Z2242⟩,(R u62 Z3189 62)⟩,⟨⟨Z646,Z4795,Z646,Z646⟩,⟨(R u65 Z1692 65),Z6866,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2407 63),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3808,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5199,Z917,Z917⟩,⟨Z1931,Z7161,Z1931,Z1931⟩,(R u20 Z2673 20)⟩,⟨⟨(R u7 Z339 7),Z4104,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5415,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z7392,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2899 u64 64)⟩,⟨⟨(R Z518 u27 27),Z4608,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6229,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2272,Z7788,Z2272,Z2272⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R Z701 u94 94),Z4869,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z6890,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,Z2463,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),Z4933,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1799 100),Z6934,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u121 Z2544 121)⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u20 Z983 20),Z5270,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1990 7),Z7233,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u1 Z398 1),Z4278,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1189 20),Z5733,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2189,Z7563,Z2189,Z2189⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z560 28),Z4722,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1507 62),Z6779,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u109 Z2326 109),Z7832,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z800 96),Z4976,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1859 100),Z7038,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2620⟩,⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,Z5336,Z1054,Z1054⟩,⟨Z2030,Z7267,Z2030,Z2030⟩,Z2826⟩,⟨⟨Z461,Z4414,Z461,Z461⟩,⟨(R u121 Z1270 121),Z5772,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z7641,Z2226,Z2226⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z595 u92 92),Z4774,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1652 96),Z6814,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u62 Z2368 62),Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z5026,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u109 Z1899 109),Z7080,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2655⟩,⟨⟨(R u71 Z326 71),Z4042,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1101,Z5386,Z1101,Z1101⟩,⟨(R u100 Z2069 100),Z7292,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z2875 u127 127)⟩,⟨⟨Z486,Z4571,Z486,Z486⟩,⟨(R u91 Z1381 91),Z5844,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2248,Z7723,Z2248,Z2248⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z655,Z4816,Z655,Z655⟩,⟨(R u65 Z1703 65),Z6877,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u109 Z2429 109),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3826,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z954 91),Z5205,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1946,Z7166,Z1946,Z1946⟩,(R u114 Z2693 114)⟩,⟨⟨(R u7 Z343 7),Z4189,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5548,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z7412,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u91 Z529 91),Z4616,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1447,Z6713,Z1447,Z1447⟩,⟨(R u100 Z2276 100),Z7793,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3326⟩,⟨⟨Z705,Z4874,Z705,Z705⟩,⟨(R u114 (R u100 Z1754 100) 114),Z6895,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,(R Z2478 u64 64),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3677,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),Z4941,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1847 100),Z6947,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u121 Z2551 121)⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R u28 (R u20 Z987 20) 28),Z5278,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u7 Z1996 7),Z7240,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2764⟩,⟨⟨(R u65 Z422 65),Z4294,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1210 96),Z5743,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z7581,Z2198,Z2198⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z566 28),Z4735,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1519 62),Z6789,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2339 109),Z7844,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z806,Z5007,Z806,Z806⟩,⟨(R u100 Z1863 100),Z7051,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2632⟩,⟨⟨(R u7 Z312 7),Z3988,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1070,Z5366,Z1070,Z1070⟩,⟨Z2045,Z7277,Z2045,Z2045⟩,(R u63 Z2834 63)⟩,⟨⟨Z472,Z4528,Z472,Z472⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5783,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2234,Z7680,Z2234,Z2234⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨Z599,Z4781,Z599,Z599⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6818,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R u126 (R u109 Z2384 109) 126),Z3454⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z875 20),Z5040,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1909,Z7106,Z1909,Z1909⟩,Z2659⟩,⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5399,Z1108,Z1108⟩,⟨(R u100 Z2074 100),Z7303,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2881⟩,⟨⟨Z490,Z4582,Z490,Z490⟩,⟨(R u91 Z1387 91),Z5850,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2255,Z7728,Z2255,Z2255⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z674,Z4854,Z674,Z674⟩,⟨(R Z1734 u36 36),Z6881,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u109 Z2438 109),Z3530⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3830,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z971 20),Z5228,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1952,Z7171,Z1952,Z1952⟩,(R u100 Z2700 100)⟩,⟨⟨(R u71 Z363 71),Z4210,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5570,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2157,Z7477,Z2157,Z2157⟩,Z2914⟩,⟨⟨Z546,Z4662,Z546,Z546⟩,⟨Z1458,Z6732,Z1458,Z1458⟩,⟨Z2280,Z7811,Z2280,Z2280⟩,Z3337⟩,⟨⟨(R u7 Z714 7),Z4894,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u114 Z1758 114),Z6899,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2501,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),Z4948,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1851 100),Z6980,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u114 Z2602 114)⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨(R u20 Z993 20),Z5304,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u71 Z2012 71),Z7245,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z430 65),Z4300,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1223 96),Z5750,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2210,Z7585,Z2210,Z2210⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z577,Z4744,Z577,Z577⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6801,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7850,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z828 1),Z5012,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1867 100),Z7062,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2640⟩,⟨⟨(R u7 Z317 7),Z4014,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1075,Z5373,Z1075,Z1075⟩,⟨(R Z2053 u36 36),Z7284,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2854⟩,⟨⟨Z478,Z4544,Z478,Z478⟩,⟨(R u28 Z1291 28),Z5799,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2238,Z7701,Z2238,Z2238⟩,(R Z3118 u122 122)⟩,⟨⟨Z631,Z4789,Z631,Z631⟩,⟨(R u1 Z1666 1),Z6836,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2391 126),Z3469⟩⟩,⟨⟨⟨Z88,Z3801,Z88,Z88⟩,⟨(R u114 Z908 114),Z5054,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1924,Z7146,Z1924,Z1924⟩,Z2663⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,⟨(R (R Z1127 u94 94) u118 118),Z5409,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z7373,Z2083,Z2083⟩,Z2888⟩,⟨⟨Z500,Z4602,Z500,Z500⟩,⟨(R (R u91 Z1391 91) u92 92),Z5869,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R Z2267 u36 36),Z7777,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 Z3301 126)⟩,⟨⟨Z679,Z4861,Z679,Z679⟩,⟨(R u114 (R u100 Z1741 100) 114),Z6886,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,Z2455,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5233,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z1974 u118 118),Z7187,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u100 Z2709 100)⟩,⟨⟨(R u71 Z367 71),Z4228,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z5712,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2169,Z7488,Z2169,Z2169⟩,(R Z2927 u118 118)⟩,⟨⟨Z551,Z4695,Z551,Z551⟩,⟨(R Z1471 u61 61),Z6747,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2284,Z7824,Z2284,Z2284⟩,Z3353⟩,⟨⟨(R u7 Z722 7),Z4899,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),Z6912,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2505,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),Z4927,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1794 100),Z6926,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 (R u114 Z2538 114) 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z980 20),Z5265,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1984 7),Z7216,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2741 u61 61)⟩,⟨⟨Z387,Z4260,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5721,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2186 u122 122),Z7510,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z556 28),Z4712,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6761,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2291,Z7829,Z2291,Z2291⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z794 96),Z4972,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1856 100),Z7029,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨⟨Z298,Z3884,Z298,Z298⟩,⟨Z1049,Z5329,Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z7263,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z2787 62)⟩,⟨⟨Z453,Z4388,Z453,Z453⟩,⟨(R u57 Z1242 57),Z5769,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z7628,Z2222,Z2222⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z590,Z4768,Z590,Z590⟩,⟨(R u96 Z1640 96),Z6811,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u62 Z2364 62),Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z7070,Z1894,Z1894⟩,Z2649⟩,⟨⟨(R u71 Z322 71),Z4036,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1084,Z5380,Z1084,Z1084⟩,⟨(R u100 Z2062 100),Z7289,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R Z2872 u127 127)⟩,⟨⟨Z483,Z4562,Z483,Z483⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5812,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2243,Z7716,Z2243,Z2243⟩,(R u62 Z3191 62)⟩,⟨⟨Z652,Z4796,Z652,Z652⟩,⟨(R u65 Z1694 65),Z6867,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2409 63),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3809,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z921 20),Z5201,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1936,Z7163,Z1936,Z1936⟩,(R u20 Z2675 20)⟩,⟨⟨(R u7 Z340 7),Z4112,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5540,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z7393,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2900 u64 64)⟩,⟨⟨(R Z519 u27 27),Z4610,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1410 28),Z6625,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2273 100),Z7789,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R Z702 u94 94),Z4871,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1751 100),Z6892,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2472,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),Z4934,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,Z6940,Z1817,Z1817⟩,(R u121 Z2547 121)⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨(R u28 (R u20 Z984 20) 28),Z5273,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u7 Z1992 7),Z7236,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2757⟩,⟨⟨(R u65 Z415 65),Z4280,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1195 20),Z5734,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2190,Z7571,Z2190,Z2190⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z563 28),Z4723,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1509 62),Z6780,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2332 109),Z7835,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z801 96),Z4977,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1860 100),Z7042,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2623⟩,⟨⟨(R u7 Z306 7),Z3967,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1056,Z5337,Z1056,Z1056⟩,⟨Z2032,Z7271,Z2032,Z2032⟩,(R u63 Z2827 63)⟩,⟨⟨Z467,Z4416,Z467,Z467⟩,⟨(R u121 Z1271 121),Z5779,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z7671,Z2228,Z2228⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R Z596 u92 92),Z4775,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6815,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u126 (R u109 Z2377 109) 126),Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z5027,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1902 109),Z7081,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2656⟩,⟨⟨(R u71 Z327 71),Z4044,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1102,Z5387,Z1102,Z1102⟩,⟨Z2070,Z7294,Z2070,Z2070⟩,(R Z2876 u127 127)⟩,⟨⟨Z487,Z4572,Z487,Z487⟩,⟨(R u91 Z1384 91),Z5845,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2249,Z7725,Z2249,Z2249⟩,(R u126 Z3202 126)⟩,⟨⟨Z657,Z4817,Z657,Z657⟩,⟨(R u65 Z1704 65),Z6878,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u109 Z2431 109),Z3519⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R u91 Z958 91),Z5206,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1948,Z7167,Z1948,Z1948⟩,(R u114 Z2694 114)⟩,⟨⟨(R u7 Z344 7),Z4191,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5549,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7430,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z2910⟩,⟨⟨(R u91 Z535 91),Z4654,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1449,Z6715,Z1449,Z1449⟩,⟨(R u100 Z2277 100),Z7795,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3328⟩,⟨⟨(R u7 Z707 7),Z4884,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1755 114),Z6896,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R Z2480 u64 64),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,Z4942,Z758,Z758⟩,⟨(R u100 Z1848 100),Z6955,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u114 Z2589 114)⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨(R u28 (R u20 Z988 20) 28),Z5283,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u7 Z1997 7),Z7241,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4295,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,Z5744,Z1212,Z1212⟩,⟨Z2200,Z7582,Z2200,Z2200⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z573,Z4737,Z573,Z573⟩,⟨(R u62 Z1520 62),Z6790,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7845,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨(R u1 Z814 1),Z5008,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1864 100),Z7052,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2633⟩,⟨⟨(R u7 Z314 7),Z3996,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,Z5369,Z1072,Z1072⟩,⟨Z2050,Z7278,Z2050,Z2050⟩,(R u63 Z2836 63)⟩,⟨⟨Z473,Z4535,Z473,Z473⟩,⟨(R u121 Z1279 121),Z5784,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z7683,Z2235,Z2235⟩,Z3071⟩,⟨⟨(R Z621 u45 45),Z4782,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6822,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,(R u126 Z2386 126),Z3455⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z895,Z5047,Z895,Z895⟩,⟨(R u109 Z1911 109),Z7123,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2660⟩,⟨⟨(R u71 Z331 71),Z4080,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5400,Z1114,Z1114⟩,⟨(R u100 Z2075 100),Z7305,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2882⟩,⟨⟨Z491,Z4584,Z491,Z491⟩,⟨(R (R u91 Z1388 91) u92 92),Z5863,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2258,Z7729,Z2258,Z2258⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z676,Z4855,Z676,Z676⟩,⟨(R (R Z1735 u36 36) u50 50),Z6883,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u109 Z2440 109),Z3531⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3831,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5230,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1957,Z7177,Z1957,Z1957⟩,(R u114 Z2703 114)⟩,⟨⟨(R u71 Z364 71),Z4212,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z5584,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,Z7481,Z2159,Z2159⟩,Z2924⟩,⟨⟨Z547,Z4664,Z547,Z547⟩,⟨Z1461,Z6733,Z1461,Z1461⟩,⟨Z2281,Z7814,Z2281,Z2281⟩,Z3341⟩,⟨⟨(R u7 Z716 7),Z4895,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6900,Z1765,Z1765⟩,Z2502,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z4949,Z780,Z780⟩,⟨(R u100 Z1852 100),Z6990,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨⟨Z294,Z3880,Z294,Z294⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z7246,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z2774 62)⟩,⟨⟨(R u65 Z431 65),Z4304,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5754,Z1224,Z1224⟩,⟨Z2212,Z7586,Z2212,Z2212⟩,Z3018⟩,⟨⟨Z579,Z4746,Z579,Z579⟩,⟨(R u96 Z1581 96),Z6802,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7851,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3755,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z5014,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1869 100),Z7064,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2643⟩,⟨⟨(R u71 Z318 71),Z4022,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5375,Z1076,Z1076⟩,⟨(R Z2055 u36 36),Z7285,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2855⟩,⟨⟨Z479,Z4546,Z479,Z479⟩,⟨(R u28 Z1300 28),Z5800,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2239,Z7702,Z2239,Z2239⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨(R u109 Z632 109),Z4790,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1672 1),Z6837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2393 126),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z909 114),Z5194,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1925,Z7149,Z1925,Z1925⟩,Z2664⟩,⟨⟨(R u7 Z335 7),Z4094,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5410,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),Z7379,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2890⟩,⟨⟨(R Z514 u27 27),Z4603,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R u91 Z1392 91) u92 92),Z6025,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2269,Z7780,Z2269,Z2269⟩,(R u126 Z3302 126)⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨(R u114 Z1744 114),Z6887,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2456,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z976 20),Z5258,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1975 u118 118),Z7197,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2719⟩,⟨⟨(R u71 Z368 71),Z4235,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z5713,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z7490,Z2175,Z2175⟩,(R Z2928 u118 118)⟩,⟨⟨(R u28 Z552 28),Z4699,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1472 u61 61),Z6749,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u100 Z2285 100),Z7825,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3355⟩,⟨⟨(R u7 Z723 7),Z4901,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u36 36),Z6915,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2506,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4930,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1796 100),Z6928,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 (R u114 Z2541 114) 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5266,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u7 Z1986 7),Z7224,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2743 u61 61)⟩,⟨⟨(R u1 Z389 1),Z4274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5722,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u122 122),Z7518,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u28 Z558 28),Z4716,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6762,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 Z2323 109),Z7830,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z796 96),Z4974,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1857 100),Z7032,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2613⟩,⟨⟨(R u7 Z302 7),Z3885,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1051,Z5333,Z1051,Z1051⟩,⟨(R u71 Z2022 71),Z7264,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z2792 62)⟩,⟨⟨Z456,Z4403,Z456,Z456⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5770,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2223,Z7629,Z2223,Z2223⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4770,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1641 96),Z6812,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u62 Z2365 62),Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z5022,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1895 u45 45),Z7076,(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2651⟩,⟨⟨(R u71 Z324 71),Z4038,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,Z5383,Z1088,Z1088⟩,⟨(R u100 Z2067 100),Z7290,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R Z2873 u127 127)⟩,⟨⟨Z484,Z4564,Z484,Z484⟩,⟨(R u91 Z1378 91),Z5814,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2245,Z7717,Z2245,Z2245⟩,(R u62 Z3192 62)⟩,⟨⟨Z653,Z4797,Z653,Z653⟩,⟨(R u65 Z1695 65),Z6872,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2423 u45 45),Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z924 20),Z5203,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1937,Z7164,Z1937,Z1937⟩,(R u20 Z2684 20)⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5542,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7398,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u91 Z522 91),Z4612,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u28 (R u20 Z1414 20) 28),Z6685,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2274,Z7790,Z2274,Z2274⟩,Z3319⟩,⟨⟨(R Z703 u94 94),Z4872,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z6893,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,(R Z2475 u64 64),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),Z4935,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1845 100),Z6942,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 Z2548 121)⟩,⟨⟨Z269,Z3873,Z269,Z269⟩,⟨(R u28 (R u20 Z985 20) 28),Z5274,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u7 Z1993 7),Z7237,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2758⟩,⟨⟨(R u65 Z418 65),Z4286,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1201 20),Z5735,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2194,Z7576,Z2194,Z2194⟩,(R u121 Z2961 121)⟩,⟨⟨Z564,Z4724,Z564,Z564⟩,⟨(R u62 Z1510 62),Z6782,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2334 109),Z7838,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,Z5002,Z802,Z802⟩,⟨(R u100 Z1861 100),Z7048,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2625⟩,⟨⟨(R u7 Z309 7),Z3984,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1058,Z5338,Z1058,Z1058⟩,⟨Z2038,Z7273,Z2038,Z2038⟩,(R u63 Z2830 63)⟩,⟨⟨Z469,Z4516,Z469,Z469⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5780,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2232,Z7672,Z2232,Z2232⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z597 u92 92),Z4777,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6816,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R u126 (R u109 Z2380 109) 126),Z3451⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z5038,Z859,Z859⟩,⟨(R u109 Z1905 109),Z7094,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2657⟩,⟨⟨(R u71 Z328 71),Z4056,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5388,Z1103,Z1103⟩,⟨Z2072,Z7295,Z2072,Z2072⟩,(R Z2877 u127 127)⟩,⟨⟨Z488,Z4576,Z488,Z488⟩,⟨(R u91 Z1385 91),Z5847,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2252,Z7726,Z2252,Z2252⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z663,Z4824,Z663,Z663⟩,⟨Z1706,Z6879,Z1706,Z1706⟩,Z2432,Z3522⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3828,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z961 91),Z5224,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1949,Z7168,Z1949,Z1949⟩,(R u114 (R u100 Z2695 100) 114)⟩,⟨⟨(R u71 Z361 71),Z4192,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5552,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7442,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z2911⟩,⟨⟨(R u91 Z538 91),Z4655,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1452,Z6716,Z1452,Z1452⟩,⟨Z2278,Z7804,Z2278,Z2278⟩,Z3333⟩,⟨⟨(R u7 Z710 7),Z4886,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,Z6897,Z1756,Z1756⟩,Z2485,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z771,Z4945,Z771,Z771⟩,⟨(R u100 Z1849 100),Z6957,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u114 Z2590 114)⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R u20 Z989 20),Z5294,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2007 71),Z7243,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u65 Z427 65),Z4296,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1217 96),Z5747,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2204,Z7583,Z2204,Z2204⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z574,Z4740,Z574,Z574⟩,⟨Z1553,Z6793,Z1553,Z1553⟩,⟨(R (R u109 Z2344 109) u125 125),Z7847,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z5009,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1865 100),Z7055,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2634⟩,⟨⟨(R u7 Z315 7),Z4010,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1073,Z5370,Z1073,Z1073⟩,⟨(R Z2051 u36 36),Z7281,(R Z2051 u36 36),(R Z2051 u36 36)⟩,Z2848⟩,⟨⟨Z476,Z4536,Z476,Z476⟩,⟨(R u121 Z1280 121),Z5786,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z7684,Z2236,Z2236⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z625 u45 45),Z4785,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1659,Z6827,Z1659,Z1659⟩,(R u126 Z2388 126),Z3456⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 Z897 114),Z5048,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u109 Z1914 109),Z7127,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2661⟩,⟨⟨(R u71 Z332 71),Z4084,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5401,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2076,Z7341,Z2076,Z2076⟩,Z2884⟩,⟨⟨Z492,Z4594,Z492,Z492⟩,⟨(R (R u91 Z1389 91) u92 92),Z5864,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2261,Z7731,Z2261,Z2261⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z677,Z4857,Z677,Z677⟩,⟨(R (R Z1736 u36 36) u50 50),Z6884,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R Z2452 u127 127),Z3533⟩⟩,⟨⟨⟨Z194,Z3833,Z194,Z194⟩,⟨(R u20 Z973 20),Z5231,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1971 u118 118),Z7183,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u114 (R u100 Z2704 100) 114)⟩,⟨⟨(R u71 Z365 71),Z4216,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z5708,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,Z7484,Z2161,Z2161⟩,(R Z2925 u118 118)⟩,⟨⟨(R u28 Z549 28),Z4666,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1464,Z6744,Z1464,Z1464⟩,⟨(R u100 Z2282 100),Z7821,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3351⟩,⟨⟨(R u7 Z719 7),Z4896,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,Z6909,Z1779,Z1779⟩,Z2503,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u32 32),Z4950,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1853 100),Z7017,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨⟨Z295,Z3881,Z295,Z295⟩,⟨Z1032,Z5307,Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z7247,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z2780 62)⟩,⟨⟨Z436,Z4306,Z436,Z436⟩,⟨(R u96 Z1228 96),Z5756,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2217,Z7615,Z2217,Z2217⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z581,Z4747,Z581,Z581⟩,⟨(R u96 Z1582 96),Z6804,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2348,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z5016,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1870 100),Z7066,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2644⟩,⟨⟨(R u71 Z319 71),Z4024,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5377,Z1077,Z1077⟩,⟨(R Z2056 u36 36),Z7286,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2857⟩,⟨⟨Z480,Z4548,Z480,Z480⟩,⟨Z1313,Z5808,Z1313,Z1313⟩,⟨Z2240,Z7709,Z2240,Z2240⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨(R u109 Z635 109),Z4792,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1677 1),Z6864,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u126 Z2394 126),Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z910 114),Z5197,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1926,Z7156,Z1926,Z1926⟩,Z2666⟩,⟨⟨(R u7 Z336 7),Z4096,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5412,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z7381,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2894⟩,⟨⟨Z515,Z4604,Z515,Z515⟩,⟨(R u91 Z1393 91),Z6029,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u100 Z2270 100),Z7785,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z683,Z4865,Z683,Z683⟩,⟨(R u114 Z1746 114),Z6888,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2459,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z977 20),Z5261,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1976 u118 118),Z7198,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2729⟩,⟨⟨(R u71 Z369 71),Z4240,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z5714,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z7496,Z2177,Z2177⟩,(R Z2930 u118 118)⟩,⟨⟨Z553,Z4702,Z553,Z553⟩,⟨Z1484,Z6751,Z1484,Z1484⟩,⟨(R u100 Z2286 100),Z7826,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3359⟩,⟨⟨(R u7 Z725 7),Z4921,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z6916,Z1791,Z1791⟩,Z2507,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3661,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z4932,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1797 100),Z6933,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 (R u114 Z2542 114) 121)⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u20 Z982 20),Z5268,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1987 7),Z7227,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2744 u61 61)⟩,⟨⟨(R u1 Z392 1),Z4276,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5723,Z1182,Z1182⟩,⟨(R Z2188 u122 122),Z7520,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨Z559,Z4721,Z559,Z559⟩,⟨(R (R Z1498 u94 94) u125 125),Z6764,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2325 109),Z7831,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z798 96),Z4975,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1858 100),Z7033,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2619⟩,⟨⟨(R u7 Z304 7),Z3939,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,Z5335,Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z7266,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2825⟩,⟨⟨Z459,Z4408,Z459,Z459⟩,⟨(R u121 Z1268 121),Z5771,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z7632,Z2224,Z2224⟩,(R u121 Z3046 121)⟩,⟨⟨Z594,Z4773,Z594,Z594⟩,⟨(R u96 Z1642 96),Z6813,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u62 Z2367 62),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z5024,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u45 45),Z7078,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2652⟩,⟨⟨(R u71 Z325 71),Z4040,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1098,Z5385,Z1098,Z1098⟩,⟨(R u100 Z2068 100),Z7291,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2874⟩,⟨⟨Z485,Z4570,Z485,Z485⟩,⟨(R u91 Z1379 91),Z5843,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2246,Z7721,Z2246,Z2246⟩,(R u62 Z3193 62)⟩,⟨⟨Z654,Z4815,Z654,Z654⟩,⟨(R u65 Z1698 65),Z6875,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u109 Z2428 109),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),Z5204,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1945,Z7165,Z1945,Z1945⟩,(R (R Z2687 u36 36) u50 50)⟩,⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5544,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z7400,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2903 u64 64)⟩,⟨⟨(R u91 Z525 91),Z4614,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),Z6697,(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨Z2275,Z7792,Z2275,Z2275⟩,Z3321⟩,⟨⟨(R Z704 u94 94),Z4873,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1753 100),Z6894,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2477 u64 64),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3675,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),Z4938,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1846 100),Z6944,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z2550 121)⟩,⟨⟨Z271,Z3874,Z271,Z271⟩,⟨(R u20 Z986 20),Z5275,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1995 7),Z7239,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2761⟩,⟨⟨(R u65 Z421 65),Z4288,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),Z5736,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,Z7577,Z2196,Z2196⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z565 28),Z4734,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1518 62),Z6788,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u109 Z2336 109),Z7843,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z803 96),Z5005,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1862 100),Z7049,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2629⟩,⟨⟨(R u7 Z310 7),Z3986,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1067,Z5363,Z1067,Z1067⟩,⟨Z2044,Z7276,Z2044,Z2044⟩,(R u63 Z2833 63)⟩,⟨⟨Z470,Z4520,Z470,Z470⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5781,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2233,Z7676,Z2233,Z2233⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z598 u92 92),Z4780,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6817,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R u126 (R u109 Z2382 109) 126),Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z5039,Z864,Z864⟩,⟨(R u109 Z1908 109),Z7096,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2658⟩,⟨⟨(R u71 Z329 71),Z4060,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨(R u100 Z2073 100),Z7301,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2878⟩,⟨⟨Z489,Z4580,Z489,Z489⟩,⟨(R u91 Z1386 91),Z5848,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2254,Z7727,Z2254,Z2254⟩,(R u63 Z3231 63)⟩,⟨⟨Z664,Z4850,Z664,Z664⟩,⟨Z1712,Z6880,Z1712,Z1712⟩,Z2434,Z3527⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3829,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z966 u84 84),Z5225,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1950,Z7169,Z1950,Z1950⟩,Z2697⟩,⟨⟨(R u71 Z362 71),Z4200,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5557,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z7472,Z2151,Z2151⟩,Z2913⟩,⟨⟨Z541,Z4656,Z541,Z541⟩,⟨Z1455,Z6731,Z1455,Z1455⟩,⟨(R u100 Z2279 100),Z7809,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3335⟩,⟨⟨(R u7 Z713 7),Z4887,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1757 114),Z6898,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2487,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z773,Z4947,Z773,Z773⟩,⟨(R u100 Z1850 100),Z6978,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u114 Z2596 114)⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨(R u28 (R u20 Z990 20) 28),Z5296,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u71 Z2010 71),Z7244,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u65 Z428 65),Z4298,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1222 96),Z5748,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2207,Z7584,Z2207,Z2207⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z576,Z4742,Z576,Z576⟩,⟨(R (R Z1574 u27 27) u32 32),Z6795,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7849,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1866 100),Z7056,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2635⟩,⟨⟨(R u7 Z316 7),Z4012,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1074,Z5371,Z1074,Z1074⟩,⟨(R Z2052 u36 36),Z7283,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2852⟩,⟨⟨Z477,Z4540,Z477,Z477⟩,⟨Z1288,Z5798,Z1288,Z1288⟩,⟨Z2237,Z7686,Z2237,Z2237⟩,(R Z3092 u64 64)⟩,⟨⟨(R u109 Z629 109),Z4788,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1663 1),Z6835,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2390 126),Z3458⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨(R u114 Z899 114),Z5051,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1920,Z7140,Z1920,Z1920⟩,Z2662⟩,⟨⟨(R u71 Z333 71),Z4086,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5408,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2080,Z7351,Z2080,Z2080⟩,Z2885⟩,⟨⟨Z493,Z4596,Z493,Z493⟩,⟨(R (R u91 Z1390 91) u92 92),Z5866,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R Z2264 u36 36),Z7771,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z678,Z4859,Z678,Z678⟩,⟨(R u100 Z1740 100),Z6885,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2454,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z974 20),Z5232,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1973 u118 118),Z7186,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u114 (R u100 Z2706 100) 114)⟩,⟨⟨(R u71 Z366 71),Z4220,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z5710,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2162,Z7485,Z2162,Z2162⟩,(R Z2926 u118 118)⟩,⟨⟨Z550,Z4668,Z550,Z550⟩,⟨(R Z1470 u61 61),Z6745,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u100 Z2283 100),Z7823,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3352⟩,⟨⟨(R u7 Z720 7),Z4898,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),Z6911,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2504,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z787 96),Z4968,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1854 100),Z7020,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R u114 Z2610 114) u122 122)⟩,⟨⟨Z296,Z3882,Z296,Z296⟩,⟨Z1044,Z5308,Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z7260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z2781 62)⟩,⟨⟨Z440,Z4308,Z440,Z440⟩,⟨(R Z1231 u84 84),Z5758,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2219,Z7621,Z2219,Z2219⟩,(R u57 Z3020 57)⟩,⟨⟨Z583,Z4748,Z583,Z583⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6806,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R u62 Z2360 62),Z3428⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z5017,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z7067,Z1871,Z1871⟩,Z2645⟩,⟨⟨(R u71 Z320 71),Z4030,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5378,Z1079,Z1079⟩,⟨(R u100 Z2057 100),Z7287,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2858⟩,⟨⟨Z481,Z4554,Z481,Z481⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5809,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2241,Z7714,Z2241,Z2241⟩,(R (R Z3123 u92 92) u122 122)⟩,⟨⟨(R u109 Z644 109),Z4794,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1689 65),Z6865,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2401,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z911 u84 84),Z5198,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1928,Z7158,Z1928,Z1928⟩,Z2671⟩,⟨⟨(R u7 Z338 7),Z4103,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),Z5413,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7390,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z2897⟩,⟨⟨(R Z517 u27 27),Z4606,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z6097,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2271,Z7787,Z2271,Z2271⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z699 u94 94),Z4866,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1749 100),Z6889,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2461,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5263,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1977,Z7199,Z1977,Z1977⟩,Z2735⟩,⟨⟨(R u71 Z370 71),Z4244,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z5715,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u122 122),Z7497,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z554 28),Z4703,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1487,Z6759,Z1487,Z1487⟩,⟨Z2287,Z7827,Z2287,Z2287⟩,Z3372⟩,⟨⟨(R u71 Z733 71),Z4923,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1792 100),Z6919,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u57 Z2518 57),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26447 ok26447)
