import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s23801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105565196386356) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 8486367063997741006900) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 6272586616372495335436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 131407411994799)) (node (node (lf 42333143932933) (lf 15704342628) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 8634085132875273601078) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 8781650068370359042084) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 10403111059) (lf 8634040082585348653084) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 8634058127770183745620) (lf 1499191) (lf 1499191)) (lf 1558295504352788506) (lf 3211591)) (node (node (lf 10805829783) (lf 819749696892747820) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 7674476113383164837896) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 3441023))) (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 8855392017465150701620) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 7969876222341210996748) (lf 5436465227) (lf 5436465227)) (lf 132507124760752)) (node (node (lf 385055) (lf 7084324429206577840156) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 7822338327135587500096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 8191246189211708604484) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 954862087049461892) (lf 9150638988642703196188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120606761) (lf 8634085150467459645526) (lf 8120606761) (lf 8120606761)) (lf 1679517) (lf 3473749)) (node (node (lf 123708011454621) (lf 918828888695078956) (lf 123708011454621) (lf 123708011454621)) (node (lf 112163408068740) (lf 7453178234893030866952) (lf 112163408068740) (lf 112163408068740)) (lf 1108016365720617126) (lf 1138788))) (node (node (node (lf 9463472261) (lf 116561923440716) (lf 9463472261) (lf 9463472261)) (node (lf 96768366002312) (lf 9150593965840568942644) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040714443) (lf 8191246162823429537812) (lf 16040714443) (lf 16040714443)) (lf 991349)) (node (node (lf 1695903) (lf 8855247889082935050268) (lf 1695903) (lf 1695903)) (node (lf 132503030800529) (lf 981890278594658368) (lf 132503030800529) (lf 132503030800529)) (lf 135804653068439) (lf 3195173)) (node (node (lf 85232590831888008332066826) (lf 9150449844055423057960) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 8634112174264247173210) (lf 4094124061) (lf 4094124061)) (lf 1008928926708908190) (lf 3424613)) (node (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 5973270597) (lf 7305793433487435923464) (lf 5973270597) (lf 5973270597)) (lf 925737) (lf 10469802012))) (node (node (node (lf 1630343) (lf 123159664394326) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 918834386253217846) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898670284) (lf 7969714100451206758426) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1117028512710705334)) (node (node (lf 11879456909) (lf 8265006121918684200988) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 8265123241897275113548) (lf 12550824099) (lf 12550824099)) (lf 66526963769429) (lf 3244337)) (node (node (lf 10478020865789331144716) (lf 9150666016837537234984) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105565600006302) (lf 9150639029324633423974) (lf 105565600006302) (lf 105565600006302)) (lf 15101206689) (lf 3424627)) (node (node (lf 99517145063557) (lf 8633895980591412068404) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973352457) (lf 5903624713299868942348) (lf 5973352457) (lf 5973352457)) (lf 129207784521898) (lf 131952670539816)))) (node (node (node (node (lf 155659) (lf 119858847760436) (lf 155659) (lf 155659)) (node (lf 8486322024707362447494) (lf 7896125296833490157620) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 42336231399437) (lf 7305631306099873546252) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913600174)) (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 1116992771199893558) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623812) (lf 7969876236634862157862) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227913)) (node (node (lf 14161240211) (lf 8855419025868775440412) (lf 14161240211) (lf 14161240211)) (node (lf 12282290327) (lf 1035944469373681748) (lf 12282290327) (lf 12282290327)) (lf 122610245066907) (lf 3342663)) (node (node (lf 14966579355) (lf 9150422824656682041388) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 7231790284410349322248) (lf 15235342531) (lf 15235342531)) (lf 61029808136231) (lf 10470121500))) (node (node (node (lf 1597579) (lf 126456320278586) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 963869283015376948) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 6272586620770541846548) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 1187979) (lf 8486276978811053899804) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 918839883811356736) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 7969930297422576746566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 10256777031044682629126) (lf 8264916056523206393896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1405189058732654632) (lf 1117010363385938006) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 6510338139) (lf 3490135)) (node (node (lf 1008911880453079184) (lf 954857685714108460) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6912925767) (lf 6125057697579801018376) (lf 6912925767) (lf 6912925767)) (lf 843877) (lf 16107233392))) (node (node (node (lf 10000375941) (lf 126457528238156) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1116991671688265780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 6272586621870053474326) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 1140957193) (lf 819740900799725596) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497287824) (lf 8634085138372831739968) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 9076798002144061571222) (lf 3227943)) (node (node (lf 120409073868947) (lf 9150503887250951602216) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094074925) (lf 1035951066443448416) (lf 4094074925) (lf 4094074925)) (lf 53332690018337) (lf 3342697)) (node (node (lf 29140078370853) (lf 9150593961442522431532) (lf 29140078370853) (lf 29140078370853)) (node (lf 663623) (lf 8191237149027105013768) (lf 663623) (lf 663623)) (lf 61030076604459) (lf 94569274638376))) (node (node (node (lf 756683911430455428) (lf 131955757547606) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672459788) (lf 8265096208204882935862) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1080987069898670224) (lf 7305793443383040573466) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2040054)) (node (node (lf 14026940553) (lf 918820092602056732) (lf 14026940553) (lf 14026940553)) (node (lf 3557187621) (lf 1035940071327170636) (lf 3557187621) (lf 3557187621)) (lf 136904298930391) (lf 3522869)) (node (node (lf 88521223348365) (lf 7822230229749414133804) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 666609718516678668) (lf 1581121) (lf 1581121)) (lf 6913040483) (lf 3187075)) (node (node (lf 810740302977712260) (lf 8043618184630142189620) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979623499) (lf 6493920523659648335884) (lf 58829979623499) (lf 58829979623499)) (lf 7584211047) (lf 105564659515436)))) (node (node (node (node (lf 548883) (lf 128654940913716) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 8486421107193269551156) (lf 2751782949) (lf 2751782949)) (node (lf 1495237412451287052) (lf 7231871351402665394188) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7584211025)) (node (node (lf 7526974222789667537028) (lf 6641584557038233780252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 8634031091878768312378) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 8191327237512327004198) (lf 119311307530389) (lf 119311307530389)) (lf 3260685)) (node (node (lf 99516339626131) (lf 8855446047466539712540) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362526773) (lf 9150621005030519259220) (lf 4362526773) (lf 4362526773)) (lf 1794261) (lf 3375437)) (node (node (lf 1318945) (lf 8043645201829859950636) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 5682272789415183171592) (lf 1613893) (lf 1613893)) (lf 135805726941383) (lf 12080701492))) (node (node (node (lf 7158066364012550996100) (lf 117660629778496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 335881) (lf 981883681524891700) (lf 335881) (lf 335881)) (node (lf 7449731143) (lf 7969714097152671875092) (lf 7449731143) (lf 7449731143)) (lf 13651122103079349665842)) (node (node (lf 1695889) (lf 7084360458003596869660) (lf 1695889) (lf 1695889)) (node (lf 106114751766697) (lf 8265096213702441074752) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110881943) (lf 8781650096957661364312) (lf 122610110881943) (lf 122610110881943)) (lf 3277083)) (node (node (lf 118209782145171) (lf 8043591156435308150824) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584825526706189451290) (lf 9150666042126304673878) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 105784551419033653416149022) (lf 3473755)) (node (node (lf 2885984291) (lf 8043744281021662281772) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 7231871349203642138632) (lf 127008023044291) (lf 127008023044291)) (lf 991335) (lf 98965107015732))) (node (node (node (lf 13221798021) (lf 119860995244116) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 9150639001836842729524) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901350691461298487312) (lf 7453367393773962166294) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 974903)) (node (node (lf 2214731785) (lf 8043618171436002656284) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 9150620994035402981440) (lf 3959873587) (lf 3959873587)) (lf 1777753) (lf 3162411)) (node (node (lf 1286173) (lf 9150548923247225389096) (lf 1286173) (lf 1286173)) (node (lf 12953542831) (lf 9150621011627589025888) (lf 12953542831) (lf 12953542831)) (lf 1585320401457315872) (lf 3457387)) (node (node (lf 55528894275589) (lf 1116987273641754668) (lf 55528894275589) (lf 55528894275589)) (node (lf 581641) (lf 7674755336560062316552) (lf 581641) (lf 581641)) (lf 1630361895557480490) (lf 105564391079976))) (node (node (node (lf 221195) (lf 126458467762266) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 9150539923744552026166) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 7674593220167616217120) (lf 6107603027) (lf 6107603027)) (lf 25502318652)) (node (node (lf 7674638256168252833928) (lf 8043735265026314502172) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074901) (lf 9150621000632472748108) (lf 4094074901) (lf 4094074901)) (lf 136354006221012) (lf 3277113)) (node (node (lf 720662262378037388) (lf 810742497637990444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 792723702222815268) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 3416479)) (node (node (lf 56628540203047) (lf 8855274923874838855732) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 7674512144379207122956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449960495) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 8265096207105371308084) (lf 3288670247) (lf 3288670247)) (node (lf 13758980237) (lf 7674611223571009454092) (lf 13758980237) (lf 13758980237)) (lf 132507191877809)) (node (node (lf 253969) (lf 9150341751067296202780) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1080966172667314234) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 8191327243009885143088) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 117110136283269) (lf 1080949679992897564) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705079) (lf 8265123247394833252438) (lf 8120705079) (lf 8120705079)) (lf 1843405) (lf 3342673)) (node (node (lf 10625756967207516225552) (lf 8633941012189639344172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 7674521149379438624776) (lf 55531042086981) (lf 55531042086981)) (lf 1108016365720846534) (lf 14362402902))) (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 9150566944242804670516) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966989007) (lf 7674728321559367811092) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 1302663) (lf 8043591149838238384156) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 9150539929242110165056) (lf 132504104607917) (lf 132504104607917)) (lf 122609976631495) (lf 3244321)) (node (node (lf 963870386419851398) (lf 9150422822457658785832) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 102816283967642) (lf 1035947767908565082) (lf 102816283967642) (lf 102816283967642)) (lf 122610245099727) (lf 3408225)) (node (node (lf 12013838499) (lf 981879283478380588) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 7969741112153366380552) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 991333) (lf 98966515908636))) (node (node (node (lf 581639) (lf 128657088397396) (lf 581639) (lf 581639)) (node (lf 8633913990596238000266) (lf 7822338321638029361206) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353741) (lf 7674755344256643710998) (lf 132506252353741) (lf 132506252353741)) (lf 16712130743)) (node (node (lf 5436088337) (lf 7527136358968959959068) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 9150539935839179931724) (lf 12148170899) (lf 12148170899)) (lf 6510288983) (lf 3457325)) (node (node (lf 33537051025429) (lf 1080956277062664232) (lf 33537051025429) (lf 33537051025429)) (node (lf 12550856879) (lf 1117019159478976612) (lf 12550856879) (lf 12550856879)) (lf 123710025179297) (lf 3342703)) (node (node (lf 99517145063587) (lf 7822239241346715402292) (lf 99517145063587) (lf 99517145063587)) (node (lf 729157) (lf 8191327221019652587528) (lf 729157) (lf 729157)) (lf 129207851638955) (lf 119858042454056))) (node (node (node (lf 1269899) (lf 128657893703776) (lf 1269899) (lf 1269899)) (node (lf 96768634421388) (lf 981884781036519478) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 8191237164420267802660) (lf 14295916739) (lf 14295916739)) (lf 25636552798)) (node (node (lf 10134659219) (lf 8634031075386093895708) (lf 10134659219) (lf 10134659219)) (node (lf 12148162724) (lf 963886875201421396) (lf 12148162724) (lf 12148162724)) (lf 52232909840411) (lf 3522875)) (node (node (lf 6375612447) (lf 7527091331768779194412) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 5903588682303826657288) (lf 5570617411) (lf 5570617411)) (lf 1053968771877191842) (lf 3539325)) (node (node (lf 88859811120685952419553286) (lf 7896071253637961613364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 7231799293808627335180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507192090799) (lf 131952938975276))))) (node (node (node (node (node (lf 155653) (lf 112162266251316) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 8633941016587685855284) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 7453178237092054122508) (lf 1679437) (lf 1679437)) (lf 1080995317913796814)) (node (node (lf 42334217805837) (lf 16107044964) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 9150593966940080570422) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7305793449980110340134) (lf 14698569875) (lf 14698569875)) (lf 3416479)) (node (node (lf 12013723795) (lf 8265123215508996046876) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 9150566961834990714964) (lf 3691307031) (lf 3691307031)) (lf 14698569931) (lf 3227975)) (node (node (lf 1319071) (lf 8633895976193365557292) (lf 1319071) (lf 1319071)) (node (lf 15235326147) (lf 7969624018563054534664) (lf 15235326147) (lf 15235326147)) (lf 7449927751) (lf 3473791))) (node (node (node (lf 1597575) (lf 131953610063926) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 9150539922645040398388) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 8191291194421656813580) (lf 5436465223) (lf 5436465223)) (lf 16174940336)) (node (node (lf 647199) (lf 7527046286976412385308) (lf 647199) (lf 647199)) (node (lf 91882494649641645491159056) (lf 7896125303430559924288) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 47834326425623) (lf 7969930296323065118788) (lf 47834326425623) (lf 47834326425623)) (lf 3211543)) (node (node (lf 7822230220957683957892) (lf 6641602578033813061672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705065) (lf 9150593984532266614870) (lf 8120705065) (lf 8120705065)) (lf 1008926177527169180) (lf 3490133)) (node (node (lf 123708011454609) (lf 8486421102795223040044) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561454579844) (lf 7969687068957837836296) (lf 116561454579844) (lf 116561454579844)) (lf 9076870067985174806694) (lf 15436144742))) (node (node (node (lf 10000343173) (lf 117661435084876) (lf 10000343173) (lf 10000343173)) (node (lf 96768365985928) (lf 1035926877187637300) (lf 96768365985928) (lf 96768365985928)) (node (lf 14966972615) (lf 8191291198819703324692) (lf 14966972615) (lf 14966972615)) (lf 958565)) (node (node (lf 1695919) (lf 9150395794262824747036) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 8634058116775067467840) (lf 132504104607889) (lf 132504104607889)) (lf 135804116066455) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 7822338313941447966760) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575925) (lf 9150621008329054142554) (lf 4362575925) (lf 4362575925)) (lf 1008928926440472734) (lf 3457381)) (node (node (lf 12013887651) (lf 1008900881242652716) (lf 12013887651) (lf 12013887651)) (node (lf 581701) (lf 7453367386077380771848) (lf 581701) (lf 581701)) (lf 991273) (lf 126454307012636))) (node (node (node (lf 9740061023700435124228) (lf 14362116182) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 8633995060882726027318) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 7231871359099246788634) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2039929)) (node (node (lf 14026940557) (lf 864776897073512476) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 9150566957436944203852) (lf 12550824083) (lf 12550824083)) (lf 8120901717) (lf 3309873)) (node (node (lf 10478020867438799912972) (lf 6715425585324827770924) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 105565599940766) (lf 9150666050922397696102) (lf 105565599940766) (lf 105565599940766)) (lf 123709622460577) (lf 3506547)) (node (node (lf 99517413499013) (lf 9150404814656219037748) (lf 99517413499013) (lf 99517413499013)) (node (lf 663561) (lf 6051198665889813790732) (lf 663561) (lf 663561)) (lf 1071985919098699946) (lf 136350717116456)))) (node (node (node (node (lf 286731) (lf 123157382692916) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 8043699249423435006004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 7969714092754625363980) (lf 44535388872717) (lf 44535388872717)) (lf 1080995317645164718)) (node (node (lf 95118293049477) (lf 136355146301546) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 9150639002936354357302) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 7674737338654227218470) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 9150566931048665137180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388711) (lf 1053958868151599188) (lf 16577388711) (lf 16577388711)) (lf 122610245001371) (lf 3195211)) (node (node (lf 1302679) (lf 7527136367765052981292) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 7305577260705321746440) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 11275395112))) (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (node (lf 3288670217) (lf 8634040095779488186420) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 7969687075554907602964) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 1187975) (lf 8633850931400998748188) (lf 1187975) (lf 1187975)) (node (lf 106114751783081) (lf 8633995066380284166208) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311441748167) (lf 8191327255104513048646) (lf 119311441748167) (lf 119311441748167)) (lf 3326231)) (node (node (lf 10256777044238822162438) (lf 774711501595705384) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 8855473100950141190230) (lf 1531963) (lf 1531963)) (lf 53332690001999) (lf 3359067)) (node (node (lf 1008911880453062800) (lf 8486457131592242069548) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 8191093033839028895752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 6913040425) (lf 16644104312))) (node (node (node (lf 11074117765) (lf 131955086458956) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8855473082258443518004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223437) (lf 8191075027137100775446) (lf 6510223437) (lf 6510223437)) (lf 991351)) (node (node (lf 2214731789) (lf 8633895967397272535068) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 9150593972437638709312) (lf 1466419) (lf 1466419)) (lf 9076770979996205891734) (lf 3260711)) (node (node (lf 6862900449933387776138) (lf 954855486690852904) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074909) (lf 1053965465221365856) (lf 4094074909) (lf 4094074909)) (lf 53332689952801) (lf 3359083)) (node (node (lf 55528357437477) (lf 1035922479141126188) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436399625) (lf 7674737322161552801800) (lf 5436399625) (lf 5436399625)) (lf 1630363545429098570) (lf 98967321215016))) (node (node (node (lf 92368171745412) (lf 136353804124246) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318390292645) (lf 954863183272247350) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898653840) (lf 7969885237237047148570) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16712122584)) (node (node (lf 11879587985) (lf 8486421093999130017820) (lf 11879587985) (lf 11879587985)) (node (lf 3557187605) (lf 1053954470105088076) (lf 3557187605) (lf 3557187605)) (lf 136904298930389) (lf 3178809)) (node (node (lf 10805813397) (lf 7896017206044386557996) (lf 10805813397) (lf 10805813397)) (node (lf 4362477601) (lf 720652914045222924) (lf 4362477601) (lf 4362477601)) (lf 7181475939) (lf 3219847)) (node (node (lf 810742502000967812) (lf 8264979113515059462196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7449960551) (lf 112161729380396)))) (node (node (node (node (lf 548899) (lf 136351522422836) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 8633995059783214399540) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 7305658327697637818380) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 7584210993)) (node (node (lf 7527046280383705464964) (lf 7084306414808068325404) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433771) (lf 9150539925943575281722) (lf 1433771) (lf 1433771)) (node (lf 14295916741) (lf 7969876238833885413418) (lf 14295916741) (lf 14295916741)) (lf 3293453)) (node (node (lf 117110136283283) (lf 9150593952646429409308) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421737) (lf 8855491114249139077204) (lf 3691421737) (lf 3691421737)) (lf 1794253) (lf 3391821)) (node (node (lf 53330676293661) (lf 8265006130714777223212) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704884293) (lf 5903633718300100444168) (lf 5704884293) (lf 5704884293)) (lf 135805726941351) (lf 12214919222))) (node (node (node (lf 1089541) (lf 119859653066816) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 8486484157588052852788) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 7231862348601457147924) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 1302667) (lf 7527082315773431414812) (lf 1302667) (lf 1302667)) (node (lf 97318390276241) (lf 954868680830386240) (lf 97318390276241) (lf 97318390276241)) (lf 135804250415303) (lf 3326235)) (node (node (lf 819742003734659206) (lf 810740298614734888) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824107) (lf 1008926170010091610) (lf 12550824107) (lf 12550824107)) (lf 123710025195735) (lf 3490139)) (node (node (lf 2886000675) (lf 8265105209906579554348) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 7305658325498614562824) (lf 127008023109831) (lf 127008023109831)) (lf 843817) (lf 1053941277911760948))) (node (node (node (lf 73735) (lf 123159530176596) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 7822284278442500816950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 7674728322658879438870) (lf 123709085573325) (lf 123709085573325)) (lf 7986667575)) (node (node (lf 3288473609) (lf 8264979100320919928860) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 9150639008433912496192) (lf 12282405043) (lf 12282405043)) (lf 53332287348821) (lf 3195179)) (node (node (lf 18143888236565) (lf 9150566937645734903848) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953542815) (lf 9150639026026098540640) (lf 12953542815) (lf 12953542815)) (lf 1585320401457250336) (lf 3506539)) (node (node (lf 88253503491431971867082756) (lf 9150620983040286703660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352517) (lf 7969903241739952013320) (lf 5973352517) (lf 5973352517)) (lf 131407411962059) (lf 112161460944936))) (node (node (node (lf 352267) (lf 131956025983066) (lf 352267) (lf 352267)) (node (lf 96768634470564) (lf 963870382527004726) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107619411) (lf 8191291205416773091360) (lf 6107619411) (lf 6107619411)) (lf 7986864223)) (node (node (lf 1204243) (lf 8265096193911231774748) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 9150639015030982262860) (lf 3557072917) (lf 3557072917)) (lf 136354476007638) (lf 3309881)) (node (node (lf 1302559) (lf 8486313016404165951532) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 5460866824533992112136) (lf 4765294659) (lf 4765294659)) (lf 15504007331) (lf 3441021)) (node (node (lf 88858040197222780681601030) (lf 9150422829054728552500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 7969660049559096819724) (lf 129206375243971) (lf 129206375243971)) (lf 110620845065368920025317422) (lf 11543543852)))) (node (node (node (node (lf 1335429) (lf 117659958689846) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 954862083760619572) (lf 2751782921) (lf 2751782921)) (node (lf 14027432133) (lf 7969786150348663422988) (lf 14027432133) (lf 14027432133)) (lf 16175186128)) (node (node (lf 385041) (lf 6641602571436743295004) (lf 385041) (lf 385041)) (node (lf 1958063) (lf 1116994970223149114) (lf 1958063) (lf 1958063)) (node (lf 14295802005) (lf 8781623053369664536624) (lf 14295802005) (lf 14295802005)) (lf 3260687)) (node (node (lf 810733704834072708) (lf 1116978477548732444) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120623145) (lf 981902373222563926) (lf 8120623145) (lf 8120623145)) (lf 1843357) (lf 3375445)) (node (node (lf 106113677910173) (lf 9150449846254446313516) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 7969669054559328321544) (lf 117111747289283) (lf 117111747289283)) (lf 1108016365720846502) (lf 14630838362))) (node (node (node (lf 4630585349) (lf 128655746220096) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 1008905279289163828) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040730831) (lf 7969876226739257507860) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 1433735) (lf 8264952078723155656732) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 963875880085143616) (lf 132503030833297) (lf 132503030833297)) (lf 118211661586583) (lf 3277089)) (node (node (lf 1269787) (lf 7822284270745919422504) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 1053962166686482522) (lf 4362575931) (lf 4362575931)) (lf 1008928926708973774) (lf 3490145)) (node (node (lf 15235063971) (lf 8486484153190006341676) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575865442438) (lf 8781397851398063046664) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8120999977) (lf 100066027552796))) (node (node (node (lf 1122439) (lf 131955623329876) (lf 1122439) (lf 1122439)) (node (lf 8633913991695749628042) (lf 7896125297933001785398) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085556881) (lf 7969930271034297679894) (lf 123709085556881) (lf 123709085556881)) (lf 16577781975)) (node (node (lf 5436219409) (lf 7822284264148849655836) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8265105227498765598796) (lf 12550856883) (lf 12550856883)) (lf 66526963769431) (lf 3522861)) (node (node (lf 33537051025421) (lf 1116985074618499112) (lf 33537051025421) (lf 33537051025421)) (node (lf 12550856863) (lf 1080992560946430052) (lf 12550856863) (lf 12550856863)) (lf 123710025113761) (lf 3482023)) (node (node (lf 99517413499043) (lf 7896026217641687826484) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973254153) (lf 8781623031379431981064) (lf 5973254153) (lf 5973254153)) (lf 130857656139978) (lf 123156577386536))) (node (node (node (lf 1400971) (lf 131956428636256) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 8634058111277509328950) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8191246171619522560036) (lf 14295916691) (lf 14295916691)) (lf 25636487262)) (node (node (lf 10403094675) (lf 8855392004271011168284) (lf 10403094675) (lf 10403094675)) (node (lf 12148162708) (lf 8634040113371674230868) (lf 12148162708) (lf 12148162708)) (lf 1558297154224275530) (lf 3350935)) (node (node (lf 2080595991) (lf 7822239236948668891180) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 6124949611188743929864) (lf 6644359235) (lf 6644359235)) (lf 6778806341) (lf 3359103)) (node (node (lf 88859811120685952352403462) (lf 8043645206227906461748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 7305586270103599759372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192058063) (lf 136350985551916))))) (node (node (node (node (node (lf 286725) (lf 116560312827956) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 9150449850652492824628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921925) (lf 7969687071156861091852) (lf 44535388921925) (lf 44535388921925)) (lf 1080995317913796782)) (node (node (lf 80999653353768227677749252) (lf 16643981412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1035927976699265078) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 7453367402570055188518) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3383707)) (node (node (lf 14161207443) (lf 981870487385358364) (lf 14161207443) (lf 14161207443)) (node (lf 12282388647) (lf 8634085149367948017748) (lf 12282388647) (lf 12282388647)) (lf 14698504347) (lf 3260743)) (node (node (lf 14966595743) (lf 9150404810258172526636) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 5682263782215928414216) (lf 13624729795) (lf 13624729795)) (lf 7449927719) (lf 3506559))) (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 8043744285419708792884) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 8191327223218675843084) (lf 6376005711) (lf 6376005711)) (lf 958547)) (node (node (lf 647215) (lf 7822194192156302082076) (lf 647215) (lf 647215)) (node (lf 91882494649641645356941328) (lf 8043699256020504772672) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232641372183) (lf 8191291225207982391364) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 954862087519248516) (lf 7895981175048344272936) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1405158271735988264) (lf 1035945568885309526) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 1826911) (lf 3539285)) (node (node (lf 1008894837821505680) (lf 8633995055385167888428) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 116561924366468) (lf 6125039683181291503624) (lf 116561924366468) (lf 116561924366468)) (lf 7584145509) (lf 15435874315))) (node (node (node (lf 11074084997) (lf 123158993305676) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1053941275965554740) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 8191327227616722354196) (lf 16040714439) (lf 16040714439)) (lf 958549)) (node (node (lf 7600842271574581133446) (lf 7084369465202851627036) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855234388183685070992) (lf 9150566950839874437184) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 9076798002144061571270) (lf 3162407)) (node (node (lf 102814874558611) (lf 8043699242826365239336) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362575917) (lf 8855491117547673960538) (lf 4362575917) (lf 4362575917)) (lf 1004422578034032798) (lf 3506533)) (node (node (lf 15235113123) (lf 8486511174787770613804) (lf 15235113123) (lf 15235113123)) (node (lf 4765294601) (lf 7674728314962298044424) (lf 4765294601) (lf 4765294601)) (lf 13282196226605658701864) (lf 128653330300956))) (node (node (node (lf 756683911430455428) (lf 126458199326806) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672508940) (lf 9150503894947532996662) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1080978823360118928) (lf 7453232287984164061210) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 991351)) (node (node (lf 10805715081) (lf 8633941003393546321948) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 8634085144969901506636) (lf 1482805) (lf 1482805)) (lf 8120967257) (lf 3424565)) (node (node (lf 88521223397525) (lf 7084360466799689891884) (lf 88521223397525) (lf 88521223397525)) (node (lf 105565331505310) (lf 9150666053121420951658) (lf 105565331505310) (lf 105565331505310)) (lf 1013431976446263456) (lf 3252619)) (node (node (lf 810742502202319010) (lf 7084387492795500675124) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 729097) (lf 6124985642184786214924) (lf 729097) (lf 729097)) (lf 1957999) (lf 98967589650476)))) (node (node (node (node (lf 548875) (lf 12080414772) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 8265060178308352278580) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104516) (lf 7305649320498383061004) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1076488969238724782)) (node (node (lf 112711552966797) (lf 136355548954736) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450159) (lf 9150449853951027707962) (lf 1450159) (lf 1450159)) (node (lf 12544308434414017740820) (lf 7969885243834116915238) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293449)) (node (node (lf 1220629) (lf 1008892085149630492) (lf 1220629) (lf 1220629)) (node (lf 16577388695) (lf 1080980466318475348) (lf 16577388695) (lf 16577388695)) (lf 999919527894007962) (lf 3244363)) (node (node (lf 14966579351) (lf 7822284272944942678060) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 7674512142180183867400) (lf 15235375299) (lf 15235375299)) (lf 131407143526567) (lf 11275427880))) (node (node (node (lf 1597587) (lf 112163071557696) (lf 1597587) (lf 1597587)) (node (lf 401449) (lf 9150548929844295155764) (lf 401449) (lf 401449)) (node (lf 7449731147) (lf 6272613642368306118676) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 1302673) (lf 1302673)) (node (lf 132503030849705) (lf 9150503900445091135552) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748119) (lf 8191327260602071187536) (lf 119311441748119) (lf 119311441748119)) (lf 3195163)) (node (node (lf 10256777044239291965446) (lf 7084360464600666636328) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414163272303001642) (lf 9150621006130030886998) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 6510338135) (lf 3391835)) (node (node (lf 1335331) (lf 8634031084182186917932) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 6272640657369000624136) (lf 118211393151171) (lf 118211393151171)) (lf 8121098343) (lf 16644137080))) (node (node (node (lf 11074183301) (lf 136353133035596) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 9150620987438333214772) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965261) (lf 7969786155846221561878) (lf 7583965261) (lf 7583965261)) (lf 974951)) (node (node (lf 3288473613) (lf 7084387479601361141788) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1053947873035321408) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061472918) (lf 3309863)) (node (node (lf 8043492070650799079562) (lf 8486457129393218813992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094009373) (lf 1080987063388242016) (lf 4094009373) (lf 4094009373)) (lf 53332287299617) (lf 3391851)) (node (node (lf 55528894308389) (lf 1053936877919043628) (lf 55528894308389) (lf 55528894308389)) (node (lf 729159) (lf 7969885227341442498568) (lf 729159) (lf 729159)) (lf 1630363545429098538) (lf 100066832859176))) (node (node (node (lf 92368641532038) (lf 123159932829786) (lf 92368641532038) (lf 92368641532038)) (node (lf 95119232770189) (lf 8486457137089800208438) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8191327230915257237530) (lf 1728595) (lf 1728595)) (lf 16712122584)) (node (node (lf 14027071633) (lf 8633995046589074866204) (lf 14027071633) (lf 14027071633)) (node (lf 33538661834789) (lf 1080976068271964236) (lf 33538661834789) (lf 33538661834789)) (lf 123159866687700) (lf 3211577)) (node (node (lf 10805813389) (lf 8043591158634331406380) (lf 10805813389) (lf 10805813389)) (node (lf 12953460897) (lf 738667312554737676) (lf 12953460897) (lf 12953460897)) (lf 7181492323) (lf 3375485)) (node (node (lf 810742502202318980) (lf 837768493448773684) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99740291179273090748661770) (lf 7305577262904345001996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 61030076833839) (lf 116559775957036)))) (node (node (node (node (lf 1106053) (lf 102266795671606) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 9150503893848021368884) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 7674593209172499939340) (lf 114912724082885) (lf 114912724082885)) (lf 62129856716849)) (node (node (lf 7527046286980976582794) (lf 7822176177757792567324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 8634058113476532584506) (lf 16040452267) (lf 16040452267)) (node (lf 14564368581) (lf 7969885249331675054128) (lf 14564368581) (lf 14564368581)) (lf 3162383)) (node (node (lf 99516339626117) (lf 1035913683048103964) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623157) (lf 9150639019429028773972) (lf 8120623157) (lf 8120623157)) (lf 1794205) (lf 3457357)) (node (node (lf 10625612834976808796176) (lf 864785693166534700) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778626117) (lf 7231799291609604079624) (lf 6778626117) (lf 6778626117)) (lf 131407143297191) (lf 12886007872))) (node (node (node (lf 872488965) (lf 123158187999296) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 8634058110177997701172) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448523) (lf 7305649324896429572116) (lf 14027448523) (lf 14027448523)) (lf 2023635)) (node (node (lf 1433739) (lf 7822230220953321111580) (lf 1433739) (lf 1433739)) (node (lf 132503030833321) (lf 8486457142587358347328) (lf 132503030833321) (lf 132503030833321)) (lf 119311441649815) (lf 3522845)) (node (node (lf 963857191810515078) (lf 8633886966795087544360) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550824091) (lf 8634085152666482901082) (lf 12550824091) (lf 12550824091)) (lf 123710025162959) (lf 3318163)) (node (node (lf 11208532131) (lf 8634040091381441675308) (lf 11208532131) (lf 11208532131)) (node (lf 963883583311200390) (lf 7453232278088559411208) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121098341) (lf 981902375571374166))) (node (node (node (lf 188423) (lf 14227898452) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 864791190724673590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178595533) (lf 7969876227838769135638) (lf 132505178595533) (lf 132505178595533)) (lf 16712130791)) (node (node (lf 5435957257) (lf 837755299309240348) (lf 5435957257) (lf 5435957257)) (node (lf 12550840499) (lf 8486457149184428113996) (lf 12550840499) (lf 12550840499)) (lf 5973401685) (lf 3244331)) (node (node (lf 18143888236557) (lf 1035920280117870632) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953510063) (lf 9150666047623862812768) (lf 12953510063) (lf 12953510063)) (lf 1585320401054597152) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 9150638997438796218412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 663621) (lf 7969930263337716285448) (lf 663621) (lf 663621)) (lf 131407411962027) (lf 116559507521576))) (node (node (node (lf 614411) (lf 136354072559706) (lf 614411) (lf 614411)) (node (lf 96768634470540) (lf 8634040096878999814198) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 8191327234213792120864) (lf 14430150867) (lf 14430150867)) (lf 210014640652382)) (node (node (lf 1543675923) (lf 954848889621086236) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 9150666036628746534988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 136354476007636) (lf 3359035)) (node (node (lf 2214846491) (lf 8633886968994110799916) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 5534653800828964536328) (lf 5033730115) (lf 5033730115)) (lf 15772442819) (lf 3473789)) (node (node (lf 88859811084653856798556166) (lf 7527136372163099492404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509461699) (lf 8191020978444014092300) (lf 129206509461699) (lf 129206509461699)) (lf 132507192090855) (lf 126455380754476)))) (node (node (node (node (lf 1597573) (lf 119858981978166) (lf 1597573) (lf 1597573)) (node (lf 335911) (lf 8486457135990288580660) (lf 335911) (lf 335911)) (node (lf 936861435992506508) (lf 7305793435686459179020) (lf 936861435992506508) (lf 936861435992506508)) (lf 16175186096)) (node (node (lf 647185) (lf 6715389547731715719196) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 9150639005135377612858) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 7674737355146901635140) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293455)) (node (node (lf 954848892909928580) (lf 8634112140179386712092) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362510377) (lf 8634058128869695373398) (lf 4362510377) (lf 4362510377)) (lf 1745101) (lf 3391829)) (node (node (lf 123708011454623) (lf 7896125292435443646508) (lf 123708011454623) (lf 123708011454623)) (node (lf 116561924366530) (lf 8191029983444245594120) (lf 116561924366530) (lf 116561924366530)) (lf 1071983720075411622) (lf 15033491552))) (node (node (node (lf 1409392645) (lf 131954281152576) (lf 1409392645) (lf 1409392645)) (node (lf 96768366002340) (lf 8486511179185817124916) (lf 96768366002340) (lf 96768366002340)) (node (lf 13893198023) (lf 8191237155624174780436) (lf 13893198023) (lf 13893198023)) (lf 1728691)) (node (node (lf 1695879) (lf 810733701544968220) (lf 1695879) (lf 1695879)) (node (lf 106114751733905) (lf 8634040102376557953088) (lf 106114751733905) (lf 106114751733905)) (lf 135804653068487) (lf 3293473)) (node (node (lf 50031738724379) (lf 8043645199630836695080) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 1080983764853358682) (lf 4094124085) (lf 4094124085)) (lf 8265145767599913156766) (lf 3514795)) (node (node (lf 11476983971) (lf 8634058105779951190060) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 7969759126551875895304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 827433) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 136353669906516) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 8043699250522946633782) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 8191327228716233981974) (lf 132505178579089) (lf 132505178579089)) (lf 16577781943)) (node (node (lf 9731940489) (lf 7896071240443822080028) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 963882477154910284) (lf 12282388643) (lf 12282388643)) (lf 8120901719) (lf 3178801)) (node (node (lf 18143888187405) (lf 9150620980841263448104) (lf 18143888187405) (lf 18143888187405)) (node (lf 864793395251757214) (lf 1117021358502264932) (lf 864793395251757214) (lf 864793395251757214)) (lf 15101272273) (lf 3359091)) (node (node (lf 99517413531813) (lf 8043600170231632674868) (lf 99517413531813) (lf 99517413531813)) (node (lf 565257) (lf 5534689831825006821388) (lf 565257) (lf 565257)) (lf 130857656139946) (lf 11275108392))) (node (node (node (lf 1663115) (lf 136354475212896) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 9150566945342316298294) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 8191264186018032074788) (lf 14698602707) (lf 14698602707)) (lf 3187075)) (node (node (lf 12013707411) (lf 9150539909450900865052) (lf 12013707411) (lf 12013707411)) (node (lf 99517749035156) (lf 9150548947436481200212) (lf 99517749035156) (lf 99517749035156)) (lf 1558297154224275482) (lf 3547567)) (node (node (lf 6375596059) (lf 7896026213243641315372) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 7231754255613330292744) (lf 13356277955) (lf 13356277955)) (lf 6778560549) (lf 3383707)) (node (node (lf 127004935774371) (lf 8265006135112823734324) (lf 127004935774371) (lf 127004935774371)) (node (lf 8634058124478226456714) (lf 7453160222693544607756) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192058031) (lf 100067638165556))))) (node (node (node (node (node (lf 548869) (lf 117659824472116) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 7822338320538517733428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 6272613637970259607564) (lf 44535388921869) (lf 44535388921869)) (lf 8855513644349823500462)) (node (node (lf 81000833945388945089052676) (lf 131956831289446) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1053942375477182518) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 7674728331454972461094) (lf 46734814781461) (lf 46734814781461)) (lf 3178761)) (node (node (lf 12013756563) (lf 8634058096983858167836) (lf 12013756563) (lf 12013756563)) (node (lf 12282388631) (lf 9150593983432754987092) (lf 12282388631) (lf 12282388631)) (lf 122610245066955) (lf 3293511)) (node (node (lf 1302683) (lf 7084387488397454164012) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 5903624711100845686792) (lf 14161600707) (lf 14161600707)) (lf 6912794663) (lf 10470088732))) (node (node (node (lf 1335435) (lf 12483067962) (lf 1335435) (lf 1335435)) (node (lf 335909) (lf 8265105214304626065460) (lf 335909) (lf 335909)) (node (lf 7449747535) (lf 8191029990041315360788) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 774704904525938716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 8265060184905422045248) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 8191327254005001420868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 10256632915856606773254) (lf 8043555127638289121320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058732671016) (lf 1053959967663226966) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 53332690034775) (lf 3359063)) (node (node (lf 1008911880453079196) (lf 9150503889449974857772) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 7969714090555602108424) (lf 1630279) (lf 1630279)) (lf 8121016421) (lf 15436177510))) (node (node (node (lf 13221568645) (lf 13691027532) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 1080962874132430900) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 8781650059574266019860) (lf 16040845519) (lf 16040845519)) (lf 958517)) (node (node (lf 1187857) (lf 7527091322972686172188) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 1008911876358930496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8191327264458147414166) (lf 3211559)) (node (node (lf 120409073885339) (lf 918826689671823400) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362575901) (lf 9150639022727563657306) (lf 4362575901) (lf 4362575901)) (lf 1843297) (lf 3539301)) (node (node (lf 1351717) (lf 8634085127377715462188) (lf 1351717) (lf 1351717)) (node (lf 5973352519) (lf 7969876220142187741192) (lf 5973352519) (lf 5973352519)) (lf 1925227) (lf 136349911810076))) (node (node (node (lf 79174032212100) (lf 128657222615126) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068316684945203691532) (lf 8043735279319965663286) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8855446076609906966672) (lf 7674593216869081333786) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 991321)) (node (node (lf 11879456905) (lf 9150449837458353291292) (lf 11879456905) (lf 11879456905)) (node (lf 4094074931) (lf 9150593979034708475980) (lf 4094074931) (lf 4094074931)) (lf 136903762043093) (lf 3506485)) (node (node (lf 10537361557) (lf 7527082324569524437036) (lf 10537361557) (lf 10537361557)) (node (lf 102266796621982) (lf 747672312786239496) (lf 102266796621982) (lf 102266796621982)) (lf 1859683) (lf 3449251)) (node (node (lf 774711505958748292) (lf 7822257255745224917044) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 6272559594774731063308) (lf 1663051) (lf 1663051)) (lf 7584211051) (lf 100067101294636)))) (node (node (node (node (lf 286739) (lf 126455917625396) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 918833286741590068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920104460) (lf 8191093036038052151308) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1974385)) (node (node (lf 6346382602072256233604) (lf 6346436651858344083484) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 9150503897146556252218) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486509076) (lf 7969930279830390702118) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195149)) (node (node (lf 46732801187861) (lf 8634085118581622439964) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 1117009263874310228) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843419) (lf 3342667)) (node (node (lf 1826975) (lf 7896071249239915102252) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 8191020976244990836744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127008828350631) (lf 11543830572))) (node (node (node (lf 1597603) (lf 116561118134336) (lf 1597603) (lf 1597603)) (node (lf 3288670217) (lf 8265123228703135580212) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 7231844334202947633172) (lf 6375989319) (lf 6375989319)) (lf 679987)) (node (node (lf 1433745) (lf 6862999529118679597084) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 8043735284817523802176) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881991) (lf 8781623070961850581072) (lf 122610110881991) (lf 122610110881991)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 7822230227550390878248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414163272303001626) (lf 9150639020528540401750) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 6376087639) (lf 3440987)) (node (node (lf 2617548835) (lf 9150539918246993887276) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 6494001586253917896712) (lf 127007486173379) (lf 127007486173379)) (lf 925799) (lf 1080956277062172683))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 8855491096656953032756) (lf 129205167038635) (lf 129205167038635)) (node (lf 7584096337) (lf 7305793441184017317910) (lf 7584096337) (lf 7584096337)) (lf 974935)) (node (node (lf 5435957261) (lf 7822257242551085383708) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1116998268758032448) (lf 3959857203) (lf 3959857203)) (lf 9076798001593970114710) (lf 3326247)) (node (node (lf 8043618172539877081226) (lf 8634031081983163662376) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953542839) (lf 1117015860944076896) (lf 12953542839) (lf 12953542839)) (lf 1585320401457315920) (lf 3441003)) (node (node (lf 55528894341157) (lf 1080958476085919788) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973270537) (lf 8191246156226359771144) (lf 5973270537) (lf 5973270537)) (lf 1630363545428901930) (lf 102265856147496))) (node (node (node (lf 106507) (lf 14630551642) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 8634031089679745056822) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 7231871362397781671968) (lf 5839167571) (lf 5839167571)) (lf 2040024)) (node (node (lf 14027202705) (lf 9150503880653881835548) (lf 14027202705) (lf 14027202705)) (node (lf 4094074917) (lf 1117004865827799116) (lf 4094074917) (lf 4094074917)) (lf 1117015867454570708) (lf 3227961)) (node (node (lf 10537312397) (lf 8264952087519248678956) (lf 10537312397) (lf 10537312397)) (node (lf 12953452704) (lf 792710508083281932) (lf 12953452704) (lf 12953452704)) (lf 15772475619) (lf 3391869)) (node (node (lf 56628540153895) (lf 8633913994989921583156) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 7453151215494289850380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7449960527) (lf 119858310889516)))) (node (node (node (node (lf 1138821) (lf 105565330604086) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 8043735278220454035508) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432139) (lf 7231889365801174908940) (lf 14027432139) (lf 14027432139)) (lf 7583965233)) (node (node (lf 7527046286980775231620) (lf 756690506016423964) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433767) (lf 1053944574500438074) (lf 1433767) (lf 1433767)) (node (lf 14564368533) (lf 7969930285327948841008) (lf 14564368533) (lf 14564368533)) (lf 3211535)) (node (node (lf 117110136348821) (lf 1053928081826021404) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526761) (lf 9150666041026793046100) (lf 4362526761) (lf 4362526761)) (lf 1843413) (lf 3490125)) (node (node (lf 10625756950164884652048) (lf 8486367059599694495788) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778691653) (lf 7305586267904576503816) (lf 6778691653) (lf 6778691653)) (lf 135805189808295) (lf 14228185172))) (node (node (node (lf 1409359877) (lf 12885721152) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 8855419039062914973748) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448519) (lf 7305793440084505690132) (lf 14027448519) (lf 14027448519)) (lf 2023603)) (node (node (lf 1695883) (lf 7896017197248293535772) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 8634031095177303195712) (lf 106114751766673) (lf 106114751766673)) (lf 135804250415255) (lf 3178785)) (node (node (lf 963870385950048390) (lf 819747497869492264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550758555) (lf 9150593986731289870426) (lf 12550758555) (lf 12550758555)) (lf 123710025162911) (lf 3342687)) (node (node (lf 11476967587) (lf 8265123224305089069100) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 7674593206973476683784) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 925797) (lf 92369446043676))) (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (node (lf 8633913991695816810634) (lf 8633941017687197483062) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132506252353743) (lf 7674737329858134196246) (lf 132506252353743) (lf 132506252353743)) (lf 16712130775)) (node (node (lf 3288604689) (lf 8633913981795782049820) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 8634031101774372962380) (lf 12148170915) (lf 12148170915)) (lf 66526426882133) (lf 3309867)) (node (node (lf 15944730714125) (lf 1053934678895788072) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953510047) (lf 1080990361923141732) (lf 12953510047) (lf 12953510047)) (lf 123710025179345) (lf 3309935)) (node (node (lf 95119098552483) (lf 9150666019036560490540) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436383241) (lf 8191291192222633558024) (lf 5436383241) (lf 5436383241)) (lf 131407411765419) (lf 117659019165736))) (node (node (node (lf 1155211) (lf 15033204832) (lf 1155211) (lf 1155211)) (node (lf 95119165653132) (lf 8265123229802647207990) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 8191102056431446442020) (lf 14698586323) (lf 14698586323)) (lf 25636552814)) (node (node (lf 1812127763) (lf 8486457122796149047324) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 8265105231896812109908) (lf 99517816152213) (lf 99517816152213)) (lf 1794139) (lf 3506491)) (node (node (lf 2214846487) (lf 9150395803058917769260) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 5682227753418909384712) (lf 5033746499) (lf 5033746499)) (lf 15772442787) (lf 3506557)) (node (node (lf 88859811120682653817520134) (lf 7822284277342989189172) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768067) (lf 8781316788803793485836) (lf 129207314768067) (lf 129207314768067)) (lf 132507192090831) (lf 128654404042796)))) (node (node (node (node (lf 1204359) (lf 12214632502) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 8634031088580233429044) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 7674728317161321299980) (lf 1695823) (lf 1695823)) (lf 132507124760752)) (node (node (lf 253963) (lf 6862963500321660567580) (lf 253963) (lf 253963)) (node (lf 91880723694654925561987088) (lf 9150666026733141884986) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 7969885260326791331908) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 954862087519248530) (lf 8855491083462813499420) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120705077) (lf 9150566962934502342742) (lf 8120705077) (lf 8120705077)) (lf 1745053) (lf 3424597)) (node (node (lf 106113677893777) (lf 8265060173910305767468) (lf 106113677893777) (lf 106113677893777)) (node (lf 954875284410613892) (lf 5903651732698609958920) (lf 954875284410613892) (lf 954875284410613892)) (lf 1108012517094375590) (lf 1106020))) (node (node (node (lf 4630618117) (lf 136352327729216) (lf 4630618117) (lf 4630618117)) (node (lf 92919873962120) (lf 8634085131775761973300) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972619) (lf 7674737328758622568468) (lf 14966972619) (lf 14966972619)) (lf 135255098540210)) (node (node (lf 1433759) (lf 8633886960198017777692) (lf 1433759) (lf 1433759)) (node (lf 132504104607913) (lf 8265123235300205346880) (lf 132504104607913) (lf 132504104607913)) (lf 122609976533143) (lf 3326241)) (node (node (lf 50031738740763) (lf 864783494143279144) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 1117012562409193562) (lf 4094124077) (lf 4094124077)) (lf 1008928926708973726) (lf 3391845)) (node (node (lf 12013854883) (lf 8855419034664868462636) (lf 12013854883) (lf 12013854883)) (node (lf 5436399685) (lf 7969786148149640167432) (lf 5436399685) (lf 5436399685)) (lf 991345) (lf 112160655638556))) (node (node (node (lf 1368199) (lf 119861129461846) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 8265060179407863906358) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 6272613645666841002010) (lf 132506252353681) (lf 132506252353681)) (lf 16577650871)) (node (node (lf 10805715085) (lf 8043645193033766928412) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 8634040108973627719756) (lf 12282388627) (lf 12282388627)) (lf 6510288981) (lf 3211569)) (node (node (lf 33537050976269) (lf 9150638995239772962856) (lf 33537050976269) (lf 33537050976269)) (node (lf 105565600006318) (lf 1117024657037197412) (lf 105565600006318) (lf 105565600006318)) (lf 15101272225) (lf 3391859)) (node (node (lf 95119098552453) (lf 819754094939258932) (lf 95119098552453) (lf 95119098552453)) (node (lf 729169) (lf 5682263784414951669772) (lf 729169) (lf 729169)) (lf 130857655943338) (lf 126455112319016))) (node (node (node (lf 1155085) (lf 15435874404) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1008906378800791606) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 8191291207615796346916) (lf 14430134467) (lf 14430134467)) (lf 3252619)) (node (node (lf 14161191059) (lf 963856088875843612) (lf 14161191059) (lf 14161191059)) (node (lf 12148048020) (lf 8265123246295321624660) (lf 12148048020) (lf 12148048020)) (lf 1558297154224209946) (lf 3162439)) (node (node (lf 6375596055) (lf 8264961094718503436332) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 7453115184498247565320) (lf 13624713411) (lf 13624713411)) (lf 13134604253569890156580) (lf 3408255)) (node (node (lf 127005338443943) (lf 864790091213045812) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058123378647646346) (lf 7674521151578461880332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 131407411994831) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p23801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec6844ccd80c2333266cc0e919b1337e0768cde87f301f41fc409780ee025a049c077012532fe02f8cbe840b017c10243fb80fa0fea1ffc07d07fd082e02f820a840f017c103420980be082212dc07b04b5094e03d825284ab01ec12a425780f6095a662c07b1989096603d8258876f01841db413380ba04ca09cc05d027101b602d806c812301dc048408f80ee023a04ac077012904de02e8136826b017409a4cbb80f232ea0a6c0790299052e03c814a877301841dc43bb80c20eea1dac061076933a61c28ce89b7f011c6704cb780be32da6dec29b1b0535fe6bf80629b7706046a5c05d1a9536e62ba80308db31d6c36c4d97808a33821dec061077935ee10b8d9693630c0c366470f8a5a26c234ac6fb0e1d065e06b80751af615340cb86949b6f01e40c48d529b6b039c0324069808a01a26d9c181018936c60da81e69b5f011c6684dad852a183234dc04519a1029e34d80a69af710846bd4dab81de10dc0624d5381de1a9621c80c48d33014c05380530d2a1a643b487650d0e1a946a980629b53156426547018d5a1c021bcc379198d35be6b781989ab7356c0534d39850634e26d2c0ef1b49369e380870b8ed61c2a6d2c07b051203121fec07d07f9368e15d80c49abb029c6ae8128880301f42004da180be0a2c062469f8d3e029a6cfc0530251367634a80a69b37029c34a87690dba0dac1514d999a7607d23afc7710ebe18c26cbc0d30d99084e02982130072018a6cac6890dc13526068821704fe1b360298d630e6a1b340f9800f000a35226b1c0530d1a1aa46b14d5b9ab607e26c9cd5f0d5d1b5e39a86d68e131bec38446978d2e029a6c8c28f0c3535fe6bf81948a4f11cc29384fc9a5b017c6964d8f851a0d8a124c0730491049e02980d102ee06540938d6f9abe1ae2349c6d70e6a1a4a137c07701c209bc6b747c590b2043c3e24d8d85160812696c28b1a591cb63b8872c8d3b1a7405347298e521cf43c2471d8ee21c726c5c64f0a5a19e26c4c18706cd361e37a836e9ab3010406e80668deb037c6ac432f865e1a1634286f49b0b01140354d83887603126c0c04300d535ae06e8d6a9a6702b40598d328da31da436846c98eca1b226bfc6b90d131d943444d7d80aa029c6ae812e9af7036c0534d798efa1bd26bbc0ed0ac606a26bac0c106cd0a8669b82a0998f18c43388cc70eb91dee3bd86789ae719046b8cd250ef719c4663877a8ee71dcc3384d6f8096023a369c76b0da5356e6ad86c89adb06841b74d6780ae359a6b5c0770082023a6b4c699014d1c0e3b287029acf06cc0fa4d6586ee12941d546e38086338233fc0550dc519f602a80d30456029c34a86990cfa19fc34386a51ac7018c00181268d1f021414f868f0ed61b7a6b0c07d086a0312371c6e3014d357e3b286a49abb1a946adc7650d311b8e34d8cf5024d1a0634086e29ab301dc0b48d328d431da43504d5780aa00e40688d3580c6029c69a86868d631d543584d5586ce060c1b74d53841a081418081269aa305ec0934d4f86d60a7a362c7690d89019602d80648d5b1dac35646ff8ed21bfa6a6c0a70d5a1dac34b41978cfa1adc0cb4d4b81f204ca353c6a70eaa1b2a6a4c12700c6351e35087690d0d07b603d81ec99cf01f46734d4580aa049a6a1c6810d99350614b830e9a7f172c69ec77f0e9b1dc43a64d3b8d9a029c340869c83db0a4c12b41e583ca006c0f64d39836607ca69bc0a70dba34d63b486949a6701240474d31815e0d9a697c05f052e34b60da820480d7016c0354cd7808e335a0a7c079029d34ae0c78361888615121afc361017e0d7a694c4e70cd5349e0df81c10c7d349632586788d0b1a143b6c76d0ce1348e16982fa9a4319643354d1f8aa21dbe39c86838d061dbc3384d1d837600c268dc6510cf133ae2a7871d0ee21ce2372c67119d61b9268cc4490c351d863b086308e3f1d9c38f4d17820e18fa68ac6550cd1344e399873d0ded344638d872b8efa1caa393c6310e5e1d9c3b044a7894e1c6c3be87269a1f1d9c3724d0d85860abc0624579805600b42bc4d0b838a0a5412a4d098526094a235c29104a9118623080b108d5341e32284d508de12221cfc019005a0e7a0dcc1b9036e0ce2682c33900f606dc14982549a0712fc25c810a9a0314640c181a4899b0e142664cff80fa10f41c2840099fb33f45ea83c9179933f61ef83cd179533ee15086c50ed21b7267cc0b10182069267bc061076e196c1da47058e0a33d63aa86a699e70b5417c4cf1830a1502677c0b7017a00c2676c6710e8233ae3b38772837706e40dd863e99d3018421e83b499cf10fc2004ce5888e0312671c6330c721322613cc45184e1284620445188421142670c0e500cf016c03341ab81f204720d3c1ab015a069a66fc55b087211a266ec6550cd501a602d80e7047201a266dc28f0c15133603e843d07f1131e2668635098d333e03e837f199d14fe21b806106fa0eda29dc53f018214ea66cc43708d1335e02d80e900d133560c2855b08721502669c05b086e0eda668c05b01d2019a667c415086a0fe2666c4370769332e1f484fb199319c43958cc78efa1db2662c1bd04a51cfe3b8873e998719c436c875b0ee933061f48500997f165465b4cbd8efa1dea65dc109029932e623c847b006132de0de8291041532d6293847309f532ce226844f15cd) (q (ReplayFast.packedGroup 6 0x2bc30645098a12053a765cd2704093b2627c81429d8f01540bf869c9d8b11fc761c38d0c7d3b0607e801b05ae046a75fc28303f53af622085d3071a0fea75dc7630ea2172a75cc7510e613ade40687c1021e21523c3c7870f2e043c3c847e78fce020c3dd4eb58cbe18fa759c1831cd9189e29486270c5618a42e58d3d0ce9189e29486271d51121e31584870afd3abe1a68eae9d631c5c3a24eaf81061d8c38a84129d5b197c2624eab85b2044c17e4ea98a5213ea046c08d04e93a9e0ee827097ff01f403d86330bc12fe67538bff080a2fe2753c4070812314a752c44b0a9d3a8e7278e589d43112c1c98ca4985b13a472642d1827a0b42603c5e50ced058633886b502c1300603d8c01180e05540ab8c2c980f300403b807b17ce054c6034c5f816a02cc1b347258dd21c92614c03500c5300603b807b00f2300462f815d18513a7e3a885cc9d170cfc7454e9d88e214a46654e9b80d20dba74cc52909f93a5e3a087809d2b11c4749ce2b0ee53a4672784889817055c6054e8f852206f4103494b851606d411982069287252c1ca89429d1b17ac341877f1cfd3a2e123832c8387070c0e2863e8aa31ce42a84da788520ddc1d58da707e115662ac85429d1310b41bb858907553a1e07b8d5c9d0b0fec28984009d0701d421586fc98c731942048c629d03061c19b814a9cff193433b4e7d81d639ee0c180c49cf311141dd4e77851209ac0db82529ceb15ac2bf4e73880e10145f54e7181da037c5f84c5587c20f5c62a4e6f809a0482348c5950415021e3588691010d39b603d8293018939ae07a80f717bd357602a8d5c9cd301440184e678362098c1244e658ae2197431f4e6380360192730c6150545397e257844307750e9621e83a486bb061c19b829306b9397619b8d088c4f1ccc3c287310ea2179c2e586270ce9396e14683669cb311bc269848a824b11bc0924e579b1639562a8873b0f0904962698d8b09161c7c3c0411f824a006408f4e538ea238d2728c29306c90e961c283b6873b0e7400e83a49c9f1c8c3ba4e4d8cae19aa725c2d50671392616a82fc9c8f0b5417d4e458eda1d2c2e74e438cbe133a720c2bf0c3938fe23a849c9c7b1c7c2444e3b8ec638e63a885d09c6f093c19c4e358bce173a719c74b0e2138c639c854e9c5f11c4716c72f1c571c7c2454e29857e0dba713c29306c5389635a86709c4707741974e218e961db26d1c2a91b45387e15c836e9af31db41678d790661387615c861e9c370b3c1984e19822e0bfa70bc43908be031270ac56b0ba1140623885009b130a4c19b8d888e0f015c38387031a8635a400581f49c2701dc06f80c49c2314641fe4e0f830a03b43524e0d80aa12943b08705025d36e62b785da8083010404845778aee36e2705c58b0b2218fa704c28d058d0e261c483870c7d381e07387669c0b086c69c4e03886e0eda700c72f09f537fe22283b6865f0b4c17c42d185a20cba6fec32b06cd37ee37282f49bf301740c580c49bef06340994dc7802e019236bc283036601cc02b8d690d3a1b2436b8dc69b6701746d94df586ca0b6c19c4df386a603126f8c28d031e354a672c18f19c937be08e812501fa0be26f6c60b0c1215bc2f04deb81ce019a6f4c5f70189379e24f81349b7b062c02e8dbc9bcb16041db4de3826a00b41da4de187020e8a342c01900cd0cb6342832c9bbf111c6e44ddd86fa0ed2183c30d060e18fa6edc27f0b0a184c2f94ce5853633926ecc6a703f136ae6d58d389baf0c0c6a84dd5897e0ed26e9c43708c537461be84af0769373e01783a09b9b06ec0f34cfb84fe16143098cfb03e9372e252812e9b930a6c30546938222076401840858d2602126e3c1f304960c04195835c9b8b00ac0f54dc3837607aa6e0c18b1a9536ae36586f10649367e14d84450189367614d83649b3300ac08182fb03d5359614d80c49ab70cac1b4835c9aaf0df41d14d49808a019236ac0ed03490e0e6a3806287030e0c1c0863e8d87018c6a38d5083a7074c36186d49a031cec2a7477d9a861a34031477981da118a3bbc04500cd199e33383268ee31a24031469980be1a62347c06f0d1d1dae02b8d988ed3015c6ad47678086019a3b2c1771aad1d862158d648ebb1484680475b80c236aa3acc1771b3d1d5e0bb8d4880c7014c031457f8c8615fa0f9c05703e505060388140828701c40a1408580de02121f6c07507d90eae02c83aa83ef015c0fb41fb80ae07ea0fac05703e907e602b81f8825f0154097412980aa04a2095c055025504b602a812c87d701d41f543ef80ea0fba043c06f010d0bd632382f4891f1914247448d8c8a1232245c6450915092e039824a87e301d41f844898c8a12223a0c7670ec11cf63b387408e271dc438946ef8eca1bba361c7650d851bf63b48d9c8df31bf437c46e98dfa1ba236dc6fd0db51ad637e86b48e771cf439d47338e7a1cca391c73d0e451c5e39e87168ea31d6c3a847158eb61c523a1c75b0e851d563be875c8e971df43a546fb8df61d623a4c6fb0e911cde37d87368e331bec38c47358e6a1d5a379c7350de51bc63aa86f08d771d5435d46c18ed61b02338c7790ce11dd63bb86708ec71dd433846318ec618c23aec75d0c6135fe06880531afd34e602b8d389aa303dc02a8d509b1b017c6c64d298cae34a2685c07b1a1511ae03d846a9a13) (ReplayFast.packedGroup 6 0x38bc7c44f8f872e043c2388f779c9e1232664c4d11c9928866648f888bd319342f4867491e7285c5108627143123c67bb834b11e223ca484c6470ad63cfc2e8834b0ea63e3c4844f9b868e27ea7ccc51911f53e5e120826b047d3e5632a85989f270ccc31f865906c9247e48f810f162523ee334866f0cae13b2478c8f10c4e23ea762c38b005a195c2678ec505b604ca525c5e70bd6292a316c62d08aa3e46220861a9f1f1ccc7c4c4711d513d3626f84d5144d390e01882e31a23120431f492d88e21404688848891bf12040988e428e4f0c7c5a3462d8a263e24122807d07ce10040118f87056a368c708841711be24b4323835b0c5a3d34393462d9f0218b2496c24507ce24b27abc31114d53d361a18f3f06220c7449b48df88020e2c1c683330c7e19546d6861a918b0c4453747278c8e1c9c1668a551eae2312393c64711c21c9c46d8f8a8e4f191c7a688df11ce238c238864b0ad61c9c7544f4d8c8e0d2c79f8f4c9f030c7418f895e925b394c7c0892d1f1e3cfc5248933864624ca7c7c34711863e361918890925b24b44ff4f8b956e3cfc5594f5b91b63d6a767c3471d9d38e62b58e390e613e2615c8f87882e188a7c2c45d1be53e0e220861e9f03280c49a8a509eff0a4c12d4f7d9eea2c3a7bdc4490c3d235e46b832d859e0cb27bccf3f1c422d7a7bbcf3f1c422c327bac31f15653dce0878e929e432b4c1888a8a9653246c7908b289ee324847908b2e9edf1d443c186769ed30c644ef49f193e22ada6bcc6471af22a42729c6410c8a288a5a6cf3f0ec6394c5a648e19ed20d2c1a188e09edb2d4c18f8ac89ed33da45a78f6b863e2b1a7b4c6471e7d234e19e834b11a53d9e18a8a7e9ecb13544304f63863e2c3a4f8c31f1629230619e834b11ad1be6460834113e10cc633887630df21d441984f6186960d0c4724f5f872e39d27aec9ff068e22f246dcf5d06960d0c46d4f5d916a0d1c4fb4f5b9436287c7acc6431e7d3d5e1a58f3e9eab22fc1a38a029ea70c545874f519ea23cfc26c8af89ea3136457d4f4f862a23227a6cacf1e970c5452a4f49837a0a4412d4f47815e02b412d802b02953d1618a8a6e91970c5446549e19406294418c89e09e83217426d884e9c7b38f43a749eb93d628ec45d8f41147d3d0e18f88da919f0cf41a588ce93cf286c45a89e7143e3d06321856b068238ea3fec81310020c643fe4f3f8ad638ea79ec31f1235295e18f89208c5b2b4c18a8a5686631744316856b066227b279dc9ed068222f279cc4e109a628b2457c347067622ba49ac323126924b650285bb12593b9e4f78341117d38867108e349b331384409469383c21a4a347c0f91b310336066868e9363086c4d84e6181b639826a7c0d71a9d38360bf8e0c99f7086467d4d7b84fe35ea743c3d11d0d3b261e88ee68c4f179c3134e7d82fa3b222acc28d1cf906160c285588ec301643b048978312225a348c2990d2136760c78d9c81bb062406e4ee989ce3ba2685c5d51a1533161488cc49e6f01441d04f358ada1742799c0af0162095401783fa9e6315b471d4f2f852609526e8c4431ba11df638b8395082103d6015801903d1026631d859e806f0c0c10d80f5006e3cbc6a280a101321df40fc4f2f806e086c3548cf51a861a2c0fc809b00c53cb631e830e9a5b08cc6964f2b81c60252794c4471e4f063c2a04ebf83663afa3ffc31f0ffd31861cc8e7498170d2c1a6897682a7054c6058c609e4b220c425839910b53b962db85af0b7e2d6267ecee519f93c8e19c826b1a093b961e88ee49e43043c0924f1f8b8216fc4ad450996220e64578436189720d8206ec1090a11010606e80409e3b228c453839911493c6e0db81e69e3315cc0184f1786fa333278ac33906cd11ae0de846a9e2703940364f1181a2018a44bc43f0a161502447c57507e6176a0e4c88f0392226c0e688a6839307240e588bc911f223c44b81cf11213c3e7878ab109ae2b2a787c4d309b62ae2786c18b06c918160da820a8c07180c06186049b27364c0a14f0b808e019a769c5891da51dbe2388488841f06bc10745558ede1552784c1511d013c1e0bb80d71ab93016180835c8e0b1c141d5415382ba054c6024f0582fe3c0e25281289e030f741f18c9c9dff147427a4b99877e2e62743c3c91d0d3bf62f48e7e9df718f477cc637099d3bde069821704fe1bf46ae86870006018a77ac3cd07b22f02773c3dd07ca327a6b3c1b30ed52f461418d66841f083c76c4b8197a210245c04ee587c60f946544e8787862f122d0c6390c66132a2cec5a10c66167261bcbe102ee2f725c3c64b0ce92e160bd8e8696f32de45c38b7302aa2e125bccc3716f2055c5cf4c3782ba054c5bb4b8b9dca19a47738bce971301845c483cb07ae30da5c4c06100b62e2c1df8b889de7193c3bd4ef1804600541d14bcf80c2016c1e483e3179d3bbe32b86689ddb11bc2444eeb8cb23b72774c65700c2017423a84ca9dcf02f405c86570a852e76030805d00b62f645ce84a1179d3b96772866e8d4f07ec353812e9a03340433c4ee59dc61e4c3ce84d11a36340668087849dc719643344ee18f460ea43cc4edf8f261e2c18987909dbb017c02e82d3061d3b6e2eb85d90b313b6613f876a9daf12d409a4ed5835e3b4e14381f480d7011c0354ed199de0eda767c7c70f7a0c7c3dc4ecd8162))) (q (ReplayFast.packedGroup 6 0xf9c12689e906860d2c47188d91c2a0e643a787530e7a1c5c6308411038e073403f8279056a224a126c2ed08fa140c12682450a2624d428a83e70aa223547ac864711ca13a41ce811f034e1f1449988ed15562b941cb85ce91cb3d64472839911fe043c7cf48ff8c8e22ea472caf311bb0c7c555455185da11f4281824d048a144c49a851507ce154446ac4d1098e3ab478645518c8e1544274839d023e069c75b884712062b3448b8b4b0726173e0c98c2e8aa320043238e3b0eea18ac391848b021e3cf2176c5030c8e091428989350a2a0f9c17688db1f16134c7ac88f915f615442878f5116091546323850f1c362c12269c64716163cc45848e3b1c8a159c2f28f951ec50bb62818647048a144c28a83e709a627a41a1834b11c6237446c864f0ad63854237874f0e821cf41768c6089a7140c32382450a2614541f385cf0a1e15442688cdd11aa3d6447f839911ca243c269890091cb191c08788e509be2c8247fcadf09a62b9246ac8b71e622c9c2698b4a916f2d242698b248aa3191c12288b71eb223540878551157a3a8c56448d59202235447645519eb2191c087893315be154457248b7916e2b345938b4b122e15460c9852d167a154245bc647048a22dc486868311fe28a6296877f0c9e19e245bc647021e240a2e7c5030c8e0914289851507ce173c7ac88b709c624845798b2f021e0e64472c46f1eed22de7ac864714522af445b88e494533d643238a57021e0c7c5798933873222ee727848e8b9f140c28a83e70a1e173a45bc46f1ee5173e2e78801959a0c7c5ae45cf8c8e091479e810f0b9e2aec7518ac68b9f091418f8b288a07091428989350a2a0f9c7ad85cf0a1e140c45b8657098a134449989e91eba38541cb87530e2e22ec1a38800917722cc45d89e188961032499cf5b0c8a24cc51f88bf1406284c0c9844b0aa924ce3228f3f0eea283c75b872311e30e4c24748b791e227a47ae8e150e9e1c7c7a688b7068e27d449989f8916f22cc45b893387323bb2478c64511e228fc45f8a031456064c2698df491e3191479f89ff147628a42698e208b9f143c2e748d588de0e6474845cf87ce144c28a824511aa3d6c32289350b9e24cc76788f10b722912499c64513ea27fc4fe88b114060e6470a84e11e7e1d3c3a9871f0e2e057e247815f082123c67228e3b1e7e17942b3856d1486196c2cc45cf8a26145428183e7048a3d6c71588d50c8a24cc311843507f618742f28dad1c5e278447885ce9c5f0b6c7324e2b93ea27fc4fc8a03073238542378f0f1c79388679f88bd147628a470dc1931beb14b468f4935870a10f41fd4933856a24d449983471f1924ce79f8932965324245948b0f1eb227c2594cb291ee22d4a594c6471e7e2ca45a74b3d8c8e1a0a46aca49120a3d645284419862229f207ac2e70a262cf420c827504ee0aa415a80f51af203040c38401037223526bcc14d1be935c60c3818b1df20ce2689c5291ae12d36294877a967b0ae420c8274963709d413b82b503d12c362b58eba953302bc0588b4c92ab170c2d88954952f064c43b49ef8c9e14bc3bd49ed81820d924f5cf8115a527a67b08f5493cf14b458d49e58e5a38c2497ca4f16a5235e191892e91ab00740f448d3863e3d2a468ce15065b0c7c560402380460cb2467c2b104f1230623f80309173123c24482f3090d0b9e29082e6915f04ec28046f98ca219da37bca2313ee0c644ec46279ed227fa2e8ca491c722902198c2010b390cb605e840085cf144c12283e705ce0cb41988627119e0d2c19e88d10ba215ac46a45d18ba21d4c3998f890a32234a313c8af0df21bdc198824507ce189c28c89ea915f1bdc457833113da09141f389e71e7615ac2e887530e661404460813d117222c2460c9e511733e2470e845913d51bde4f4834111710cc64608ee6865b144c173824507ce0cc44f7832d11ae1bda54ac65b0989235e3238f3f1c422c3448c8d1315311bde323824507ce3cfc7108b3c865b0b9c1988245065a1bdc32388d68def09141f386f689d313a4548c65709891bde37b864715223e3c54b46f7827a386c37b87330a0235e2196c51305ce0cc41228a950c8e0cb2689c13d0a02344c70d49ef93da187430d8289086a2d324f6c441052a2d32198c2e70a2609141f389e70c8a1db439589ef1e7e0cc44f68a31027a22f24f7c9ef146a22fc09e8500969b096c0178400968b11c42708f891c5e1cba589cf9b1171247e18f883a9227138443c49118c7218cc262462d81da11a2173cf990c5a144c1f382e692130d2c1a188e6920b230c1a38a0485cf091428c82e6920738ec589877291e7110430448f18c963dba173c8f30c8e247c4788647120a2d341a58913121a24444818e350c9615ac238874f05ce1d02482c909168a38ac31389049c5f1c7c178848a920b16d44824e2b8c4e242a5a2c6470696043c7bc8e3b0ee61384589c62b1c552426589890912312c4e323834b021e3de479f84e11c5e2cf248fc91f16262c542da8b0a923f21e448f8b45124216d448b4b458c8e0d2c0878a4f09c23a542da8b3a949f28845a3491f968a247c5b28a479f1211c42708e2c91e7293c479880b148e3e842da862714613e863138a38948f28dc5238e399c723e22527ca51148a16d45274f3d8c8e3cfc79e88e29f3f295c4724e259c4a058a7cec4df1c5f) (q (ReplayFast.packedGroup 6 0x1cf42d3857f123a18ac38984888393010447f85150102098c1f384d304c624d40e483490c8a1d8c3a886830efe24d41f3826503a6246c2b688f1122a0fec32a838b071a38bc2cc88c909d3179437c42658ec61d4449a83e711de23a44788b0d0ada0fec2f288eb071a3e520e4c64507ce228c45388ad1e3a09941a188a10a0a0d3c0e48339113a1dfc31d86510cee17942f58f951151134e28a8801069213a41a784d303a63d3a274c34909d2074c18f88e29003145418f88a1069e240a0e4c56b0e7e1d3463085cb03921794720426391360f9c45f82631186141419c85678c6e19a2131c8b3117a0e642b581d3068a22c42dd8891057e390431185e50892172c719840c83a70e6432287750ee63cfc38b873d0822098c6304081808202040e9893507ce20040b1c10f0696191449a83e711ba058c2b340e38c8a0e64071456795d62bcc2b382db0cb223c41fd88e587163b0a46ec645134a27344ea83990eea1c8c247848d09a211b42378a9113692006331810f0696191426b871101061dd438b831508220e64543834f10011c465758567069e237226bc10f069619144d289cd07321dd418a87231306123c24684d109ae11b475689b483a719141f38a1312ea0d340b1c08303a5057e3b187510ad9020604088ff0082043c1a5864507ce1dd438b81630e222394041815e91cb19143b187510eea1c8c33886e9126a0f9c2b688e5039e2c3417a85e50c5e0b3430d848b086a13441fd866f071a2bc4532865d0b3123965778d1515d11c461a586450ec61d441f388e50e2227442b68d1513951c46322871091cb1d8c3a8893507ce26844d38b0d0ada17944d187b39f2a186c35ac38d0f65058e322834b0eea1c8c38b86710dd21ad408783e7062a143c282833905b623944918a6114fe35cc041840f0a96058a472c64511c9248e0e7890185ea18bc48048e5930225e4388c39904c915b62b685eb0b95020647f893500820f9c0408505067218dc31d82db0dcf1914388856b0dce0e64132834d1816258c32889230bca17ac7ca89728e2329244b889df069a3a34328868314861dfc6038f9484cb1dd458687170bca346420641d38eea1c5c0afc3930821020647f893500820cac1f3850f0a0a0ce431b863b03a60994373839901020d344b7864b0e221384206815f08921dfc463cc070c35020632280811e7d099632289710c960d343418e8d0efe290c472867683a70ce431d86370656099446381d30dcd231e0a8864513fe3d7451d84e10326231a491cd3f0ced1c463258711197a19dc2dd85e51c82248a373c64512ce0d343738b0d11cb17942cc41d381020d341a3896481030e6432287750ee62c3438b873d050a10446308083010206c473385bb03a5099632288e5068e3cfc72286710eea283c4b885e50db61c5c0418265081e24ce14e8f7a921b1cf46304903862a22722b3c9a514c6073c1668dfa85db391471d8f3f0bca159c1768f9514912406271848a855325d41a682a891ff010479988f107f600bc12a8289052a187c287846291e310d47c848e592ca280c4ff834d1e7d0aa63228975148a284c1cc808301c71dd438b84108083144c28a80410a0a0ce417082db11ca0aa4071836491cb02b406083fb003a024458d4747838e073413982b512811d163a287470dd21c8c465c8cb05e923667568d7106c90aa605780c305520fec13a801d0121038e15c827304ea012c04880e30c45232e317848c918f0ce416d831913be2c342aa88938bca34623e2c65d09ea1312373ca0f142217ac586455193e2287a281c31114c913a618f88d8849b10d47c14041849a0ae427485510082093428186e7162a1ec61a78f448dcf191c122851507ce3cfc1a585b911f9154612682b90aa213a668a84e88aa30104126850305720914289851507ce15443738921069e232a389c4d109ae1c4c48046e78082144c28a824d0572140c1f382450aa21b9c1cc86470696043c1a786e50f622a2c166877505ea1c5c3e247b18c8e0e641a5810f0eea1c8c271848e8dcf2bcc1a7831514c515463238f3f1c2a0d2c3a787530e7a1c5c44988ef069e134e18a88c68083093428182b90a2614542698b0b15d6245c087834f150e0c545ae8d150a1e32dc5a580410dce1c8c72c88f119922c9a020c2cd122e0d2c17a81c7062609e44ab80411f2d134e12685030c8e091428989350a2a0f9c26988f506960d3c71d8e451e6229ac2b385e516123e547a944d3849a140c12285130a2a0f9c3d8834f1a2a1544269834b0f8115465308ae90ca215423d8c24d0a06091428985150f62134c1a5891b069e3d3a269c64707ce134a3d8caef069e0c545304551848a17ac7b78f348a07093415c824507ce15442818a1f1c2a1d443c1834f0f6223562f2861c8f631be44ec45038a261ec428147b3886a0fea281c7b30a051c4e23e8a9482bf1c4c38e815e8f630ae412283e71c2a1d3c3a9873d0e2e1ec4449c39918c21f1620881c700fe09e23d8c3e7048a38543a887830b7228542e78d151421173e2f58e7e8aa309343d885038572188c70f843501da3aca274c6230c3a10d46d644d39c8a1dd42f287171c3a11241c9840c85db29147988a42849b091428989350a2a0f9c281864705da11f412688db1f16134c7ac8ad70eea1c5c18f8b1509d22c141ca89e0849b140c12285130a2a) (ReplayFast.packedGroup 6 0x1dd2042c041010a0ae412683fd02af03d4173808c810b033c020815702c60212071cac5063a254a042c25d06560f9c1fe84350882038c0e88acb169e021457341d184ba19140e882a91f121cbc39887330e7a1d443ba8e1506860914556874718c10aa65718085158907463228acf167e2bbc1a18e9c81c7097419581d1055211c47b5831f154e138c07142a995c22afc5998085868602120e8c64503a2098e5a28a2083a30cb418f85bb0c420ad449e41578082055c0b1c52101e9055e67f83e707fa0ffc061843508820e2c0ab8a49142a28e452084710ba2038c12284d111b23ce20abc80b02ae048c2dd8621056a24c20abca3102473e2429487330f0a3492071c39909121c843a187150ea231842088e15038e01fc1228276819f055c0678041024619141f382a9021e0d2c0718663069e058c28c81d104c6073c3b9876d1a1e1cac17a82cd15023e2453d426387ce231a0e8cb4b16760f9c7ce40e385520d2c087864519fe0f9c131851903a2058c388834f062a038c54342638c8a098c49782ed8c8a1c4c0e787731a1e1c7c480426384c62d72154c64507ce28d44ba82a9069a0bb2091c151019e27a4020815706a622dc4788401005e00b400e81eb024623c4200837f0cc6043c67f83e70efa103c4658645039e1dcc61a8c331a1e1c7c17a862f0782122a465c10f118f26f47ce89c6881f103c566477d91e23842207c77d081d22de32283e7123e27545ae80e3149e2bcc28c8b528e2726f452389c68df30e5c465435382a227a432283e7146a0aa4176c76d0e563e2428c8a3e82af01040a880f507fe00b41fe80c3018210d42208e1d1af2033c4f4838d07160f9c0ab82ed049a0ad47c989ea85db0f9c02080cf02a203d41fe8435088238744f4891f02ad098e59d8a471695055e3228a351426291423883990ee61db43b1871f0e561c54246850102ae10420acc2bf1f0d033e0ac81510082056c07a80cf04c60d2c322802300fa0f9c1a98b0d0bca0bb21a9c3e70c8a0d2c3b6874b0d061dfc1a784170e26194446342638a320d2c087864507ce098c3b9876d1a1e1c7c3a5831512460d4c2f285cb0c560d3c24584e114fd0d4e011807d05db186c30e843506a63432131c10f0b72098a067c2ed02a2056c07a8159008214641a5810f0c8a0f9c45b8b0d0ee617942f5871f019e33fc1f386f911e210041c68f95138a3e744dd48b78c8a33fc1f388c311e210041c687730eda1c7c3a5856d11a217942e5862b091613447268cdd116d23467ca8b391f3a2d22464c9c11f122722461c645169e288459f40cf839e0e5c06742ed82b201041f385b905da17942208401005a0d2c0a8864511a6230c72242ed808205640ad85b902a20f9c30d843508b2234c200802d05da230e12282db06720d6c0a642ed8c8a0d2c3b6874b0cc6043c0a888e1148e2342131c9b9148e270a0adc041116505660a8804107ce230c0ac80f505da15ac464841702b6098a464c64507ce1d1658685e50dcf105c30d42ed8082230c0ac815101ea232402088c30e8a05660a88cff07ce0ff41ff80c3018210d4220802f005a00741c6814d0246056470e834f04aa3c5431b86e682b305441fe80b107fe0074048837f005a0304061864507ce05647ae83ff005a0ff406080c319fe0f9c6bc824505d9230e2dc88c282b70d343a987330a32056a457c8af06712376663813b05960ce2461c151008222cc07a88c311930d344b848c3808222cc3a2c64507ce1d12459c8f107f9056e4b68f8912dd05660ac82451af105660a88e151eb21d4c58983470e6614044fa815902b60e645f547458eda1cac5188f890a3228ea2f8c4a517e9135e1228e1481c70d2c07141d18696043c26b88dc819f043c3a28e74810b0e643228b0d0ec63cfc2f887430e2a3184208840d03a2399c06780848f0715b43a887830b9d22c629686749153345430648a79b22188a452c52d0ef5228e16d889d8cba0c3a131c2630b95226e3228e90912b0d243bd48919482362c51648018c8a1ece3b187431ebd1df67718b5c8083144c0204713951215b468a8a848df30e5c24784df0c3611644e446db9a1a0dba156c2c1055a031235ac4111d6215fa071c08301c513a61888a62881f0c4454342638bca186a040c31913fd010628a80410102098c45a88a511ea0f9c47c864706921d8c3a8856d11ee24d458685e5081e1ecc47e440f8b7622547208f4284c701040408263135a2b5c0418a1f07ce2c2c32383490efa1dd2131c0810082098a132c04b012d098e1f3826304ca191c1a583e70ec61d442b686b50d061dfc3ba87170ce21b6c27481cf161a179437c8083081e24cc13446f9926a2b543d98ad889d324d45878b0911e20fec1c5838d1c5e3e542748a6a8d6b24d41f389a9135e26ac58686550bca186c35a859884cb25a45038a1b069a020c3218b0d0eea179438b8d19081d098e32081c9069619c43ba86db0e2e099437c834f0e26020c207844904c60c545354713862a296237cc64106961dd438b86710db61be4041840f08923dd4131c1cf161a09a42f282628df30c7c5504265863e26341a7831512f5098e14e8620839316e450d408191fe145449a80410102098c0e488ed1156245c1a481cf0732099449086450eea1dcc391873d0afe18ac2b48489123a134e2688cdc84cb19143ba87730e46)))) (q (q (ReplayFast.packedGroup 6 0x43417d415f891228fc50c8a2f065a0e4c1f4864501c6134c0af44899012055e2018489143e0fa43aa844b02ae189426988ae8913137c24448c38726112c26f8ceb0edd22fe52e8313128922f61c9889a88332c0420c8a6e916f394419c46e794d21b9c2388a76916b0d1450248b38726341a3aaca0712d21d544fb477d862a2072244c4710726112c244876f07d21c743be8e30915f14a44f28ea88e2b11c41f484df09130e4c2258489081a1c5439048ab88e213f2454c4711981229e2388e989127105c502834512ed1ff643e84df10b9056e0ad87fc8f8b1f1426f8f408f8b224c27187c491272bdc26e8b068fef0ed42ce47c589aa2c8a3d8c05b00be09023bec52914691d561a285d08e8f259c1a289f48e8b25ac1a289f88e630b54393c11705f51c4e296852914491c464ba8345140517461f485d08def137443042e185c20b8c018415b8dee0da40ad831110491bde0ad883e8a030d0c28046e794ee297c3b6872b198119ce1bf83fa8c63167c2cd862f888a0ed22e8c76d0e5614a475485a78c521dea2bdc5bf0b722d6a2b6c3490fed024e1a183491331008e01180930a3a22ca2a8c0c313d914061a4899288db14a44f344198a52346a20bc3430692266a208c65d0ae618fa207c04901c2023a1ffc52f0a522c8a1c6c41915890d4629482eb8c960baa198ca01068a25ca196c96f068a27f2176cf2f0671056e18f8315102d05660e7892681eb0f7c1ec83cd1939024e2888022810b0e5473a40418cb618fa011c15b010a008c50f804101ea024c1a7815914de0c4c4a74093956e23c4200838b071a024a07ac0850046287c58a87b1010a008c2a8409384c62312011c2ed0082008c03e8093082e186c45384410659024e07a82ed01261484042804111b623c4200838b071a098c1f386e70bca191c5868f57156503d61768521010a0f9c50d88b50c8603d44b4834d0e890bb60498085008233fc1fe83ff08820e347ca82ed06a20cc21a9c2bf04790d4667f83fd07fe11041c68f95086a38741f38621057e0d4458485bd12990d46323856d0ea21d8c1a485a913510cc650d85a914390bb602083fd0186024c06083ff07160e341b2826385b6196431f4157942e28641318a1c8127055c0498041004601f4176844106a23e14196c623058637ca176c041004601f430d843508ba07261a88df28127055c042804119fe0f9c1fe83ff018610d4220802f005a00741c6837f1c3a09541a781c901262c3c70e89af0692191c58685eb162218842ce82bf0409024e220834f03920304049851b029a0ce431b8599062a29ac2d38a6c812710d4220834f039202c470e809303d60c545358a5914ce29a44bd81cf0a5231fc63c840b181d098e294816283930724511415780821df4042815700820f9c131856b05da2abc55c8ab10a52058c55a83310bca0cb2198c5cb1a7a2e1a196c085008233fc18a832114a60cc449d42ed8c8e33fc1f38343063e2c0c583852902c61dd43b68b110e6632f465a8ea91a362bf423687c514e10b9e15a827884c702147be8157810a286c0ab8519010a01040ab8e5307ce0ffc1c582e704c62872173c5eb161a146c46d4157810a28640208a170a52288c32589f71ca60f9c0b18a1d05ce055c4b482eb868a1dea0abc08502ae0ad446b42e7808202141ff838b04c738bc37b41638ada34f4154412388e211bc58f40cf998e0b3452f408580821df40208085019e0f9c09181630a4222ca0b1c645121e241c45f832d1155048e0208085024633fc0b183fd07fe02c406084350882093400e838d06fe0ad47ca806504c60b9c1cb82eb0a5e14a47628b2085d7329465083cb17910b9e5a58aeb0a523a82131cb3b0b522d02091c12300821df2091c08500820b9c1f382eb02460bb41318b5285db0bb42dc8b4a85db192c7c4852909c21ccc39687850e7219d4449854e85d719144de8a3516762d1c59a8349039e192c27082ed0eea1d8c391874305d622e4243857b198d0c761cb889a84c7191413189d50692293a173c041010a0c740ab82b905cd0c761fe84350882387418e42e7810a033c29082e6863b0f9c091831d1eda048c3228f890e66098c3ba834315a50c763938ac2824728d45288123147d0b9e7cf88be810b021402088b3082e186c453844111510216020877d0109057e4fe896f147a0d140af42a98bd6193433a40e388e2226a042c0cf0c8a01041f3808501c60aa4173831d0ad60d4c238840f1f1213ec4648349069e2c343b68a830ce60b343aa440f8ad61ccc3ba8349069e261416686510c610d4e4e0890b0692074c2908ae2863b27441a488c285cf0f9c2dc82e704c60d3c7b342e7862a0d3c53c42a987ce0aa451c8a411f1214a4399834f0f0a346c4f142a9916616e429088bc81c70214322804119fe0f9c15480e305ce0c744cd8acb065b0d24510431d8b720c72131c64504c50c763228263158d0b9e238864506860c7c461856b161a3d643b682450e5613ec280867311b9038e0718ac50b722b02071ccff07ce0d0c322831f11862c3407185e50bd62d0c188859d040229f2154c2a905ce281409189fc85cf1914173897714820d1451042e788e219143258123147625bc2b583451c761db466382450e560b2c45742a98c8a28c451c89fb12da0d1458685a70b760c642f28a3312620cc44ee41d1868a) (q (ReplayFast.packedGroup 6 0x214321851502c629445a383490a521a0c3bf834f1a362a2a0b1c34f02c6073c32183490f65058e04289e3147214a468d877f0e3a36643b7415f810a1fec28a808502b2024c0b182db02ce14840af4163810a222c321808502b2024c0e9876d0e561a0c3bf85150b9e058c290815f15c62bc447188a709fa19742f2813b08d6166c0e282ec82c7190c2e880cf039e28e20afc1d302be20740b18aac84c30ecc2d141d3882e22d2049c093010a222c042815905aa074c67981c71a0a04ec453872f0e7a3184290884c83a70214462887483a311fc73241cb8a5221d20b3cf2114a1058e2818a1482bf0e3451c4159810a2172067c6430e41024e43e8085810a024c43b4085810a024c43c40859dde14540498085069e14840af815902c6033c4d98adb07d2074c28f8af6819f15ac321864f08e614bc66580cf1419058e0b189b30692289a0b1c34f0ad6190c297880b08e60d244cf897f07d20bc470041598ad6190c5178b1914ee056432782cd0a3e331c2378afe82b328bc1a489b6810b1454049816302ce148432187630e8605644f789b3144e021456d4159945e26dc0e781591ce9059e280832c82c71454321809305aa148428f88350fe20744436873302c6196424282fa82c70d1416a848b0eda32f437381631152346c2978ada82c72bdc2978d1a82b30e5457040939dde058c049815903961454406864704c2059c59d426182c605640e58515101a191c43785d1114a148456e415982c6024c13085150a7605643f6886682b3190c0ac85d1114a1484421415990be190c3b186d90e861a0c3bf82e5069e193c296867511c221cc290802309ae22fc0f281591cea31f420485c904ce1fba0acc1cd02b1059e1a786830efe14a40b342f1859a194c3a0426182c6057c28a87130a42204432186830efe09841548d151465098632185d1114a28220b1ceef02c6072c40683490fe5072e049834f05aa22bc17d813b028e045c437846d11ba19e43bf872d1156149c57c41638126145429d816302be14841988529069e072c1a4826100460bc40e6831d12fa249432884d6863b14a432784d70f910bc629482f1133a25f41f4865118fa135c0f242f18a52193c26b81e511d231f2130c51f05e1072e1a7852911b60c7413084d70f96072c3f2431d869e236c294831d0046135c0f2841889af38a40c8866f09a2395433c441998fa0fa440143318ada2042178c34f05e20bbc130c2611a2a292a130c8db0a5219d43bf874d0b9a09843f242f18a520c741a487f90bce34543018c8105e2311c737804d1b890c76294834f11b634543018a4b190219d43bf872d0cd218dc682813b0a4e201a0b3cd8b1a3629d20b1c5150126057c0b383310b6e0c74290816306921fba0b1c96d1416345451982a902c617ac3bf87850e7e1d3439d85ab0b9a24c41308e291cea06442028552866328d41a489bc863b28dc1a489be82cf1c3c1a4871282bf0b540abc8af02ce0bea049c5150a42024c0ab886f0a3e211c0af864510a9057e2e8888082af23440ab83451342273428f87151351055e28f87511565024e29085150c86135c0af85a70126055c341877f063a174429488c30a3e3b8c20c431d863a284c77184e8863b1fac32185290ec61d0c34187390cae147c18e81cf1cea19b426883d50a9d0c76321831d0ea9055e3a38343068a1c4429483e902ae058c2738cdd12e5024e29084d702be190c19880930ba220ea049c51f01262a82198c52109ae057c28a85a70fd21d142948a0307d2055c0b184e719ba0cc23a2c98b069227d22d3c6430e8a1e0429485a70ba21a0c3bf8d1b0fda3b8c53a47ed8c8622922d3c3430b4d02160e780848f031d1432187470d061dfc2948d1b114a3b8c52d47458a521e043a2898f13320fa40b18cb5132e1cb466e873909a23a923a2c6430e8a17443418a2915791d161a485a78e221d141f485a719691e06294864313162a8c44a89f482bf14543f785150a42135c3c0815f146a0c447718a7a82bf145429084d70f021fb428f8643068a1d8c3a1885118c2073c0af47ed94160c447718a5c8f03190c4fd8aa5158626441a481cf0ec61d0c63088ca89af190c29082d510661e0428f8529108223ac1f485d102c60d143fa87ed19ba134426b48eb91862162420c7eb10820d1418ec47109be0c7240ec3e903a51e0677788330c86145446c87811dc620723c0c6510f021dea419c83b1066148416a882d11d6147c41748eb89be135a419c515106513f62948339027613f2474c3e90fd5238e32285290d061dfc33d48e19b162c742f3867a8b4f1ccc3c28d8a89fb169c27e48dd8c9e1944539470f8a521c3a46dc64f0ca2276a46cc5290a5a217a44ac64f112917362b585cc914b193c452476f872e1dba46bc7630ad63a7a468cac1068a26e2465c3951cea073c28f898c881b0fa420647e986921fa23a8caa90e2a2b32390c90d0ee5024e3908a0309be0e5c04980e28e431c5441644d787d20e643b7892d0e4204ec3a884d706711d1e1a1874691930e241de448585aa04440b382ed067200bc24281c28a83132426584430a81231e14c8eca918b051c45748178182118a3c0c3450fdd189618d881689c311fc31f44898a5211c416a84e109121e0469244898e3e1222245c13b0c491226244848a915f0b54312cd0519e5134e26c884e8913) (ReplayFast.packedGroup 6 0x24b605980b51dc624b204cc637013115f65f1857d17d524f62878542927702a46e3493380fa01ec2f04931975a17245dd492f80f601e472547018ec21c0473e447d88fa1432496c07b00f219a431b8f14924f080415a823c924b077413945a38b4633a42ed4923906e0c7c406491f8b721f72190c3210fb92476272885292371a1c0314917910a24562db888c9017204c0e788848bfb17f440548518bfa187206dc0db10a10cc61f48330922715bc2ee4251849e09440f3490f895e33a2283c2971d950e2e1c585070801243600d8dce9213012404b47f98ff200c23a0c47d0e81241e0bd817502fa312a482c17b02ea2e4a470c8dd04422382253ceed08de129a481c2c1040e1fb62b787ec8f7b17d46dc47bb8f7a1f1c18c87ba84cf196c13388af006124066848e4703d523fe14b820491f30a5412d48f7886e0eea47ac201047906360c6854491e32fcc6158155186117062e0895b0b6e25822e0c5c10b7a2d7a46ec03911b923b610b884091d700a41d048e98386094a471c1c31a1123866ca829e91bb088403148db815a03042324673886a19ca428c2811a6e214246cc1771ade35123dcc27d05450a460de829104090576179815d0f7106a607281a88d0b04e409b80ad0d09235e21e8385077907960f28db111a70b4c02682fa91a30034009876a9197356411d48c581f204da461c05103d5159e2b382f8917f07fc06248b585aa18fa457c5710762167a08bc1171a4522ae0e3832e915318f431b84c8914f060c07281a4912b18dc17c48818ade166a3cec24d0bee176a3aac5f70bb91a96028875489b7190c46b44a3860638120e2c0e900b6063c352416580f60a44062412784ae094c0e285da823705fc6e54037823600dc33184f28237049c3ce4037817a02e42a1879d023600dc093c8950f5500de3cc805d00c2017c26d8881173a32ac6488c5d184e161c01b411b803e005409087990a221ed45c580bd0172150c3d5801f002a046c3c8864f0f3a136c02f8c9100ba31740308cab094605945ce88a702ee0c7c1908127000635fa453c79d09b6395a08dc151023514b6296879c8caf229c32b88a9017a02e42a1879d0c922f3c68048a78f3a229c32b84db0f3122a632b88810f390596692830302c9229e3d58657114b1e7444ac88117151ed63ce852d0a521ed2440c52d0f31195e32b88810f55123e087848e91031e4432f83150f2521e602f805d10ef18ec319830e90cf0ae430e485f8cba3b72328c5950ca12166484890490a30a047304843860635ea420c6cb0d16018c00281f4907701c45c2445988b217d41fd4835808a3472419c2b7054e031240ec04f073e047240bc1dd05f1204616c82fa901703b46c1480983ba33ca27ec4fd0a66244c42c427984f209dc153825a8e533b243948bc6900304c4265872f09911fe633687108fef18d431b810a8c631974100863083430684714448b8c96122a3f8c5930c7d1fbe32e859e8ceb067c1b74627857e19d40cf8e2887ff0ffc3138b368fa3060c0b844e18cbe1382312c6250fa11e0e1f487828fdb17d42ee47eb8cb634423aac07d0ea91fa621c85428fcb16742748ce88f9711f475a47c989d21fda3d9c28904a51e1605688168f033b3433a476f836e09623aac37f00611d4606182528e8f0ae413c474588aa187a3a0c38b07f11cfe31e82fa8e770c3c0c5813486a302b41a8473985361832397c443076d1cb62528b848e57134426387c48e530f0c5e647279c0637fc31046758c4619d430e47218cba19b431f471d86fa1b6238ac2cf1d151bde27286f68e2702bc05683628e23197c688470f8bc217e412946e7822200c236cc2d705b200c2336c2dd0cd913fe05d84fe896f03041db44ad896e12b431f46798a52270233ac43b08c519b616f80308ca710e423146518532081a326c0571ded189e2968b1e8bcf118c30f45d18cbe120416f863e8b9f19ec73f8b430a522d422d3c8090a5e201a2b6c8d910da14bc43044d389be134a2a9c83f104a0c5c3f1454f86320c8c3e6452789f2369a281c231045a08745d7450181fa03fc31f44ff81720d8a049c09305f1137626e84e3109d13f627184dd15f513a632d859a89ab217426a886a89cf314c5ca83cb189d135e18987e2898b132c6fb84c48953146c042448b8c9e19345964489815e02b41b2448593a6073c526446d8c6e19aa22dc2410eee08f2229c5a916c5106632e859a882f056417c44098bce22321a8c0b10a890bae22d84530189058e75c8cc0810b058c43b816305d6021416d82d507190bae175834f06a202140b1838c86a31c9c175834f010a058c1a8838d903e0c5440643518a2a058c042886f09122152175c08502c60e3404281630a2a0d44393808502c6145417583518812190418f897106a228c2204c641132a27fc56083491a250bae20484170c820bac294886e882f26a424489b888132acc2448ac0871b0b6c16a88d30c4d0cc62e58eb909fd0cb62db8b54863b196c31f82f18ae23c62133c57303fa167a0e9c0510742059e01781e682cb1ca425441638b72021628f808482bf145443a415983b2078401840939a0a059417d4085810a2214042815f1392024c52081cf06922d4c400815882bf024c04281590c86057c0b1897713aa15ac0428515138211c4294834f130a0b343288e971a35058e0af81590126))) (q (ReplayFast.packedGroup 6 0x19945f684a509422fd45f9844719ca063c4708185135603c2332c445077917be3d0827b0eb62fb411385c587a22dca1bdc27d050a2fa45fb80ef08763682113c0e7046e019402380450afa2f8c11b82270fb90de61128be286e703ac6d942ef87962fb2174c299088a181a0c4c22703aa2f840bb82e917ca0bbc3658cf5025a351424f84a5031239aa177c1af0b0e07da174c1d517c205dc5b4829706e608dc5f4836b0f4207145fa84a5025a1aa435586f30e120c9c192866505d20bbc2d883ab06f60de21b9c29701d207545f081771276335c03281c517d6006c5fa8373040e12942c08705025906265fa81890aae1fa20eac9d503a907062be81c083ab03945f28f13041a17143a48bf31b7e26845f685ef19c21ddc5f3801d00662f8c2be81b31bfe16045e886c70d82075412f89c917d11d266df83d917d517166df8beb0b8a0f645f945c597ee27645f58be50b0a3c4c10680e51b2e2f8c2be8ed507860f543678bed17e21d2421b85630b8a118c3318efe93b32fac307861117e20f645f9856319b227624eec01d00cd27564ea89a117d9276e4cf8bf093b30f0c5f649d580b603940c187a1052e031421b8bf11b7e27361ea8bea9397376409649c99b7e2fac0c1836d1aee244e1ea8bf08d4f0e945f745ef888a039402d8eb280171e842c3858517da367c5fb40098012002c353453380e606cc1078ed917c6083410b8d4916e513f65fb8431086610b45f68bf517de12bc5f98913095e24d467f851d0a6633742f784fd16a6137c58a49c780ce2dca4e2c3e116e526962348bf0854305dc1848bdc844701cc2ca8bed00b2031c05880ad015e02a44818b7301d203944db8bf117c22fa4211861704fa097c11182a102f22fd449583c717e5240e2ca89bc91c3031c0738b7301d62f844708be502ee00e405880af134a2fb448182070416083418080630d0e1a8409683050616127c46449a581ce2dcc07783cb17e1240e01780b1076d23860bb82831361237e0998bdc849309f412f88e11ab609223e5c4410257160c5fb4079852e00ac08380790c7e1c4432d820a80f303cc016802b00f2127c14b805f0b1a081c105820d06021f2c5f3812b0d521a046ff8bed11be33946ef8ecd018e183c4818be9134a270e5f089c1933e39c23e5c187060a0a5c0de833704b617543e58711029d26fe35089bf06020c240968bdc937f32fc4dec3d117d924f62138bf08a9b063c159c93d0a89037619b80dd031e0a4c1b3830506160e2431f858f0e5d065e19b80dd00c2063c2218e6d018e065c5f480e716e60acc25ec9b117c90ace66282b305223a3c32e83050b1e18fa0cbc33701ba110c0c78e6d032e2fbc674850b153212f40a785d91a2d065e4de833701ba110c0c78e6d018e0a4c02a807508421a7c34a819717e637442578beb1ce60ed41ba83ed005e0d762e3825a832f031c02a842100ea029c35d833700f615340cb819902a20da47408f4706ba0064016856f0e4126f602a83a50e5e397c5f7802d17e63a040a881969377127c4de8585137526f63658cf5060604b24ddc287060607e24dcc00f03e9084610680e91a9208424dbc05b01ce03124dac301061235445ee49b387960f3c5f8855717e5052e0a8814a935b09fc1418be91b4a2f9a4d5c43b0aae150a1c0c3811cd126a602f88dd00c62f8c01981b5007600c41c08bea934b0dac3dc492b82e605dc0ba8bdd17be12c4080813492530c245f2427186d606620dfc1b517c606fc73141c197ce2f8c5f4827104be24aa0dfc01b005e07040df89a5037a071c05880e501d2039c5f48271125124ae111892a925306f45f3825f17e62fc45f0854d005e0ed425c8565044624a24d2c4b3076a02c403245f199ca17c24c7c42f131e2fd24d1c51f09d926866df838a933f0f2c1df8b731b7e2faa4cec3cb16e50e2e1e18bea8047093c011843f071526660398d66932f05cc0bc817717ea2f7421c85570962150a339c4150ce5265606b817904ad264e02d80e913231e84672498f8852108c5f78bf100fa07124c6c41517d5095e3098585043209fc4c5807300e2002c5f38bdf19f607d419b829304ba1b3c12b86fb0b8e17ca4c5c27f00ae1dac34e82a1035a06cc39a825d17ce17cc72e8d090b8e0ccc1764985887a01843098585043209fc7368be703662f4467d86cf04be1bec5f185f30b8e24d420a8beb07ba1ddc5b9498387c62dca421c84317b926061108be292ff0a8c1b58be092fb062c09c8133096200645f983c7079e2fc44bdccd116e525e6034821184222f8a4bac7a10c22184c5f88be912e70a343ad49718b120dcc21883aa923b36a426747fd8ffa2f1c1e58ca28ffb0efc1e28bd489c71ff4271891c8cef0be4691864b809a04722e7c6770c96173a492c2b5124912ce25984ab0c7d12e625c84bd1a4d25b64b6820892df03440ca496d8c0a090a261c4c30c7d20b62ca8e7890072134401831f105914262848b5892d7011c032476588661d9215dc2b5057601b24b4c37f074522062fa888092cf089c1188ba892cb061c19c44fb8c76175478a447188e238b427d4963820e052a4b0c0e71e1524b61ea8ca891e311d4020415382a623c23d0c92d0b721e823c4c07700f205c43c449578c6e18ec2cc494f925e317a4a6c201048124b649687ac928b0f44780478998021e224a0c55d0c45) (q (ReplayFast.packedGroup 6 0x339c058843505922fd45f882010c221f2c2528b2a873f00b4012801f00320a0c1608bf7050a2f9c7a482e1066e0c240858481090600ac65c8bdd06022f7c1408be904f603cc02385ed17ea14ec6a9851917e20efc1cf8bea8bdb13e42528e0d0bda2c72160c2c108761114303cbf10a630f245f642c1850609ec00f80250056011c062853104b62f9c13e8be9136e2dcc48186070582081a298c02504f6007c141802d00320b84298860d0b2716343f84531805a0cac141827b01e6011c0828483021212045ee840117be2fbc30685810b2a2fb4380854517e90a0e13d801f004a00ac0238be5050e09fc1418bf717d22f9c2c9853104aa368c304453197ca0a0c5f38651066e00b4012801f00320b842c9828717ee00ac2ea853117ea15342408e430982042a298cbe505062f9c1438bf70bae2fbc2e38651066e2f7c195827f17d200942c9801f0ab22f842938bf1014a0284079802d0a9613e473e86b30d2a1cdc1f8853106ee127c3178bec8ca32f9413f8be9008e009413d8593003e03141418be70056342415b8e268b272f941438bf7088a2fb400f85270b170f245f84527850e2fdc023843b13590dee1bd828317c912ae22085d31d09085602a805712522f72109c427086210b45f88bed17de01f43ad414b82ee03cc0018e6b029635fa108c3e117e508262228047051e1e844db41f7878e2fb20e0c28f1b05065e11b859c82cb39b45f3406580ca0df45f5891300ca03a44ee40658886016c023872f076a12bc5f9806517ca1e841ef8bf101d222fc0b24181808e09ec14081f682cb1e8402d804701d2335c6a481651b420702032c18100ca2fc422181d517c2011c3d080d9032e09ec13f81f7936e2fa20cbc72f0b02110c1da849f097e2f740bb806d133220ec5f3819717bd06060ea8be108860ed425f8bdd02ee127c3978581014a036418189ca81b3085410c8be300d22fa2032c443076a12fc032899317ed01960ea8be117ba05dc10889ba808f03645b9806517e202b403380471399036603280d587c62fc2036c0d501b20602032c06517ca0874255806d17d208245b9806517ca02b40348be3035e062c5ee8303042607da255c06517ca1b2c67a8592842727742c0858719a62fb2036c06504122dcc109806d053a08f2109c0ad0eed01b603682098426034410444598c3211a2109c9bd0a4e2fbc03a806517ca087c22c8173018202e4059874917ee0f945f9865107ba084c0318beb17c600cc0028ddd06fa14fc32d84ab0b02162c31f876b1db20b841418be91cee2f9a328c06517ca1a1c35085938316061c5ee8dd717bd149e293891a8afb070c12d4527882a1e1428b839c88b30304056852717ee063c5fa842f08562fb45f7838507ba0e945f584150f0a11642324527886615f2114c0c1015a11a20fec0d701a606065f081d516e501960c086a103fa2fb403286670a4e16545fb82290ca1149e06080bf041600bc1db41fd82e6062c0c3818f17ba39ac7818bf48303199c03287e902e61a1c35b86dd03022dcc0ea8237046a2f845f48be306d6035c0cc854703fa32dc5f3827d04be353a0fec7e900ca08dc5f481d517c20dac06b86a917ee02fc2c081fd0b2a164c5f68985054a1ee412e8be70316061c0c782551db62f745ef8bf50b8e2fbc2528526930b0304056860f0c2e2692354c2811309060603287e90d522fa41198be3007226847888be107a206045f68bdd0b2a08a45fb46a98cce019406080bf01a60f7446e8beb07ca0f445f18bf317da18142ca8ddd17ee12d41148bdc8ccf0194100866716e60f745f583e307a21aa45f849a180c603541ee83d117e223865f586a98a7e2fb2333c06504020c043f4823703162f741ab81d517c22fa41b581730cce127c09686a90de60c9c2d888388ccf2fa433389a091b30eec5f6466783aa2f841b580d701ee354446c86a90a8e1bcc19386670cc613cc5f9406d80da2dca032c18b00da2f745b9820900ca088e1f28bf28413060c5f0406596e61fa4068820917ee01940da8be30072018c34386a102e6061c1118e6b025108265b980d10fd205cc38282091356000400180390cfe2f8c140828517d223845f349ab8fd2034410486c31343061c5ef47e980d60834036c0ad00d91cb61168be88ca3062c5ee457d831e2fd2035c23116e501963288bed015a1714032806b008a15f43ee4705886210cc2168bed0d832fd44878bee845308340c18be1030e063c5ef8bf500e21cb45b982290d821c144d0472d886608dc5f482810c26035c1b58ec70d020a8a360c18f17ea10cc0c38bdf00e239ac0b980c1017e2dcc06882290e5a1fa45f64209860202b405f8205052208240da8be717c601cc14287050d822dca4d0c1b517c5261630982a292771c441da4229818202b405c8b7301360a141408be717d23acc0c58187031e2f845ee8e6b17ea23845f180390452018c34386a10eb23c1424f8bed1bba246e1ee8bea91c334b41ad8e768fd301c441d8699093e00ec3b2cddd17d51d2602982870b0a1dac37e80051235002e03087a1018a39b413d8297051a2f9c5f28be90366002c0fa80d30d9e1bec1f18ddb17e217244c28bee8e0b060c0c78be10eca2fd2360c1fd1cc517c60328b72844706f45f381b517c6009c01086c10b2a088c2f88bec8d8306f45f381b517c6127c01780270042) (ReplayFast.packedGroup 6 0x1c4159898a820704145fb818902050c3625f8ccc85670a0c5f68079005a3792081c10117be05d403c828317da00b46f2805917ca015c0808bdf00e2008c012801f008e01e406280c70d3a1cd405386b105062fb40818bef020a2fdc1b080f3005a1da418083670656050c27b84010b8e25d42f94283820a2fdc1b08025003e011c03c80c5018e01645f2805702022f7c038802301e6162421889c117c205d405383a10ed21c1c3b586b117ea0c0400983ab0a5e37f40a14103820a2fdc2168025003e011c03c80c5018e01645f2805702022f7c0388103004603cc1418bed056604c4681836717ea0cac0be8d4d1cf90ace1418bed020a2fdc2168361004a007c0238079018a031c02c8be502022f7c01180f3005a0ef42c0839f05662fd2141c10517ee01645f28589074d04161b08025003e011c03c80c5018e01645f2805702022f7c03881050206008c01683cd0b8e0d745f783f1061a0a0c31f85d509f62f9c1808131036634e436386c90da61c2c6b4824b027e0dea186c07907e2182c30780470202040c08283cd06ba2fbc1b08025003e03140638bdf004603cc186836706ca0cac1b48d0d17d20a8c36f86ad1cfa2fd4260854c87e3011c0808103020a0f341ae8bef0b02382c1d38bec86bb174c2eb835d0c7d0f36012801f008e01e40628105020600b439c86090b02382c5f683a717de0fec22e858a874f0d84012801f008e01e406280c700b22f940808bdf004603cc214839f17ea0e840ba89c2874301c43b4830112f90e7e02b807102fa1da405383010d620d9c1958e7c86f7171c2b783f10cca0ddc5f64361804a01e402c82c917c90d761868f1480f301645f2837500b22f941bd807917ce107c02b810117be01c4011836117da110c21e844517ea2fbc5fb817d09f2172434f869506b90d861cf8bf100320d821cfc37b00f22f9c20f80b100b22f940808bdf0046009421b8dbd08722fb45fb8bf50b1205f44cc437b80b20404082806d04f62fc421c84350a1a0dea1c1c3cf17e50dee5ef806d17e210d45f7843917ea13e421b8bf70b3a2f940368bf1086e2fb42c4887086eb08645f4821b12f22dca03cc10117be01e40be817517ea2f84221843913b62fb203cc01900f210f421a8bed17e20d86058837480f304045ef80710046107c02c8be500ae029c358869f0d2a01e405880f3003200ac5f7836104b60cac73e8bf5088610e45f68bf106eb0f2c4e3436197de2fdc20f80710046015c34f86950d3a1cd42e3835d09f22fd4221843917da2fc42c483770be611341f6435d883e00b400c83f107de0dd420183a117d501e620f80f300561114223844117da2fd45f784f91cfa0ddc03c42c9808e086410f8be9136e2dca141c28317ea10bc2158bed17de199425584c28507011c1418bed08462fc4164842917dd0b26305845d08be3af431f84c10a850a0e25f866484f7007c0128047018e01b4062843b17e1065e0348b728313040c080802d0866109c2188bf517e22fb46818ccc80b30c2402c40d7933e2f8202cc105020600ac105805917da026e2c785970c7d016608281030056082c102810117be008c02c407987e20cac1ae40598b2617145fb843100b20e9c106807103aa065c5f08be902ea0dac06b869d0d021aa2011c02504f6007c023802301362fdc01582830312082c2ff80c500f22fb41e4828597e203a42e2418981362fdc03c8bed00460a0c0798025008e0c0416f81890b0216342ff85930e2204142418bdd0a8a2fd47068bef0bae2f9c1e4837b17e1062616f830101362fdc03c8bed0046171c14180a504f600b400c801f004a00ac103828517d209f45f385d50bae0c24185863f17de2f7465c810906ee2f7c1e88b73046a2f8c4da83cd0d462fcc385818907460fb47398bf0850b011c1b0409b80f22fb4011828304f600ac2f2828117d2026c6dc8207030308dc2e2409b85022fa42f28079050609ec01580470136082c10281970591026e011828517ce17641408be90bca01e4141809b04f600ac18082df06120c2c31f8bdd02122f7c2cc82071296083411b8be316e600e4361407980460a0c03c8bef070606045fb4383805a00ac34885950ba60b7c2354181804a09ec00f804700f22fbc21e80c5050600ac1408be90302081415e8488830301e45f7843d00460a145f385d9005a0b7c49d407980460a0c050809b04f603cc01583e7073e0c0416f830903022f7403c8bf7050a0a045f38be91cee2f8c6dc8207044e08345b980390706351203ccbdd005a1654332848100f2042a235c7110cc90606195839f06020a0c05080f306122f742358b731a8a1a8c3568181088a110c5fb8bf5050a39f45f385ed866e2f7a0c0c283005a00940c08bf70b2a0eda235c39f05060c2416f802d004a011c1f18bf106f610dc5f38337021612041da439f850609ec012802b008e08143488bf705022fa43ad82370583260c5f84023850609ec015804705822fdc1408be9004608141b0c23705932dcc2f780d484d72fd473e8bee80470a0c1608bf7050a2f9c7a4833717be00b4012801f00320b8419580f3008e0c041848bdd0216120c0118bed06c233fc5fa8bef1cfa1abc6af8d50804700b4012801f00320a0c1608bf7050a2f9c7a482e1066e0c24085848109062f741a7828117d211ac13582fd04f60e7c5f784010046))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c0058bdd093e008c079801300aa2fdc097867e80ab004c0848be5001a2fd40538bdf02522fb40058bdd00aa008c00f8589021635a43b486c9043207ec5f481af1b6e2f8c5f883cb032d042e0068bf5014e2f7c00f8025008e01d45f7843f0a160d440624013801a2fd40538bdf008e030c009807517de142c2a2401382162fa4057810917ca002c5ee8055004600646b486c902362fdc14a8be7002634e208dc12917da008c2c4821903f1042e0848be502522fb40058bdd00aa008c147828917ee2f9c2c480731a763afa084c297043e00345fa8107014e2f7c0948bed00162f7402a802301e600b400f80250056011c5f88e0f08722f84062817701d22dcc084849f09422fcc2ab853d09ee142c5f7807506ee1a5c34c870b007600e41f58beb17c6100c79b4109801a2fd40538bdf02522fb40058bdd004603cc6ae8075078a2fbc5f5850b199d041e00f8025008e031c03680c508722fc2006c12917da00ac0a48be5052e00341808205020e07f40c08be8820f029c5ef800d060236245f3807302f500360a48be5052e002c5ee817f02522fb425280a717be0424083802301e600ac08d86ab0e12042c6be807300ea00345f38bef07560cdc2c08f4904161764095c30b0c7d042e0948bed04f604ac0854149861a05245f4812917da06345fb8589051a002c5ee817f094a008c079810b001235f20c6c14917d20a3c0c6812f814e2f7c016802b00e601d45f3812f17dd06360a48be9051e09ec0bdc00b17ba05fc0948bed094a008c0798d5c8293002c5ee817f02522fb4252802301e607f40bd8bf71aba00ac039807517ce2fbc0a485d711f105ee0fe800b17ba05fc0948bed094a008c2c482190209052605385ec825f11042eb825b02921002082c70711a20eaa053c12f020a2fdc0538be500162f740bd8023004a011c147827b031a26dc4d88b72831b04145fb812917da10ec2c5412f80162f740538be506062fa409780a717ca04a45f6800b17ba007c0128047031a107c211898f018a39c45b9875717c106365f481fd031904be0ba8105814e2f940058bdd02f601c40948bed00461624218812f04d62fa408282c116e509ae146812f82522fb40538be50b12002c5ee812f0606042a097c00b17ba029c5f2830302522fb4218818c821704a45f6800b17ba03cc00f8025008e031c03680c517e210e421a8bf51c1a2fba053c12917da002c5ee80f3003e00940158047025e029c063806d03fa2fc45f4828b1b4207046a9820b086a2fdc5fa830117de160c70640a7852e01c40058bdd02f6008c02a813b025e09ac0538cf502522fb4079802b008e082c18082df079235f408d810b17e2127c2508bf509062fcc21c85570a7909ae0948bed0016007c012802b008e107c218842f17ee2fd414c820b018a0b7c085848309020d420c6c00b17ba05ec038802301e619fa097c13b001604a4097821f17e20a5c0948bed003e0094023843b0319087e0948530831b0a14062412f8fee255c2cc8639021504a60058bdd00aa04a40c6821f17ca0d745ef817b004601c41b0869d0e6a1a5c356859517ee0acc0ff85970b1e1604097830101e600b400c801f004a00ac023897506ce0cac1708e430136120c0a185f300b2171c67f854504d50d86159818d043e2f940ff801f004a011c063806d018a10dc5f8435d820e042404d430d80160c0c5ee42b3825e002c5ee82b303110b06146829317d22f9c0fe821713310ace0978301005623fa10fc00b17ba0c0c097412982522dcc20f818d005a007c0128047043e0314736829b09fa2fdc666893c843f03a40328bf1084a2fd2094c129083e04bc18080250056011c15980af045e087c5f48da117c90ace1068205043e2f92094c09d0146107c0c6858100162f7401180f3005a0ed424f812919ea21045f282838b2a088e5fb87050445095e00f80251be1063601683b7025e0c040058bdd0056030c105818986062f92097c12f08862fd40058bdd083e05fc21b8bf100da03cc011843d17de01d433f412f803206345f8897b03122fa401683b50902127c1db800b17ba03cc11184af17ea05fc0978cf503fa16040058bdd004623b45f2809b0b2a041c5fb8bdf086620ea0c6c02d076a06345fa84af17e601944e2420f97ea12bc108418d80da00b41db8581076a120424f800b17ba008c079817f084a35f4038800917be2f94083809a83130a3401280470eb626dc1604059888610f45fa84f917dd002e02c800b02eb0a6c5fb400b80b2002c080c28d17d1002e02c800b00f30a5c5f2400b80b202bc00c800b0027083410b85f0801707f40058059018604045ef8071004600b403c8bf50866004c5b9810517da37940fe899902730a4c5f3410583fa16241078be30792040e34d8bf08027002c02b810117be01c40118d690e061a746a1804702062fb42c48ed30ed2004c18083ab093e04e2081c0590186011c6f184b5044501e60168079084e10c45f8830d17d901e600581fd04ad002e02c80c3015e04045ef801f004a028c0be817517ea2f8467281d50ab20a5c5fb8b7317d22f9410b800b17da0f2c1e789b317e22fcc32984b10a260632005c047001501660808bdf005a01e41418bed00b205f46ea8bf480b3009400f804700f203140818be11ce204145fb837317d218542138361018e01645f2810117be) (q (ReplayFast.packedGroup 6 0x2fb4030899080af001c5f68061008e1094219842b17e22fdc5f7829b1ac1001e0058047000e028c06b40078016011c003830111be001c03c8188800f01e45f2805717e2161c0048b730026085c13f81f90d8a1a1c367870901b207f41e78bf30016011c0318007132e0eac5f0849f026a2f740bf8bf50872061206cc00b008e035e06b8de7020210a42178bef01b22fd2080c01300f22f9413f800916e6085c0fe80e78b0e041206cc05717e210e40048b73078a26cc4c6846281af004c03c8be50012035a04ec12917e901e614b807880db01b43f6867280f301e404e8bec80f301e45f8805f008e10dc3d080c4813b00242e240798012260a009c01317d101b620a846480cb01840628029076d015e004899c8027004c0048b7300c226f2009c7a1008e004c14680c48047349c10340138f4200245b9804701860f4404e8bec8013004c5f680090046015c5f840238a62004e032801317ee008c0748bf1088a01b41db406580262fdc1048be9004603a45f887a100b6002c2c0859517ca09fc10c80650dc21b240fa81ad035e2f8c022803100db0df44e6406580262fdc1048be90b2a2f9410c827f004603a45f8861702e9008e0098bf7088a1e8402d80471ac9004e0118bf10026052c5f6405799ae0e2a011c5310027002400980b1086e2fc44b589cc8027004c39680130f42011c0738da101b22f92009c7a1008e004c5f2802317d2039c6d040238012004c5f281bf00ae2fd4309829d0bca00243d081d517c20a5c0e2820517e218841508215084e008a02bc613053a1e842f2800903aa2f8402d8047086605e414b80c5040a03a410a8bf10c42008e3d7836b01b5004e0328bf508661e840ea8be1008e26540118be880131e84023800917d2015c0368bf112e600245f480470f42004c011c28d136d004e5f6820d00122fa411c8be3046e2f9402387a100b6015c0368bf100262fdc2c28ed50d9e1c24005843508722fbc5fa8e890ec2127c011405780122fa411b8be500b6015c293828717e22fdc104853080af1e84023800917d2016c02b8bf70026082430340578f42011c0048be900f226dc20f823717ca015c11c8be3041a07545f085851daa1b240808d6902f22fd421c892b08862fc40fb8bf282032f942c285e500ea1e945f7843d0b3901e6080800980122fc4074877702062fdc3d0805b00122fc40748047030210dc0628be300f207f40d78cfb04be04e2081c7a100b600245f880e9008e060421b80c5053a0a64081823c83032fb40048bf1029736bc1c541038206002610681d517c200245f2836b03022f740bb85310c2e07f40ea8be10296066435c86bd1abe1a043dc82a50d522f9c12e8bf7037a32fc72e89b517bd052e0ea8be10a96052a0c0c00917ca05ee0058047061204ca004c00b008e00245ee83c917da3b5c1ef8bf282eb07f40ea897e801314c40ea8be102ee09fc02b861703fa083400483df17e6366c21084250d81052e0328bf4801301d45f7807117be01cc5f381d517c205dc13f8ce9074a127c2c08009060236220a4c1fd04e104be0058047026904a672f821082172f9c5f4827d00e60a8418081fd00160c24185830502162f7433e836b025226a43c682010f4d04a620f8301008e1a1c34586a10d7604b40cc849f0a8e14ac2a18bf4823708045f4836b04560a8418081fd0016011c03d810b06120c2c1828bdd135220e4343834f0d42052c6a2410b86d608ac1508191060207f4005830906160c145ee8d630d021bcc193810b17ce1e244d486870d161a8435d8d5112de3c245ef410b86d607f42d687b881ab03bc06a4109879e0f6c470410797ce3a045ef40d790862dca053c4650a3211a2052c0a5078a2fb2052c28b008e089c3d08b73013b1d6c06a4055829e2f7a011c13517b9004e07781c0801b2dcc04e80a3014a004c3d08047001a0a3c6a9401380be12f2006cbe917c22dcc0098be5083e011c14d80230a863ca4006889717de10a45f68595095e12e41058bf30a223b8c271400d808e107c2a1849f053602740058e6b17be0034195875906ce33d4182830b0d1608ac4d4402396e6011c70b89031bbd004e04e80a3014a26c2006c0a3083e150c794849f09ee364c3ac400b808e009400f802d02522fb40538bdf0016107c218842f0852108c5fb8bf517de2fc428583f9112e0a6c175400b814e2f7c0058bdd004603cc00f8025008e00345fa801300aa035c5fb812f088e03140838bf11ce236dc5f08f0717d1041e02a800d17ea035c5fb812f020e004c0058bdd004603cc0848be102ee357206bc00d17ea01540538bdf02522fb400c801f02162fa46db8bf101ae08341e58db516e50426094899f17d9035e02a800d17ea007c0538bdf02162fa46db8bf102522fb40848be50b12041c009800b17ba008c082817701ad042e0948bed02122f942c4800d17ea0154083801300162f74011801f004a0864082817702162f8202ac01302122f940948bed00aa0a6c5fb8589051a0a4c5f48be704320f245e88bf10d9e1c24744897117de333c5f5405582ea029c5ef800d17ea142c5f784f7002604245f2812917da16246d385c90271004e0068bf5002601b40fe8bf104ae2fa2009c12917da002c5ee84a117e6127c0068bf5003e0094009817717c20154085ce0f13b5015606181848027002c5ee810917ca) (ReplayFast.packedGroup 6 0x1e42dc85b116ad01e67728b5f1dca114a039c02f04a6096414a888e807f00fc0658155010e0502036c02b0032079a035c24f04ed01660ef82e680af11d423c863080ab0ae431140478bf237a201cc8d3065d00ce2b883b10b31004e02281ea801f1ff41eb8bcc801b2dac712400b828a0ce4136817080130be417f80fd009205bc048851d0239001e14d8e7a800b061c3e840038c06182c22085e08003000c0048b73000a2fa400089bc800b001c00480d516e5000e004806a8003000413e8be705022fdc13f8be50142001c06380b1015200245b9800b0b2a32fc182830b1192127c4d489bf0d0d00060078bdd000e031c0048b730002028c002800300aa39c2002c05917d200245b98217000a2f92001c0010012016400380f1001a2fbc5f0801317da003c5ee8b7300662f9400186870d421b1467483a5093e16044dc8758801b003c5ee8009085a10ac006400397c200cc5f2800f17ba00245b98059000e03c45f4800100262fb4063806300ae000c5f5853f1e2e160424f88ed19ea1d62019c00916e600e4000801317da00cc5f181b50d22088a019c00916e601645f48039000e031c057804711ba1a1c368806d00662f9a036c68d0d0201645f480390002004c5f68007018e32fc5fb86a906d21222002c05917d200040048b73000a260202cc0010146003c5ee8007018e00245b980ef17e2015602c84bc80730004051800f17ba001c06380b1015e02a40048b73060200e45f282c90d9900e6180801317da028c0078bdd000e031c0048b7300722f8c02c8bf11ce203bc5f08be90442237402a810b0d0e39ac350812d093e01b44168bf680db004c5f6843301ba2fd202cc01317da00245b98425084e2fd45fb8595025100e60098bed000e00245b98005007208cc100805917c239c4212809c80b300245b9811b021500e600380af00262fb40da800916e60a0c1034013801e2f740038009084610c42178bf11ce200365fb800d17e900160da8007015e00245b9820d040e00141178be8800b001c057804701de084c5f88bf7084616545f64001800e02ac054800916e6002c0008be5000a00e4182830b045608945f48be3002602945f54039841a00245b98d2f06f1001604f8004806706c4124400580022f940028007018e00245b980531a6a00cc01d803917d601645f140058016011c039807500e22f9c5f78bdf066e14140a7400186ea003c5ee8007018e00245b9805316d201b45f4807906d20004343868b0d1a035c35d868117c20a7c0bb896f0dfa0d34038816080030dd400380c700122dcc031809f0002001206bc6c50d42003c5ee800700122dcc005819f0946375c083407986ea01e4002809f800e003c5ee817717c239c40bf8bf500122dcc1eb8beb133e0f845f68dd117e500160368be906ea003c5ee8007018e02c40048b7300a635a469a864d0d92001424f81f50752160446c4079801e2f7400380c700122dcc0398071013e2f9c5ef8c050d9901b60078bdd000e031c0048b7301d62f840bb89b080b306d400380ab015200245b9800b00620df44de405780122dcc01d8007018e00240318b7280ab35146a388dc802706d41c0400f800e003c0778bf1025e00245b983e117e612d4177400f825e003c5f684b517e62fa40bd8be504fe00245b98217000e031c1f08bf10026042435d85811081004e097800f17da12fc5fa84b517e62fa400380ed17c205e42a48148801f00245b98be902f62f94097849f001e2fd42588382801f09fc0048b73042e001c217800f02f2270a007c007018e039a003c00b008e001c5f6800f00aa110c5fa817f17ba004c09a4055802601545f8800717da00245b983d70ec9004e007805517e2001c5f6800916e6004c5ee817f041d004e02a8bf1000e2fb40048b73096a0842007c06d17ce015c0038bed00c2004c03c8be504fe00245b981fd00a6011c0078d6900ea2fbc21e8e6c801f01b45f3800717da01840238e6d0d9200245b98053002607f402b807917ca09fc0038bed087a2fbc03a86970d5a085c2218bf51d061b7402a8bf1088a2fdc30a82a306d2030c0368be7008e0d94713830106560cdc0f98bdf001e01640a1406d80aa2fc402b800717da004c03c8be504fe00245b9821703fa014c0238073133216041eb8beb06fa0e946ff83b717de2fdc06185c901b60da436b405580aa001c5f68061086e011c3d08d6480ab001c5f6800916e6004c03c8be5042e07f402a85810a7e2fac01d806d0ee21c32036c00717da10dc02a8581076e0dc447b806d17de2fdc023806101ae39b45f385c900ae0fb42018dd301b22fd40bc856117c1036625f855b186d01560368bef17ee001c5f68437008e018406b8e6d17ce172403c8be50366015c009827f00122dcc10b800b17a21b1c36786d30e161bec12585f30656183c232840307de13dc09f805481af001c5f6843700ae0184009807917ca09fc0048b73042e07f402380d71332059206bc01300f22f9413f81fd00da2fbc03a800916e6014c02b800717da085c2c0853f17d600ec69a406d800e2fb41c2843700ae01840048b73002601e45f281fd008e39b45f38ccd074a1604036853317d60f6c5f984b5121e2f740bf8bf480af001c5f6805701ae2fdc21686a681af011c0038bed00c2015c5fb842d17de107c73684fd19d1015e02b8bf5000e))) (q (ReplayFast.packedGroup 6 0x20da156c63909761fba00cc2a305820ab4100865d00310b0615f88f5129a0ace6cb8e28855b16e4491401985a6006418787130316363c22d42a38b720a8a152c677003604c400a42a38b7e220a150c113006103661ab8134803333cc0f08e2305b61e8432e8201061e0064030826907121fba020ce4705aa0be40ec81e110120284020826701b215bc089829880830284020429f88fe099a14ec1a305370af41b7429985aa0be40f08d051c8e0a3e07d811c851317d47204287830634c40d242858562232c467428385221f9213fc5ff0c0203120c9c49705f500360c98083001904a60e7812884fb0af415580c484f711d413342778156178a00fc01f170210142058b7e84e308fc6f5823c84db08fc4b0823c80af18e402b4205847a26dc11f40e180360bf204ac0e10129005600a820483f700540fd4161802a05820d8c015036106be00a81ae83ab00540ea412d802a04b2135c015055903f600a80fc814300540504269802a0bc2133c0150639036600a80d8808f00540234263802a358212dc0150701095e00a86a4800f0054003424b802a1c82124c01504cd08de00a85fc846b005441941c9802a0722117c0150db1089600a866c8407005436d4159802a05620f4c0151c2506de00a8e0e8243005468640c5802a0312018c0150061036e00a8cb8817b13b469040bb83ba0ac417f82430dc60dba05cc16b06dd02ae00a857680c3005420b405f836e240202ec015022a1b9a02dc2030831008607c8134803f036c5be401581720894010805d002a3bac17f810719e613ac72d824a802b01741128c2d00ba089400f801500b6017c275855702423bc4124851b0f0d017e02d852500ba089401080bb00be34843cc85170f2e11bc03083531dbd018611287911a421e4c16686470cd619543d186490f5217a43bf875f0ad21e7a02dc05b0156089202dc05d044a008402f805b003e005433584eb02421e443cc80bd00c21e2c0f48b8f05e62eaa030c225004202ec030805f00b608ec68a82b11dc21e7c3c781cf18f502f602e852f0a1e1e6a02ec225017a008417c8b8b0a4a017408384ed0a2208943da8b8a817b089432b8668804300843cc8225185a3ba447d4021893e0894452851704ae00843348224806f391c1b340218042007c00a8637045e0bea010c49f044a00dc28d80210157196476f8235044a19543d185af0f5100861128ef10cd6005400f8121017a02ac3c3824904b6008411b80a684bf0f146434257844a14b45c542258f56095c05d8225057e1ea42da879e84b702e405585630349095e3d88225844a1e2a125c0bb003e00546b6811c8493018402d8b89187e30e41e28b8c844b170c3d541e9844a086c63b405d80c2017477d4021802a00840f4423982d6387a11bce29017508d605d80ab00be0afc22d40bb846e08d405d885f0f5616c43d142378f221e5411a831f0f5508d605d805d00be052c43c826309fd08be28d811c817702ec05c8364845711dc65d422799b61772111c2230b6616f45ac422392b616a44ae42218c7618dc31e859f118e255a10fc5db0bc20a544744219852606220c6c34b0319085e016801f1a461a4c19742158c22185c64d42138b6e2a7a108c57b16ba16dc5b2420f81ca0dba104c5c10b723c7c2e18958840f0f0c496418d891e043c0c64075846a3612037c06f00ea300a059c0b3125e0d8a102c65f0996168431e81fa83fb190c3228b0e83f713843fc41f983f22a2449b832314a907e60fc895b062e2b3a0fcc31b063224fa06acbf901aa2ff42058c5882ef24145cf8177172107de2ab846083eb093c13a41f383ba0bfa0f8c187066a258a0dec1bd19c507ae7238d2306bd075e6578613192d07561af82e1116d03be0778468838b18dc31d859a820711cc09e81028387005c47541c18ffe20aa0dfc5b9127d06f639785a0836718046dc41af8cda06ba0d8c1d703be00c20d7c65f1a8106b60648c28832f21743e3810f1025063639282f4831318dc31e857c830b18ec31b863d03863d2447c859a825b03b409641818c9e22c201ac0ef006900ce32d803282ff1654174417b857209ca0b4c65b115d01260b4804882f3016c41a4175887e3c9a049c2d50125006600c868e82e3137426a416f862a135a0b2c2dd0821058e2dc895482c3013468e414f809a07aa0a5c6351e59003e00787fd079e0f1c1e08bc4801f003c0a583db07a62f2a0a5cc9d07c22f02007c00f193d027e319863b013d052615e867482871914749412d8876001a031c39d1875014e23788bc801f003c654403588761162008c0c9006a018c34386a10dfe01bc029817f085e3c142528d35002204b40f883aa8283062c1848d4a827f0d340418cc304d104e62698f6510a504be26580f9098904a6167833d05e9008e18782970045046e11d810b852e082a084c18706c9041e23682f8820b13ac337410387d2058c2e5410189be0e5c45c40fd8aee1782078c5bb0636207a075c0eb11420cec44f40eb868a0cfc46640e780c21c7206ec6451175036e5e28407178503565fc8c508057035406d89468037006c015811c81b70e4c4a140d9822a044417840d7809e378206ac3971285031e3e18857021e203a052c51308021072051c053042e09fc69a40a181fe2302048c0fb0299012606f80490121027e1c483b8813b08744b340879dca) (q (ReplayFast.packedGroup 6 0x10f473c415382a60822001c22719b6000c2ba8cee844f17742ef807d0155054e096866f0cd23454771863307960dbc1bd8e77044d04b6208812d02a60acc71483e38dc60bfa159c3ab02a704b42088153057e090a0a9c12d02a500ae015829799460f8c5e341a58b7a0204442415381c20cbc47f8567013a02043f1404f809e0e8a096c411025a0acc6c2412d82a604b4229841108a20afc14c8241052e03b4310882d19f903b60c180ed034a115c0628367004a0b8a228c451025a114c208861b046e0b5c0f3801d08ab18bc67e445188a2054a229c41109e219a468a8ee30c6e0cdc11b412d82a604b420844518ac203b467c875d08c507162b086d482a707141b782fb04de07c431b866909e205c40a980810f8d07162088e2905ee387c11b4103838a1794040895b12a222644af89391292254c2b58102887b18bc2c8838882370be416b811a864b0c941818c5518b503460688bb887af01346e640d199120f5c64740c9883a109422880c901a21ae435f86890e3206b421e831b02aa248447e88ef12160e4c1f48c84864b086c6d583250de21a2c0d68c1707ae3062228cc6f07ae31c221ecc6518ce318c2284427887a2ee2008cbbf189a325464c8c1b0436004212fc25f084d11163348637046d059e0b383a288230204208444386fa33f2220c02d003a047221ecc89078a3232219c0af086510e61bd82291a6211a2219c0bf03490a3614688db06cd0ebe0e28099075e1822218cd971d3510462088916885f04dc1698378885b15c42ce88f3071d10ae21b80ee88530ed4007441586ae03e6169865d01f1104620a83ab1a2a19bc334863705f20bec026841111f5109e2138bb6873f0e7c276442797620efc5d943cb8abe13b212fc25f07ae0f2c641425f84be322a212cc1507ae3042211cbbd17b617245e9442192622ed220cc10b0481105e17f80431bdd105668a88fb053a19bc334863705f20bec0f087770823047401683a3080f0ee42ae822a83330ca437786f10d721a2c0d680d107a23022068c0d1033110065cd83c11e0a2f621fdc3fb0d721002202c3d7078a315a200c17706521bac35083cd07d6032c0cc43fb8dde0ca2028c04f00a20bfa1f8c1ad07df0f8c1ee8c1e87d72dd45bd8dd716ed0a1e143836e879b2e4c5d28dd7173d0f1e3bb806702320bfa047c6f50536023a1e1c87d09b221aa1dec51d08c10eae6c08d8505fd0e9e6968d8d05f23b0417f42c5925e0b5472382c501cb18ec2b880e4874316dc442439f8abe0dba1c5c247135d0e0e2258af4870303bc316836e86f7030c6ba437985f20bec02681aa86ef163c1874375805a04721b9ccf90c590b16248863e83e707cc17f426986de0b1472d424b9cca09a4125436b86722594048433389ea1312164c637044713d419542198f822a5c41b41638c660b22038c1630445016e2b9805a80df01c403741fd8c8207f2069c3330431028e06980a285c70b4c33b400b85c6002a0f9c04f1bdd04de4628811026d06260f9811910120ac40c4436583a20cba0c4c1dd04e63d2440b81dd047635640338ea7015e0622024c04906dd03962b980e4816b24bc16a8e47022609ea059c0b501650746169865d04020c3c09881d102b10106497804086c70a840ac82fe86c30b546f080d703c239221aec63d08f611e403042158562090a0ebc21503ad0d4e411831b0fc10d0657689191d5e273a168c34105a10166045805886a325b41204337857e090c12082970c09017619081e103b2017219ac18b031e133a195c63d05b21312190c2f905fe0454117431f831e062c263431d8c4234b42ce405d845e017417d43198fce2062084c2d519e60424682423785f20bec036c06d0c95038616b80e0810316c42dc808110fd024e4118319107902061518081012508ae4a28e8717820f545e54135845e039615082fa8127024c2dc83348127024c07281a1063903960498019010a0c7415f8e2903360caa049c3210f42024c18e82bf1c5206740d18327018a17ec22b86208127024c00c87a1063a0afc714818319f239040038327046e03941b3824304820b54115813483f3047c00040938546024c040c5b905e20064331831f03f2020218fc019066e295418f835113bd024e2dc83350642006418e8e29057e060c193836701260a620fcc1f906a307744048925030a0be2040c31501010cde00c85c3126d0cd600c82c1903e0c64160432b86ce0c9e05781ff08b50c8600c85b907190c7600c80f181e2247a186c5fb07661672184c50102390c1629784a6858b02fc05682c486033094636815518e90bf632f880085e3387c096c7a110ce04b402a42ef88ba115406242df85a619dc2bc85d081d703ac16f8341069a261a175c02f003a079a00cc0190b7216c443f41bf88ea133a093c1270bbd00660df8357054606fc00c82ef05fa0bc4151865d037e006417782eb05fb1e8443382371c3d0bbe15181bf0032015417782f185c219743d082d3065e00e403681e504d20c3c2cd87ef055a382a177c019054606fc32e805505d70b84169832f03ca03e2174c7a10242214406242e78fda17d4440886719890b862dc8321101908ae6828085045504d62c9862081f30c3c169813501f20bea150c11905410b7e1a380ea837f00640df8323123d0b762ae861a859318e42c784ce837f170c0df42c18b72) (ReplayFast.packedGroup 6 0xe3c06c809f01e61eca06cc575071e36e42f0822705aa1eca065cd23082a044c1a78e7701b20b4c187814b0c6624cc04f838f026902ee0ee8214812f01b4106800900220b943318567020a19a468a8ee30a3a05fc05d81e103b2118431a863317fe04dc12881351a5a05f41b8809706d20e3c1dd8cf908c2032a096c53b014615b465640a3814621ec2268844813f33a40a9406d80120044036832f05f20bfc31e86370c76027c2838497025a17d42d1409f80da159c104406d8012004404f806d0926126c72382fb0c6e18ec16c82d704ae0bc410f406d813e0044004851700f613cc09e806d0bea1fb408c88671e3506163aa83f882ff19a4337863709320bea04fc09f041101ee334807b0cdd04f6279812c8013004428b800881a72d744908a9d01a62d1a081c0e106061f1c42687fb01061092070c0d511de2a3c4d38ae3048e04f4624404989ce1014070400f84de361a004c01100920bfc24d804905f20044004851d065e33cc62f82d7001e041c288808f0e5205fc311861b057e363473c809d020505fe3c28437038a080a007c17700210026008804905fe126c004804905f20b5c679825900220614083851d011e11840078ce9041208fc14b817f04220f74211403f864a00fa0c2c011009205de24b82fe81c32e645cb40498022012428e80e11c520afc07bccf90ef2188a079c66111690386008851d0012074c024809f09e6023c004806f85d601bc22a861a80df3334394403f97462e6c5e98b83178e2f640378177174e13e407b803e813f19bc070801080930124043866f01e60042024c0090022012466e808f030a07840ec83bd0312027c4a6894f088604d204fc0110012012466e808f030a0ef40c481d903c201b417b8241129a253c1ae80e5026a027c04d838e831307640f08cdd055608cc12a8415129e0d7409a83af05f6126c108842d19d2089c21183dd052d06160248cdd0411012668a84f28013012400440d38c860b42004c2f905ae33cc13c800901a609ca004c2b7001101260088517009105f6674822a809300440c4804901e604b6337807081e713cc070c66900f718dc0c940498022145c024801101c20ae403d40e18022027e288851d07fa33e41b7407b854e01f40728ce911e616642ce865d1a590126178809f00f60122051c44b089e212a03dc1e30022062424d8d231c8e0bec0c2822104ea01dc07340498022145c04f81db00220664051806d00f61474024407b8312337403682f70226078c0ed827500f60a8407280db04960e3c1488e0b0a061f8c37b81d706a5028e00884f306de19542198cf9030607a413a82c51efd027e008818905723454104408f8dee0f0a036c73f0939004600884170862004603680e1002238a40c181c50c450046070806d048601b409681e103b2077401d801080df2f1c5c1840b17a9017e230829d08c900ee1ce83a306fe223c01685750bc20a540514011825a01b404781e103ba017c008803b001d017e67483b91cf2027c01685e3023a017a01dc0e1073d004604780e111ee07cc1b7856304c601b40f980e106de146414e8465086a107c061856319be236c0f081dd012e023c47b842f041a0da417286631dc618141bd8e470a1e047404880f300de004419486eb0de21a84345803b02fa0fac18c8303172e0f045ca417d87b60f3c0d68c1c807700ec5d983c1176100ee1ed81ad18210046213801106521bac37886a10d1600ec5e38401179900ee01d81ad1841023e070806d048601b409681e103b20774047856f07460dfc2f0802d0366028e129811d1c8d023e051806d03ba07640f08d1502e213c409680e1001e33a40478241001e165414b81d71e49023e2b785e1083a06cc129808f1c8d028e0368d1502e213c40f98519053a0e7423284370e5100ee1e2803b18d632ac0be80a283e703840ccc37306dd0386036812d057e0ac40cc832f01c207cc17c8cf305fe18ec3d98def003a07dc1598d1509e2098e0b8872883ef33a431785e2833301b415f8199010e0db40368233025a06642788277129e0aac15882bd057e10bc1b481f70a3205542878cfd1a5615920fbc1f709e208cc2b7817104de07641728cfd19d2098c1ce80d105ce0b5411385da85cf0a5c3d9832507aa2f52131c56f1b72178420e859106c239da0fbc229006a098c6dc419980da078468a86690cde23ec31b851905f60e7408e802d077206642b1822a833301b468a81e10cd218dc17d811d005a0ee447d8519073a08ac03688fb0cd218dc17d81e1023a03ec15f8d150a3200b41dc839d0a8e19bc331823304de10bc106836905ca07dc1fd83dd07a206644838c6885671ecc1bd8dc90bb909de0368233057e3b8c20a808684a33b8c68a8418832b119421d8263016e09da0aac46511b61d6c21d859c82a739e42f140cb8b8e08ac67483bb1cf20ca42f1841f0dda1bac37786f11cba1c2c35086b90d160fc41e6801f07d605dc06583ed032a05545d040ed81da2edc1ed8c8681db0f841e98bb080db0eac0a9806d0ace05c4278812d03e60be467982ff0c6e37bc1738729003a0ee2036c2b3025a054c128806d0c3a188c2fc80ec85670dbc036c153057204b403685f50c3239e422284f119f901b60a982b9025a01b472382fb1cee18ec2ee41538412159c0a98251825a0b54723804d023a03ec1288338844f)))) (q (q (ReplayFast.packedGroup 6 0x26c72382fb00a210e409b409b800601b41d9805f013601346ab8381026d026e679843901c9025e121804d05ee076404b858f0481005e036805f007e10ac00b80d701360bea06bc03f00be01b4215801701ae0e94077826f009a05da00bc01700ee01f40bbcd57083903be001807185f218f431b807081af01b400183b301de035a072c09b05f1035e001865b00be039406b813681cb01b402f809b80a204da036c05f007e000c04d851301ca01b41b7412f9e52335430f40e580be000c072812e82a70cd409040e580be026c01f8153057203940b0c2f7046d054e28980031c520afc036c12f00da3ca43a28cf0825f0b2417d40e580060b2417c409b929e021c001805f01ca0bec17c804d0036026a072c0030cb6088a069c0d31515026e32d80a109ea04ba02fc51d007f017c771800300be197c16980391a460cbc01f846101ca0e2404d81530e5e13d4184837919c5054e001803f08c2017c1978d230072039404d865f02330b4c184837906ed026e169865f071211d408981bb02c23b440e1809b113a12d406c40e580be348c01f846101c9041e19780030f42074202fc0031dde017a038c4f51bde007439783b700e2132202fc05f007e021a072c22b020e33f202fc153129e00fc230800300be0ec408c80e511e20b6416b836280bf00fc230805f02ab0e74115405f82a6253c02f800301ca23c416c82d706c600740aa8d2d049105564a7800301ca23c432d81770655027617c809d05ae36320a0c15505fd04661ce813680bf017c01f84f509c6026202fc05f1c8e0a1a02fc15302fa0b5c17b823b0216054c0be82f7047604644a7822f0c6e000c1d881ff028206fc0c7805e82fb044c08c894f00060be413d815583b210620a9c03f041103de09083b7066900fe01f8eef000500fe00180f7057e0ae401f832f1a4603f616980fd046d052e16984f5054903f632f847507ad01b66dd84f5098d00fe03680c1007e03dc15c82bf1cb60b5411b406d807e03dc4a782c3055e000c062818b00da03b617d818f09ea22a2036c0ed01ee0abc16182b9129e031401f80030392063c0c3814b0e820e140368cf711c503b607b82af0586253c062803f01da000c0c7818701fa052e23e852281fb000c157894f058603143a083350c6e0be40268969045500fe07680f700060ae44a782af057e11d401f80c11cb6017c16a8e47009a352c1eb863301fa0eb42888135012206e207ec0fd0296125c263414b8182111c29c80910bb63c8a07ec43f02a6131a01fc0f7000611d4161894f055e031401f82ff1c8e0bec73b8637066a01b417d863b1c8e0bfc73b85e1057e03f200fcb79003e1efa07ec08101cf2214068c5bd0fc5014602880e680db24d43f683a4807f044c08c80f7057e0ae415782c3129e03140c583a7000611d4076809506d20db40e4818f030e052c0aa80fd03da125c17288a90992099c67b837d01a200fc036817d0436007a0bec81903de212207ec7bd01fa0edc01787b282ab000c18f8153820e08aa0a5c511099a125c18f40ed81ee0b0c3c280031cb6391c3c28d4b0296125c27a40d181da03420a5cdd30ca6131a00ac65f061e06d400a80a10712026c39341339b76204409940f781ee0dba09ec443074504e628f813789ea0362095c883072e216a083c499103903ce1458eca81b300441f283d907be2f12065c7291d923bd205dc56f012d0266230839d0021025e3f5829f006101c60608d4a80df106c311406d8fc613943ed40099b2e0f8a001c003001210c417f40038012000c08a86e31b020a6c033405f865e33cc1b340098006146c00189a30cde0022015c4370701002600185210011004614b83d507ba2f52004c0090006146c230851f02e2145409640098012000c28f852107390026001851f0a3613b4001851b0a42189c17880090006147c28d813900dd0026001851f0a3604e4290832f020e0be467982ff0c76317c0b5872906de38a4008861900e200240d2802a8023187430d82af0f0a1d6a004c5f50f7a0a0c3f640038022000c1e383ab057a083a001c01100da000c28e8e29057e145c07b400380da002400880bb00be01440018eab065e0be467982ff0486253c16b80e7045e1ecc24c82ab057a0e6c0658cfc8007017c0088003129e126c691400380da004402f81d90132000c1208051072202ec04b813506fa0e6c06c8419064e3554723849919fa112448b86410b7e16e41a040d9805a0b4c185825a8133014403e837f0269000e03682bd055608cc0ec805f00a2025c0088003129e04d4016837d0736026406c82d50cc2096a06cc06d0022002402f8003129e076402881350aea39dc2f040cb91b6065204cc09902aa0bec24c8cfc800701b4155823303b2017c02880090022348c20a834f022639dc001405f80da02ec004801100be0cbc17c82ff048608fc4a7863d05ae046415582bd026a082c09b8ce901e5017e0368009002207840ec80cb00be1064120812b005202a405b83b90a3a0362095cd2302260b4c1ae80ab0255017e03680cb048207640f08009017600444a68327129e0d7409a813719d20fd41f9805f045504de2b7838f0136165c41682d511d2178a065c06d03b207840048011057a032c03e8ce9026a03ce1fa83f301b3119411540cb80da08cc0ec81e10176025c00480110196253c1ae81350aea) (q (ReplayFast.packedGroup 6 0x16dc2d4888680630edc6ff83a50186049a00ac01d03c2076400f803b0006005401c822f00620bec07d84f506be22dc05680c10f0a1ddc2144039805a04740f54015803a078400f84f5002a07640018039045e00c417d80bb01f600fe0ea84b7063d00e60168575023a0bec723863700520e141954015803a007c0f0846109ea005400180238912001200fc01d0046007c002806901d2188a01bc2c11109007e011807b003a07840ec81350a3a15d401680db000600d416a863f006e19843de85f50a220e1418e8785003d00de28e85111c8e000c01682d5003e15d40ec81e1016a042c3c2803709660df406c4037805a007c3c2818f1b82131c24c825f00920c0c015c8210b52207a014c70f0bb5008e00e81d903c204d42ba802d01b6000c014803505aa18fc0158511005a007c05f8229004600dc32a8350806f023c279851d025900d6001835e8053000c00e81d903c204d4016835f05aa00a4015c005015a009a014c003003a07640f0835f05aa02d409a810b005a090401180278a22007a011c0bf015a0b1a00fc14d116d00760018cf306bd005e1dd8751013d00460918142801318ec004822e801f24cc0fd400987e61782003c399162d00163bb806700860bfa001c005000601a4004836e800b000c17f86e306de000c70382fe8007003c28d800f000a348c00b8239065e00e4001802703ce05ac7144003800a00e416980030cbe003c08b8de11a460cbc00883d71b6218e418784ad097634840034011800a00e416980030cbe003c08b8de100ba0e24771800789ea032a002c00f0a36003c00280170572387c0b5816d04ea066c1498036800b0014008800f0a42253c1b7800f033e00741bd80070bcd00760b58e46802b04f406c4011801e004417d80050171004616c86370c7a253c0078003002a3bbc1998051005604e2002c00f0006004400a8017057e0b0c00282fb022a059c77784f50272032c2908dd2800b004400b82bf001e253c17b82eb045e012c00282d506f500160028120802f005400780031dde138c27a85210131005628f800e8023253c00780031c3233cc17c83210c7a18dc00882af058600541d683b100ca37e40c788a90cd213d200ac37b02a5004600782f90c6e0bfc088894f1c32000c33486370c7a138c27a833308560144008400f801e000c00a8d230072005c1b7801f003a197c169851705c60de411b802d09020c3c48e82010e4d007e32f82d31c46145c17183790902247408c8022803b005419780030cbe0b4c007801d061e30b40f28201010d0076169851706f1005e00a800f00060d5c28b865f05a600e4691832f05c60c241bc8025061e08cc4a5816300da14d411a4015801e005400b836f0ac2188a00bc36d002a0ae40078519057e005c0e982eb1a5a000c4a78517012a183c616854706d208dc31e863705aa0bdc0f888e31cb60dec2878173031614dc07b83f911521fb42ae801f07de0c64064821b060603543e940178006003c00a8517057e30b4679850f03fa02743e687cf0fb20b443db4015801e000c6168015002e07741044017802a003c001894f003a0dbc0ce8133002e391c17d863d0c6e18ec16c82d7123a00a41bd8d2f05d60edc0d1837b000e13a2014c00302b20ec420c4017801e00744a7801505ee00d4026836f033a04cc00181d90142106432d8016803b253c014803f1c8e007201fc003001e0bec00a82d902b234b40b48c2d010d00a600a800f05ee00a401ac517046d00a600a804d001e145c0148375074500a60078003185a00a402080868053003c001894f002a145c026811d01f600b417b8379055607641378d2d1cee1464616850f051a0554266837b076e37b405d8081104a222c07081030606108200ac015001e000c6168208803b0db41344015801e000c00e82b1002900764a782f90c6e18f417f836f023636ec00bc097123900560078517002a003c0018cf30a1e0be41658c2d0102034c00b801d03fa3a2a00ec9d10b6e275a00bc21315350056679850f05f218ec31b863d05fe146428b8309003a0dec1fc821e801f000c777800f05e2005c197800f03b600fc71180030cbe0b4c01c8d2300be378401480a1002a0de4011402980ee01c200ac65f0232052a007c003002e197c16980391a460cbc01f803501fa003c15f851d09ea06ac6f0801500521c9c065400f806a005c001803f00be0b7c001865f05a600e46f0832f03b2348c007807100de07ea038c07d015202dc053841c80df15d431c80ab09ea0bf2036c2d3046d00d600b82d300720cbc00181071b62079c44e82ad02c9005e00b803506de00fc036806f00e20e943ae845d01be1072038c003002e00d41b7818300da0ecc0388e4706ce02bc1744071800600fc00b803506de017c27a8dbb00e20134289865b025e338c184407186de144c17c812f115100d600b806d007e0afc15c894f006a0e9403882ff05f609bc02880a5083901c601a801705720afc01f806d00be103c038804d013602961758e0281370e940b3841c80e300d4036800300be01c201ac017129e01b402f8003076604840c580ed002e0afc15c806d00be00fc207816100060ec41d9865b0572253c15782bf19e60be431e863b00a203cc47487ed014a00d43e4401780da017c00b809b0056035c0a0820881af03bc0268d57026d026e4a7806d00be) (ReplayFast.packedGroup 6 0x8040b48271044a06c4098889c805f0804142402d921a230a014c00502b5009600c80f1003216e4002838c80470afc47a4017802e370a00ec0951e56188a00dc7dd064620da00bc0051b99004643a83e9109900262a9854f0c49001e26d8b14800b001c68a8005001201843d68365000d0026003800505a6080444e818b01f1001e0128009125e0b540028e23065e07640f0801103f6001c10b80ab0951001e0048005065e076416a8d231c46001c03d8009000a24bc19781e103b20b5400881fb1a46388c00380610a3a02ac2ba8067051e04c40d782330672342c1ad807905de1882008c0070a42001400385191c4614743e2800300c2008c0d384ef0a2614ec1ff8c750432003e245805f10f9002600385210011003665e8efc801300240068077000a00340048087000e01cc197400d80120014711800700c2000c28c81fd01d6144c1ff848b0ef5002628e8007804a001c0048cf303c2076416a8817125e0174002800d03f615d403e400d800e002439880610a2a146c27787c50a760ffc013839d194d00260028ee3001a00147118007065e1dbc0e38d23021a045c0308003003a009c1ce800f0a1e13d427180091925003e00e802e801b001c030800d000a0b4c691832f0cbe045408881d9001e02ac33487ac801b001c0308003001a006c0028e231a460cbc08681150222076405980ab00ba005c7718049003a07f43e284ef11ae0fdc341853b07fe00443bf8cab16222c1c57e85830301005e1ce846109da005c016401b8a36001a006c007022e0012003c0051dc6000c003801b0a1e33cc03082d5102e008c723810d04ca003200dc01b000a197c3348007000a0b5400d8cf303b2205c723803503c224bc00780ab026215d409a836b1a1601bc2ba81bd05ba021a00dc01b004b3b8c002401b800e33cc16a88171c8e04340e380610006006c030800705aa205c67980030046391c08682650125006e0fe8027004605c40288091161d001e0028ee3000a388c003806d12120434030800301d6143c0064007800e0014014865f0cd1001e030803f004e001c00180051c4622ac01b4007807e01b408680050052000c71180eb0036001c03281e100ce04741198024800f018400288ab000d00fe0148d29000a000c71180eb00c2348c0868909012500a60028ee3000601840148065000a388c0e380eb005e010c1ca85a915e100de075802f8086190c01b400783fa1a0c3bf803f012214242d2800680530014771806d00ca025c0028e23010e00bc0028e2303b20e74169844106f213c4020830f0c6634240c28028812f0014711800301d60184036810d12123b8c049c5170019001e0038af481231dd43b187230e8615fc3158569091a2c42006c1a7001900de6768036801b20fc3fd884d0f8e003443e40818cba0804440407d85a6055a03dc513006901de16f800480e7019c119852103c2076469180250239019e0f081d905a6000c32f800f061e15d409880b302b1009669182d3001e15d40128067128201ba038c0470bb901b6691800480cf03fc17e4065865e0012030c0190009017e3218b4d10e9010e5ae8aef16b21e0c59f40238046010c4cd403585da00d404840438046010a028c04b01c62cfa01ac0bf04aa2592019c4091115007600e8050806339e447b861a805f0e94018802f0091002606e804c800b002428d8004803b0cfc1a28a8c800b002401a892f05aa1cc46798e4700ba205c08680850aea001428a801d0bb60f9c47286490066017c330866f0c361344224856d1a02214c238886c80bf00d416a80090e6224bc02e8e471b82205c0428575000a176c28a8175070a00ec263403386fe0e140198f950b3a13bc020c0750195007601a82d5102e33cc0ec80030082017c004803505aa1cc40308cdd0f8a205c042892f00ba00144478e47021a000c24485511c12119c0eb80930039018602f803500121cc4276405f800a00d416a800919e6076440b892f00ba000c019804182161224704845a800b002401a873111f60024290803500120b5440b808500061cc4497805d1c8e370427a80410bee0e74244800508c60362020c521073a118402083871c16021a028c9890676266a027cb150bd62c42026cb1507162a4a025c76301ba226c3a18486809315d40144043868e22b2016c0f5005901060168d9d0e5500b61038ca30792327a013c027005a2c3a01fcb5f1dfa2d6201bc5a91cea2d82016c393072e2bba013c395072e2b62011c34d068a239a00ecb1716aa049459840098006008c00440158546245a004c0150cde002400a8d15185a00d472384eb0882013c2034015806a0b547238dc119e6078449780090006009c00e811d0882013c07d88b70182063c0c18565002a0ed40654027806a0b547238dc119e607840ec8817125e0024001801d023a110402784f101f6341445b80bb0182042c1db855d0092097c01b8303003f16e4412401d8a2e002200ac8a919c6131c03087eb1c05002600180b3002a002400e8299006900760048003006a0b547238109022602fc01340098012005640b82d50069002600f803b0cde007c01d801d03c2005400482fb023a03ec289802d0006069c271803f0a760d7c45b8d330ada0c043dd403f8076078400481d9000602ec01f403b89da3bbc27a400985aa08bc0398008802b007c47d80148073))) (q (q (ReplayFast.packedGroup 6 0x43238085032e00c6372801e802b00540038031111216a44424031904a00bc41f8021006a0a240b7402f805e00860018020805b229c1b7402b8622003a014c827005216a441440299a2a20ac0038815062a0c6c01a8005004700a468a802280531f7c2d487dc8047247c3f14021800e008200fc2f5000e0b3441240118022222a00ec0071049003e0048007104a16e440f4009800e0022006c007003d0006003802500022094004c6690caa00aa000c51b000200943e386690caa1f0c2d487c08003000400486690caa146442485a9108d002600080250a322132000c001001a00241788014801b00042018105073a003461686690caa00c40078623057608aa007c55d0cdd003633486490cde134432a8105185a00b4006800f0a1e21ca007c00d10b6221c09583a90609003601c885510fe0e4c0064001804a00043fd86690caa1fd42d487f28003100c012851b0106008c002800f0002145c01440018a36100c011800f000a020c08286690caa047c00080c7006e201418882f3105e16bc00e40378a360014082811f0106000433784d1185a0d340878053100d007633486490cde134432a8105185a008c00280830806146c0038037109e215c42d83a9066e0074342801917f630341818075182500de01b8807101e0e4c1d484a70a1e169a01bc2cd07260632011c34d004a00f401187e3006e041439187d50c8a1dd2011c1c7062600fc616866f020a19a401184d1112a014c402403f804a00240018812807b020c201803d004a146c322803f0fc604143ea403f800e08b401f809516da08741188d2d00d22d9a01fcb6f04ca2dc201ec34d004a04fc3ba8723045a00de3f18c2d020a1f5c45987d48053065c0fc40238052001440340098012008a01ac035101a34542d4880e806b204c2dc880c805f0da40114029800e206c3eb8029062e000c418402d90c621942d288688013001400440298fae0c4c403402789ee14ea004c0070011008e003815a804300a42a9401b873231840e3805510ce05ec3a384490bca091403f85cd1c66104a00cc3bb077202c44ee401790161fea009c01b11090036776800d0e35003e6b5809504ca090a003c0191dc622140038ee300320342005c51310e9001e3d080050032001c00b8ee30046216428d8019000a001c00b80231dc62164449801300c2003c44582db056a21f4005803f004e00b2005c0051dc6004c03082db11260ad442c80590cba0804451894d006a08f40c581a90042002c39d402d8ad617ac154877f0e9a17341228339011a04ec0a38803066221d2013c52902bd003e16d82b503ea38dc127808906b6003c03840239dc600141a782f10085005e00c8ee31229004e19d833d1409003e2ba8145015606c4045806a800f001400c804b000e004c77181a1002e012c00982f11dc6001400c88130026006402586430eea1dcc3918d0f001e0014771834f005a1be477181c7039e008c02440178a2e065a009cee30029003e28b8007809600640078017005e009c771834f02920d5c1aa80c500260bc40028041009e0134003402d94462a4c09489ae802f003c0258019002e009c77182bf09ea00b40a483571c52011c1aa861f05de03146e981b712221e72016cee3000a047c0cb803709c613d40164037857e188c720845d06ae011a013c00f00323b8c01e84e309ea009c1ce803708c2328a01ec521005f003c00c8ee3000a065c271885d072e037200bc0170a2a003c05e87c509de001408f8019032e005c289802d804e018a00bc00f009602f400c802d002e38a4290806500f1005e016853b017a1f1427783ff02a20da4106819b033e00bc15f834f008e05b464c816b06aa32c46128281002e01b401e825d019900be0168191017a1f141ff86430a420194028402d817a13bc3e28005023e065c29d801787fe3112007cee300960d3c007804b005a147400b82bf0f02390200bc2bf0cba0bc4011894d00ae011400b4013857e00141788023129a17ec02d8012805b003c02580190a3a021c02f802f06ae00b2017c05d005d00b602f86430eda1d2c341877f040214441aa802d10ee0cb4108821309d21794033402d88ea0594100802d0c861db43a586830efe001419682110426019c2f2859d096a0ecc71f814f0409019e33d85cd048e19e2016c005005a09b202fc51100bd003e28e800e80a31a0c68f877f16aa17a45a8400f80960d5c288804b0032003c028804b057e019a036c0c5008e093409340678c861a0c3bf88d50b9d0146043800f801e11d432f8643040202042b78051060e00dc2a084d106de06442aa887c801f003c032c08100bf14ec1ff8461006e023c2798cac80a315bc15e827d04fe0982025cee300320144445804b00ca21742878875000a0e5c32180e30eea0f7c38b8519081a200a028c01900a2020402f40658a2e012a030c1c11519012e00c804b00bf16a4444404b8cba08040258051061a05a402f88a306b20d6c09882ad040a09ac0bc894c80bf0064002808100be222c321882b10261c543fd405f924e01760ef803480a3006448a404b8096006400286430ee61db439e871f197a224443e810110b9012e00c86430a220ffc779886a809316a44e94043808625dc19f89f280870d2419e8988808316a43218b51090a0e5c26f804a807f2b441a18a4c806f32cc1c18b54806b) (ReplayFast.packedGroup 4 0x6a00ec36d001a147c082843300123454771802d06a1006e00b80a3194a0f745eb40178a5e14a443040159a520032009cc41187a0efc621400b8a22002a008c81f062220da007c02b0069002e00380110efa003c0054011800a003c51c85b91461003e68a88710b5221ba002c00500110036012800a8013008c007800300120c6c0058009062e20dc68a85ab10710026004820d003a0044106800c8023000c170400f801e00d2006c00d0025003e189800e80170044426800b000221f400a888b004200d4323801710ea072c00d834b0a3e1f1a00dcccb0c522d3200bc5110015004628e800b802e008401a800b0f8e0d2c0cb8647002200bc41f8021006a002c3e3834b032e00544458647110a19c4374801f039a1f8c1588273048a136c2f28867006500460e380308017002c00a85210a2a0042005c017005e20fc1d0888d00520914000885d10fa005444588851c2a1d3c3a9873d0e66006c4268f89001500a6017883f002e008401a8029038e22140e687e3056209ca014c02f107e005c42e80151116008401a88850ad6039c158802906961f1c046884d073209d403f86b480530054445885d004200d43238671019e1ba4426801f011a065a00bc021002e008401a803700520b3c00a888b0ff6191c7454037802a1fec01080350692)) (q (ReplayFast.packedGroup 2 0xd400480030b52003c000883880070004003801080030034001866f000200ea001c00d0cde125400140099a2a0032001c01d06de003400e80091a2a147c0018105002a0af415f801b1ab2006403487670a3a002c01384610146005c0098c731846057463f401b801a002415f8105002a002c28e802708c2) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23801 : (runProg 6 (evenMask 217) (s23801,get4 s23801 0) p23801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4786 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z952,Z5347,Z952,Z952⟩,⟨Z1923,Z6920,Z1923,Z1923⟩,Z2864⟩,⟨⟨Z265,(R (R (R Z4890 u12 12) u76 76) u114 114),Z265,Z265⟩,⟨(R u7 Z1139 7),Z5490,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z7565,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),Z5025,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5764,Z1341,Z1341⟩,(R (R Z2320 u46 46) u61 61),Z3644⟩,⟨⟨(R u71 Z736 71),(R Z5216 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z6726,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,Z3883⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4808 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,Z5379,Z982,Z982⟩,⟨(R u7 Z1981 7),Z7012,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u7 Z314 7),Z4924,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,Z5598,Z1205,Z1205⟩,⟨Z2198,Z7800,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R Z490 u76 76),Z5052,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1409 28),Z5798,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u126 (R u110 Z2394 110) 126),Z3712⟩,⟨⟨Z800,(R Z5262 u114 114),Z800,Z800⟩,⟨(R (R Z1761 u100 100) u114 114),Z6773,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2664 u116 116),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4849 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5401,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z7155,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z331 71),Z4949,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1227,(R Z5626 u114 114),Z1227,Z1227⟩,Z2234,Z3489⟩,⟨⟨Z621,Z5125,Z621,Z621⟩,⟨(R u62 Z1510 62),Z5828,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2451 u127 127),Z3778⟩,⟨⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1820 36),Z6856,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u52 (R u36 Z2685 36) 52),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4869 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,(R Z5458 u114 114),Z1081,Z1081⟩,⟨(R Z2077 u100 100),Z7303,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z363 71),Z4984,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5725,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2254,Z3547⟩,⟨⟨(R Z677 u46 46),Z5190,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u95 Z1602 95) u127 127),Z5864,(R (R u95 Z1602 95) u127 127),(R (R u95 Z1602 95) u127 127)⟩,(R u110 Z2495 110),Z3837⟩,⟨⟨Z904,Z5323,Z904,Z904⟩,⟨(R u36 Z1836 36),Z6886,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4765 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4791 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,Z5364,Z968,Z968⟩,⟨Z1931,Z6939,Z1931,Z1931⟩,(R Z2875 u127 127)⟩,⟨⟨Z287,(R (R Z4896 u12 12) u76 76),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5497 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2157 u46 46),Z7608,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),Z5033,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1384 95),(R Z5774 u114 114),(R u95 Z1384 95),(R u95 Z1384 95)⟩,Z2334,Z3651⟩,⟨⟨(R u71 Z746 71),Z5233,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z6740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2632,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4821 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z986 52),(R Z5384 u114 114),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1990 7),Z7056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),Z4932,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R Z5602 u114 114),Z1212,Z1212⟩,⟨Z2212,Z7823,Z2212,Z2212⟩,Z3428⟩,⟨⟨(R Z515 u12 12),Z5066,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5805 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,(R u63 Z2404 63),Z3722⟩,⟨⟨(R Z809 u76 76),(R Z5271 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1773 36),Z6793,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u52 (R u36 Z2669 36) 52),(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4854 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5406 u114 114),Z1044,Z1044⟩,⟨Z2030,Z7176,Z2030,Z2030⟩,Z3018⟩,⟨⟨(R u7 Z335 7),(R Z4960 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1233,Z5634,Z1233,Z1233⟩,Z2238,Z3501⟩,⟨⟨Z644,Z5146,Z644,Z644⟩,⟨(R u62 Z1518 62),(R Z5838 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2461,Z3800⟩,⟨⟨Z875,Z5296,Z875,Z875⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6860,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2735,(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4873 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1102 u54 54),Z5466,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2081 u100 100),Z7370,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z367 71),(R Z5006 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1290 28),(R Z5738 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2274,Z3570⟩,⟨⟨Z689,Z5198,Z689,Z689⟩,⟨Z1606,Z6029,Z1606,Z1606⟩,(R u57 Z2509 57),Z3866⟩,⟨⟨(R Z914 u114 114),Z5332,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1879,Z6890,Z1879,Z1879⟩,(R u63 Z2830 63),(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4795 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z972 28),Z5368,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6963,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u52 Z2884 52)⟩,⟨⟨Z295,Z4905,Z295,Z295⟩,⟨(R u71 Z1167 71),Z5547,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z7627,Z2166,Z2166⟩,Z3376⟩,⟨⟨Z472,Z5039,Z472,Z472⟩,⟨(R u28 Z1395 28),Z5781,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u126 (R u110 Z2380 110) 126),Z3671⟩,⟨⟨Z758,Z5239,Z758,Z758⟩,⟨Z1712,Z6748,Z1712,Z1712⟩,Z2656,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4829 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u28 Z990 28) 52),(R Z5391 u114 114),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u7 Z1996 7),Z7078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z322 71),Z4939,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1219,Z5610,Z1219,Z1219⟩,⟨Z2222,Z7850,Z2222,Z2222⟩,Z3446⟩,⟨⟨Z535,Z5080,Z535,Z535⟩,⟨(R Z1472 u61 61),Z5814,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2423,Z3738⟩,⟨⟨(R u1 Z817 1),Z5277,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z6810,Z1805,Z1805⟩,(R u52 (R u36 Z2674 36) 52),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4860 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,Z5413,Z1067,Z1067⟩,⟨Z2054,Z7266,Z2054,Z2054⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z339 7),Z4971,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5645,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2242,Z3517⟩,⟨⟨Z652,Z5163,Z652,Z652⟩,⟨(R u95 Z1581 95),Z5845,(R u95 Z1581 95),(R u95 Z1581 95)⟩,(R (R Z2477 u46 46) u64 64),Z3806⟩,⟨⟨Z884,(R Z5301 u114 114),Z884,Z884⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6869,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4755 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4878 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),Z5471,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z7418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z386,Z5013,Z386,Z386⟩,⟨(R u28 Z1300 28),Z5745,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R Z2292 u76 76) u100 100),Z3585⟩,⟨⟨(R Z699 u94 94),(R Z5202 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,Z6357,Z1659,Z1659⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨Z935,Z5337,Z935,Z935⟩,⟨Z1897,Z6896,Z1897,Z1897⟩,(R u63 Z2840 63),(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4802 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z977 52),Z5375,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u110 Z1959 110),Z6977,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z2914⟩,⟨⟨(R u7 Z304 7),Z4919,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5574 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z7727,Z2177,Z2177⟩,Z3385⟩,⟨⟨Z486,(R Z5044 u114 114),Z486,Z486⟩,⟨(R u28 Z1401 28),Z5789,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u126 (R u110 Z2388 110) 126),Z3696⟩,⟨⟨(R Z783 u12 12),Z5243,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,Z6759,Z1729,Z1729⟩,(R Z2660 u116 116),(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4833 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,Z5395,Z1008,Z1008⟩,⟨(R u71 Z2012 71),Z7147,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z327 71),Z4944,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,Z5615,Z1223,Z1223⟩,Z2226,Z3471⟩,⟨⟨(R Z544 u76 76),Z5113,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5823 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2438,Z3759⟩,⟨⟨(R u65 Z845 65),(R Z5286 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u100 100),Z6814,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u52 (R u36 Z2680 36) 52),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4864 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,Z5454,Z1074,Z1074⟩,⟨Z2070,Z7278,Z2070,Z2070⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z343 7),Z4980,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z5715,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u36 Z2247 36),Z3531⟩,⟨⟨Z658,(R Z5180 u114 114),Z658,Z658⟩,⟨(R u95 Z1590 95),(R Z5855 u114 114),(R u95 Z1590 95),(R u95 Z1590 95)⟩,Z2487,Z3825⟩,⟨⟨Z892,Z5317,Z892,Z892⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6878,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,Z2764,(R (R Z4760 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4885 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5482 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z7543,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5017,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5755 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2310,Z3596⟩,⟨⟨(R u7 Z714 7),Z5211,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),Z6716,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2556 u114 114),Z3879⟩,⟨⟨Z942,Z5343,Z942,Z942⟩,⟨Z1919,Z6909,Z1919,Z1919⟩,Z2855,(R (R Z4781 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4788 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5348,Z958,Z958⟩,⟨Z1924,Z6926,Z1924,Z1924⟩,(R Z2872 u127 127)⟩,⟨⟨Z267,(R (R (R Z4891 u12 12) u76 76) u114 114),Z267,Z267⟩,⟨(R u7 Z1141 7),Z5492,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7605,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3331⟩,⟨⟨(R u65 Z427 65),Z5029,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),Z5766,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u110 Z2326 110),Z3645⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5218,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1695 65),Z6727,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2619 52),Z3884⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4810 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z983 52),Z5380,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1984 7),Z7028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z315 7),Z4926,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1207,Z5599,Z1207,Z1207⟩,⟨Z2204,Z7808,Z2204,Z2204⟩,Z3424⟩,⟨⟨Z491,Z5057,Z491,Z491⟩,⟨(R u28 Z1412 28),Z5800,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u110 Z2396 110),Z3713⟩,⟨⟨Z804,Z5263,Z804,Z804⟩,⟨(R (R Z1762 u100 100) u114 114),Z6775,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2665,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4850 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5403 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z7164,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z332 71),Z4950,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,Z5628,Z1228,Z1228⟩,Z2235,Z3491⟩,⟨⟨Z625,Z5138,Z625,Z625⟩,⟨(R u62 Z1513 62),Z5830,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R Z2452 u127 127),Z3780⟩,⟨⟨(R u65 Z854 65),(R Z5292 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6857,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u52 (R u36 Z2686 36) 52),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4870 u12 12) u76 76) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,Z5460,Z1082,Z1082⟩,⟨(R Z2078 u100 100),Z7324,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3071⟩,⟨⟨(R u71 Z364 71),(R Z4985 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z5730,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u36 Z2256 36),Z3550⟩,⟨⟨(R Z678 u46 46),Z5193,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u95 Z1603 95) u127 127),Z5866,(R (R u95 Z1603 95) u127 127),(R (R u95 Z1603 95) u127 127)⟩,Z2498,Z3840⟩,⟨⟨Z907,Z5325,Z907,Z907⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6887,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R Z2771 u125 125),(R (R Z4766 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4792 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,Z5365,Z969,Z969⟩,⟨Z1937,Z6942,Z1937,Z1937⟩,(R Z2876 u127 127)⟩,⟨⟨Z290,(R (R Z4899 u12 12) u76 76),Z290,Z290⟩,⟨(R u71 Z1161 71),Z5504,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2159 u46 46),Z7613,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3355⟩,⟨⟨Z436,Z5034,Z436,Z436⟩,⟨(R u95 Z1385 95),(R Z5775 u114 114),(R u95 Z1385 95),(R u95 Z1385 95)⟩,Z2336,Z3663⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5236,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1703 65),Z6741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4824 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z987 28),Z5386,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),Z7064,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z319 71),Z4933,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1213,Z5604,Z1213,Z1213⟩,⟨Z2217,Z7827,Z2217,Z2217⟩,Z3430⟩,⟨⟨(R Z517 u12 12),(R Z5067 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,Z5808,Z1447,Z1447⟩,Z2406,Z3733⟩,⟨⟨(R Z810 u76 76),Z5272,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1791,Z6803,Z1791,Z1791⟩,(R u52 Z2670 52),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4856 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,Z5409,Z1049,Z1049⟩,⟨(R u36 Z2041 36),Z7199,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z336 7),Z4962,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,Z5636,Z1235,Z1235⟩,Z2239,Z3503⟩,⟨⟨Z646,(R Z5151 u114 114),Z646,Z646⟩,⟨(R u62 Z1519 62),(R Z5839 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2463,Z3801⟩,⟨⟨Z877,(R Z5298 u114 114),Z877,Z877⟩,⟨(R u36 Z1825 36),Z6864,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4874 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1103,(R Z5467 u114 114),Z1103,Z1103⟩,⟨(R Z2082 u100 100),Z7379,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z368 71),Z5007,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1291 28),(R Z5739 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2280,Z3581⟩,⟨⟨(R u110 Z691 110),Z5199,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u28 Z1623 28),Z6041,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u57 Z2512 57),Z3868⟩,⟨⟨(R Z915 u114 114),Z5333,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,(R u63 Z2836 63),(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4797 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z5369,Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),Z6964,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u52 Z2885 52)⟩,⟨⟨Z296,Z4908,Z296,Z296⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5549,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u110 Z2167 110),Z7663,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3378⟩,⟨⟨Z476,Z5040,Z476,Z476⟩,⟨(R u28 Z1396 28),Z5783,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 (R u110 Z2382 110) 126),Z3672⟩,⟨⟨Z774,Z5240,Z774,Z774⟩,⟨(R u36 Z1723 36),Z6749,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2657,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4830 u12 12) u76 76),Z35,Z35⟩,⟨Z997,Z5392,Z997,Z997⟩,⟨(R u7 Z1997 7),Z7087,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z324 71),Z4941,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1220,(R Z5611 u114 114),Z1220,Z1220⟩,Z2223,Z3449⟩,⟨⟨(R Z540 u76 76),(R Z5082 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1484 95),(R Z5817 u114 114),(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2428,Z3739⟩,⟨⟨(R u1 Z823 1),Z5278,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,Z6811,Z1808,Z1808⟩,(R u52 (R u36 Z2676 36) 52),Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4861 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,Z5433,Z1070,Z1070⟩,⟨Z2058,Z7267,Z2058,Z2058⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z340 7),Z4972,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z5648,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2243,Z3519⟩,⟨⟨Z653,Z5170,Z653,Z653⟩,⟨(R u95 Z1582 95),Z5848,(R u95 Z1582 95),(R u95 Z1582 95)⟩,(R (R Z2478 u46 46) u64 64),Z3808⟩,⟨⟨Z885,Z5305,Z885,Z885⟩,⟨(R u36 Z1829 36),Z6870,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2757,(R (R Z4757 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4880 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5475 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z7480,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 Z3228 63)⟩,⟨⟨Z387,Z5014,Z387,Z387⟩,⟨(R u28 Z1302 28),Z5748,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2293 u76 76) u100 100),Z3586⟩,⟨⟨Z705,Z5203,Z705,Z705⟩,⟨(R u1 Z1663 1),Z6713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨Z938,Z5338,Z938,Z938⟩,⟨Z1903,Z6897,Z1903,Z1903⟩,Z2848,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4804 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z978 28),(R Z5376 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u110 Z1961 110),Z6988,(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z305 7),Z4921,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5575 u114 114),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u110 Z2180 110),Z7729,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3386⟩,⟨⟨(R Z487 u76 76),(R Z5045 u114 114),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1403 28),(R Z5790 u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u126 (R u110 Z2390 110) 126),Z3707⟩,⟨⟨Z787,Z5245,Z787,Z787⟩,⟨Z1743,Z6760,Z1743,Z1743⟩,(R Z2661 u116 116),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4834 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1017 u92 92),(R Z5397 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2013 71),Z7148,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z328 71),Z4945,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R Z5619 u114 114),Z1224,Z1224⟩,Z2230,Z3472⟩,⟨⟨Z599,Z5117,Z599,Z599⟩,⟨(R u62 Z1504 62),(R Z5824 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2448 u127 127),Z3762⟩,⟨⟨(R u65 Z847 65),Z5287,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u100 100),Z6817,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u52 Z2681 52),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4865 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,Z5455,Z1075,Z1075⟩,⟨Z2071,Z7283,Z2071,Z2071⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z344 7),Z4981,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),Z5718,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2248,Z3534⟩,⟨⟨Z660,(R Z5181 u114 114),Z660,Z660⟩,⟨(R u95 Z1591 95),(R Z5857 u114 114),(R u95 Z1591 95),(R u95 Z1591 95)⟩,Z2489,Z3830⟩,⟨⟨Z895,Z5318,Z895,Z895⟩,⟨(R u36 Z1833 36),Z6880,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4761 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4886 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5484,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z7549,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),Z5018,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5757,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2316 u46 46) u61 61),Z3613⟩,⟨⟨(R u7 Z716 7),Z5212,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z6718,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u52 Z2563 52),Z3880⟩,⟨⟨Z943,Z5344,Z943,Z943⟩,⟨Z1920,Z6910,Z1920,Z1920⟩,Z2857,(R (R Z4782 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4789 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,Z5350,Z964,Z964⟩,⟨Z1925,Z6928,Z1925,Z1925⟩,(R Z2873 u127 127)⟩,⟨⟨Z268,(R (R (R Z4892 u12 12) u76 76) u114 114),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5494 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z7606,Z2131,Z2131⟩,Z3341⟩,⟨⟨(R u65 Z428 65),(R Z5030 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1378 95),Z5770,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R u110 Z2330 110),Z3647⟩,⟨⟨(R u71 Z740 71),Z5220,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 Z2620 52),Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4811 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z984 28),Z5382,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1986 7),Z7031,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z316 7),Z4927,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1208,Z5600,Z1208,Z1208⟩,⟨Z2207,Z7809,Z2207,Z2207⟩,Z3425⟩,⟨⟨(R Z492 u76 76),Z5064,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5802 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2401,Z3715⟩,⟨⟨(R Z806 u76 76),Z5264,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6780,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u52 Z2667 52),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4852 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5404 u114 114),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z7167,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z333 71),Z4953,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1231,Z5630,Z1231,Z1231⟩,Z2236,Z3498⟩,⟨⟨Z631,Z5140,Z631,Z631⟩,⟨(R u62 Z1515 62),Z5832,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2453 u127 127),Z3782⟩,⟨⟨(R u65 Z856 65),Z5293,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1822 36),Z6858,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u52 Z2688 52),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4871 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1100 u54 54),Z5462,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2079 u100 100),Z7326,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u52 (R u28 Z3080 28) 52)⟩,⟨⟨(R u71 Z365 71),Z4987,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z5734,Z1288,Z1288⟩,(R u36 Z2259 36),Z3566⟩,⟨⟨Z679,Z5195,Z679,Z679⟩,⟨(R (R u95 Z1604 95) u127 127),Z5869,(R (R u95 Z1604 95) u127 127),(R (R u95 Z1604 95) u127 127)⟩,(R Z2505 u128 128),Z3854⟩,⟨⟨(R Z912 u114 114),Z5327,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6888,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,Z2825,(R (R Z4768 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,Z5366,Z970,Z970⟩,⟨(R (R Z1945 u46 46) u54 54),Z6952,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2877 u127 127)⟩,⟨⟨Z293,(R (R Z4901 u12 12) u76 76),Z293,Z293⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5519,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2161 u46 46),Z7614,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3357⟩,⟨⟨Z440,(R Z5036 u114 114),Z440,Z440⟩,⟨(R u95 Z1386 95),(R Z5776 u114 114),(R u95 Z1386 95),(R u95 Z1386 95)⟩,(R Z2347 u125 125),Z3665⟩,⟨⟨(R u71 Z749 71),Z5237,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z6743,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2652,(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4827 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5388,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u7 Z1993 7),Z7070,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z320 71),Z4935,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1215,Z5606,Z1215,Z1215⟩,⟨Z2219,Z7843,Z2219,Z2219⟩,Z3443⟩,⟨⟨(R Z518 u12 12),Z5075,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5809,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u63 Z2407 63),Z3735⟩,⟨⟨Z811,Z5273,Z811,Z811⟩,⟨Z1802,Z6806,Z1802,Z1802⟩,(R u52 Z2671 52),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4857 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z5410,Z1051,Z1051⟩,⟨(R u36 Z2042 36),Z7244,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z337 7),Z4966,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5639 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2240,Z3505⟩,⟨⟨Z647,Z5152,Z647,Z647⟩,⟨(R u62 Z1520 62),(R Z5840 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2472,Z3803⟩,⟨⟨Z879,(R Z5299 u114 114),Z879,Z879⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6865,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4876 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1108,Z5468,Z1108,Z1108⟩,⟨Z2083,Z7392,Z2083,Z2083⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 Z369 71),Z5008,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1293,(R Z5740 u114 114),Z1293,Z1293⟩,(R (R Z2290 u76 76) u100 100),Z3582⟩,⟨⟨(R u110 Z693 110),Z5200,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u95 Z1640 95),Z6045,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R u57 Z2518 57),Z3873⟩,⟨⟨(R Z916 u114 114),(R Z5334 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1894,Z6894,Z1894,Z1894⟩,Z2838,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4799 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z974 52),Z5371,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1951,Z6966,Z1951,Z1951⟩,Z2888⟩,⟨⟨Z297,Z4911,Z297,Z297⟩,⟨(R u71 Z1171 71),Z5562,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u110 Z2173 110),Z7714,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3382⟩,⟨⟨Z483,(R Z5042 u114 114),Z483,Z483⟩,⟨(R u28 Z1398 28),Z5784,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 (R u110 Z2384 110) 126),Z3675⟩,⟨⟨(R Z779 u12 12),(R Z5241 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1724 36),Z6756,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2658,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4831 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,Z5393,Z999,Z999⟩,⟨(R u71 Z2007 71),Z7088,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z325 71),Z4942,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1221,Z5612,Z1221,Z1221⟩,Z2224,Z3458⟩,⟨⟨(R Z541 u76 76),Z5084,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u95 Z1485 95),Z5819,(R u95 Z1485 95),(R u95 Z1485 95)⟩,Z2432,Z3756⟩,⟨⟨(R u65 Z840 65),Z5281,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u100 100),Z6812,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u52 Z2677 52),Z4590⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z5437 u114 114),Z1072,Z1072⟩,⟨Z2059,Z7268,Z2059,Z2059⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),(R Z4973 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1268 121),Z5712,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u36 Z2244 36),Z3521⟩,⟨⟨Z654,(R Z5178 u114 114),Z654,Z654⟩,⟨(R u95 Z1584 95),Z5850,(R u95 Z1584 95),(R u95 Z1584 95)⟩,(R (R Z2480 u46 46) u64 64),Z3823⟩,⟨⟨Z887,Z5308,Z887,Z887⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6874,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2758,(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4881 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5477,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z7483,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z5015 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z5750,Z1313,Z1313⟩,(R (R Z2294 u76 76) u100 100),Z3589⟩,⟨⟨(R u7 Z707 7),Z5204,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z6714,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2550 121),Z3877⟩,⟨⟨Z940,Z5341,Z940,Z940⟩,⟨Z1909,Z6898,Z1909,Z1909⟩,Z2852,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4805 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5377,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R Z1973 u118 118),Z7009,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z306 7),Z4922,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5582,Z1182,Z1182⟩,⟨(R Z2186 u122 122),Z7798,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3388⟩,⟨⟨(R Z488 u76 76),Z5047,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1405 28),Z5792,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R u126 (R u110 Z2391 110) 126),Z3708⟩,⟨⟨Z794,Z5259,Z794,Z794⟩,⟨(R (R Z1759 u100 100) u114 114),Z6761,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R Z2662 u116 116),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4835 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5398,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2016 71),Z7149,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z329 71),(R Z4946 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1225,Z5621,Z1225,Z1225⟩,Z2232,Z3473⟩,⟨⟨Z609,Z5119,Z609,Z609⟩,⟨(R u62 Z1507 62),(R Z5825 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2449,Z3763⟩,⟨⟨(R u65 Z849 65),Z5288,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z6825,Z1817,Z1817⟩,(R u52 (R u36 Z2682 36) 52),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4866 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5456,Z1076,Z1076⟩,⟨Z2072,Z7287,Z2072,Z2072⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),Z4982,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5719 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u36 Z2250 36),Z3545⟩,⟨⟨Z663,Z5185,Z663,Z663⟩,⟨(R u95 Z1600 95),(R Z5858 u114 114),(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R u110 Z2491 110),Z3833⟩,⟨⟨Z901,Z5319,Z901,Z901⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6884,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4887 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5486,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z7554,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3318⟩,⟨⟨(R u65 Z421 65),Z5019,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5759,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2318 u46 46) u61 61),Z3620⟩,⟨⟨(R u7 Z720 7),Z5213,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z6723,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2576 52),Z3881⟩,⟨⟨Z947,Z5345,Z947,Z947⟩,⟨Z1921,Z6911,Z1921,Z1921⟩,Z2858,(R (R Z4784 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4790 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z966,Z5363,Z966,Z966⟩,⟨Z1928,Z6934,Z1928,Z1928⟩,Z2874⟩,⟨⟨Z269,(R (R Z4895 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5495 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,Z7607,Z2145,Z2145⟩,Z3351⟩,⟨⟨(R u65 Z430 65),Z5032,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1379 95),Z5772,(R u95 Z1379 95),(R u95 Z1379 95)⟩,Z2332,Z3649⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5222,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1700 65),Z6733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2623 52),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5383,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u7 Z1987 7),Z7050,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),(R Z4931 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5601,Z1210,Z1210⟩,⟨Z2210,Z7812,Z2210,Z2210⟩,Z3427⟩,⟨⟨(R Z514 u12 12),Z5065,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5803 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2402,Z3716⟩,⟨⟨(R Z807 u76 76),Z5266,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,Z6789,Z1765,Z1765⟩,(R u52 Z2668 52),(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z5405 u114 114),Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z7171,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z334,Z4955,Z334,Z334⟩,⟨Z1232,(R Z5632 u114 114),Z1232,Z1232⟩,Z2237,Z3500⟩,⟨⟨Z635,(R Z5142 u114 114),Z635,Z635⟩,⟨(R u62 Z1516 62),Z5833,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2454,Z3783⟩,⟨⟨Z864,Z5294,Z864,Z864⟩,⟨(R u36 Z1823 36),Z6859,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2719,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4872 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1101 u54 54),Z5465,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2080,Z7327,Z2080,Z2080⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R u71 Z366 71),Z4989,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1289 28),Z5736,(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2271,Z3569⟩,⟨⟨(R u110 Z685 110),Z5197,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R u95 Z1605 95) u127 127),Z5977,(R (R u95 Z1605 95) u127 127),(R (R u95 Z1605 95) u127 127)⟩,Z2507,Z3861⟩,⟨⟨(R Z913 u114 114),Z5330,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1871,Z6889,Z1871,Z1871⟩,(R u63 Z2827 63),(R (R Z4769 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4794 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,(R Z5367 u114 114),Z971,Z971⟩,⟨(R (R Z1948 u46 46) u54 54),Z6956,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2878⟩,⟨⟨Z294,Z4904,Z294,Z294⟩,⟨(R u71 Z1165 71),Z5540,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u46 46),Z7623,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3373⟩,⟨⟨Z459,Z5038,Z459,Z459⟩,⟨(R Z1391 u92 92),(R Z5777 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u126 (R u110 Z2377 110) 126),Z3670⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5238,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1706,Z6745,Z1706,Z1706⟩,Z2655,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4828 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z989 52),Z5390,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u7 Z1995 7),Z7074,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z321 71),Z4938,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z5609,Z1217,Z1217⟩,⟨Z2220,Z7845,Z2220,Z2220⟩,Z3445⟩,⟨⟨Z519,Z5078,Z519,Z519⟩,⟨(R (R Z1470 u31 31) u61 61),Z5812,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u63 Z2413 63),Z3737⟩,⟨⟨(R u1 Z814 1),Z5275,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z6807,Z1803,Z1803⟩,(R u52 (R u36 Z2672 36) 52),Z4179⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4859 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,Z5412,Z1058,Z1058⟩,⟨(R u36 Z2047 36),Z7265,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z338 7),Z4969,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5641 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2241,Z3506⟩,⟨⟨Z651,Z5153,Z651,Z651⟩,⟨(R u95 Z1580 95),(R Z5841 u114 114),(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R (R Z2475 u46 46) u64 64),Z3805⟩,⟨⟨Z882,(R Z5300 u114 114),Z882,Z882⟩,⟨(R u36 Z1827 36),Z6866,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4754 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5469,Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z7415,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z370 71),Z5010,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1299 28),(R Z5741 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2291 u76 76),Z3583⟩,⟨⟨(R u110 Z696 110),Z5201,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6057,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u121 Z2544 121),Z3874⟩,⟨⟨Z926,Z5336,Z926,Z926⟩,⟨Z1895,Z6895,Z1895,Z1895⟩,(R u63 Z2839 63),(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4800 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5374,Z976,Z976⟩,⟨(R u110 Z1952 110),Z6974,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u52 Z2897 52)⟩,⟨⟨Z298,(R Z4915 u114 114),Z298,Z298⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5573 u114 114),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u110 Z2175 110),Z7723,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3384⟩,⟨⟨Z485,(R Z5043 u114 114),Z485,Z485⟩,⟨(R u28 Z1399 28),Z5786,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u126 (R u110 Z2386 110) 126),Z3677⟩,⟨⟨(R Z780 u12 12),Z5242,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1726 36),Z6757,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2659,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5394,Z1002,Z1002⟩,⟨(R u71 Z2010 71),Z7145,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z326 71),Z4943,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5613,Z1222,Z1222⟩,Z2225,Z3469⟩,⟨⟨(R Z543 u76 76),(R Z5096 u114 114),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u95 Z1487 95),Z5821,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2434,Z3757⟩,⟨⟨(R u65 Z843 65),Z5285,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),Z6813,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u52 (R u36 Z2678 36) 52),(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4863 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1073,Z5439,Z1073,Z1073⟩,⟨Z2064,Z7273,Z2064,Z2064⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z342 7),Z4975,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z5713,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2245,Z3524⟩,⟨⟨Z657,(R Z5179 u114 114),Z657,Z657⟩,⟨(R u95 Z1585 95),(R Z5854 u114 114),(R u95 Z1585 95),(R u95 Z1585 95)⟩,Z2485,Z3824⟩,⟨⟨Z891,Z5310,Z891,Z891⟩,⟨(R u36 Z1831 36),Z6875,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2761,(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5481,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z7498,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),Z5016,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5754,Z1322,Z1322⟩,Z2295,Z3595⟩,⟨⟨(R u7 Z710 7),Z5206,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z6715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2551 121),Z3878⟩,⟨⟨Z941,Z5342,Z941,Z941⟩,⟨Z1914,Z6900,Z1914,Z1914⟩,Z2854,(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z980 52),Z5378,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1977,Z7011,Z1977,Z1977⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z308 7),Z4923,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1203,Z5584,Z1203,Z1203⟩,⟨Z2189,Z7799,Z2189,Z2189⟩,Z3390⟩,⟨⟨(R Z489 u76 76),Z5051,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1407 28),Z5794,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u126 (R u110 Z2393 110) 126),Z3710⟩,⟨⟨Z798,Z5261,Z798,Z798⟩,⟨(R Z1760 u100 100),Z6764,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2663 u116 116),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4836 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5399,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z7153,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4948,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1226,Z5625,Z1226,Z1226⟩,Z2233,Z3475⟩,⟨⟨Z615,(R Z5121 u114 114),Z615,Z615⟩,⟨(R u62 Z1509 62),(R Z5826 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2450 u127 127),Z3776⟩,⟨⟨(R u65 Z851 65),Z5289,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1819 36),Z6835,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u52 (R u36 Z2683 36) 52),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4868 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5457,Z1077,Z1077⟩,⟨Z2076,Z7295,Z2076,Z2076⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z362 71),Z4983,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),Z5721,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u36 Z2253 36),Z3546⟩,⟨⟨Z669,Z5188,Z669,Z669⟩,⟨(R (R u95 Z1601 95) u127 127),(R Z5860 u114 114),(R (R u95 Z1601 95) u127 127),(R (R u95 Z1601 95) u127 127)⟩,(R u110 Z2493 110),Z3835⟩,⟨⟨Z902,(R Z5321 u114 114),Z902,Z902⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6885,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4763 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4889 u12 12) u76 76) u114 114),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5488 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z7558,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3322⟩,⟨⟨(R u65 Z422 65),(R Z5023 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5761,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2319 u46 46) u61 61),Z3642⟩,⟨⟨(R u7 Z723 7),Z5215,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2585 u54 54),Z3882⟩,⟨⟨Z950,(R Z5346 u114 114),Z950,Z950⟩,⟨Z1922,Z6912,Z1922,Z1922⟩,Z2863,(R (R Z4785 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23801 ok23801)
